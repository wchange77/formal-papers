module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pachara Sawettamalya, Huacheng Yu, "A
   (Very) Nearly Optimal Sketch for $k$-Edge Connectivity Certificates", arXiv:2510.16336,
   https://arxiv.org/abs/2510.16336. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Finset.Density
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2510_16336.Defs
public import Papers.arxiv_2510_16336.SpanningForestRound
public import Papers.arxiv_2510_16336.SpanningForestSketch
public import Papers.arxiv_2510_16336.SupportFind
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2510_16336.ApproximateMinCuts

/-!
# Hierarchical $k$-Connectivity Sketch, Algorithm 1, and Section 3 Claims

Full formalization of Section 3 of `arXiv:2510.16336` (`main.tex:290-457`):

* **Hierarchy parameters** (`kEff`, `numRounds`, `roundTarget`, `roundDelta`): lifts the
  power-of-two convention $k = 2^R$ (`main.tex:301`) cleanly to all $n \ge 2$ and $k \ge 1$ by
  capping the effective target at $\min(k, n)$ (since a simple graph on $n \ge 2$ vertices has
  minimum cut strictly less than $n$) and setting $R = \lceil \log_2 \min(k, n) \rceil$,
  $t_r = \min(2^r, \min(k, n))$, and $\delta = \min(n^{-10}, 1 / (32 \max(R, 1) n^9))$.
* **Sketch state & dynamic updates** (`ConnSeed`, `ConnVertexSketch`, `ConnSketchState`,
  `connEncode`, `connStreamUpdate`, `foldl_connStreamUpdate_eq`, `main.tex:308-324`):
  combines one independent AGM spanning-forest sketch $\mathcal{M}_0$ with $R$ independent
  `SupportFind` sketches $\mathcal{M}_1, \ldots, \mathcal{M}_R$.
* **Claim 3.1** (`claim_sketch_size`, `claim_sketch_size_ge_two`, `main.tex:328-336`):
  exact bit-length bounds and asymptotic space $O(n \log^2 n \cdot \max\{k, \log n \log k\})$
  (and $O(\log^2 n \cdot \max\{k, \log n \log k\})$ per vertex).
* **Algorithm 1** (`smallCuts`, `queryRound`, `queryLoop`, `queryCertificate`,
  `main.tex:370-404`): inductive certificate-querying algorithm.
* **Claim 3.2** (`claim_correctness_positive`, `main.tex:411-430`) and
  **Claim 3.3** (`claim_correctness_negative`, `main.tex:434-457`): complete correctness and
  error-probability bound $\le n^{-5}$ for both positive and negative instances.
-/

public section

namespace Papers.arxiv_2510_16336

open Cslib.WeightedCut Finset Fintype
open scoped BigOperators

/-! ### Hierarchy parameters (Table 1, `main.tex:301-319`) -/

/-- Effective connectivity target `min k n`: any simple graph on `n ≥ 2` vertices has minimum cut
strictly below `n`, so capping at `n` preserves `k`-edge connectivity while bounding `R ≤ log₂ n`.
-/
def kEff (n k : ℕ) : ℕ :=
  min k n

/-- Number of doubling `SupportFind` rounds `R = ⌈log₂(min k n)⌉` (`main.tex:301, 342`). -/
def numRounds (n k : ℕ) : ℕ :=
  Nat.clog 2 (kEff n k)

/-- Connectivity target at stage `r`: `min (2 ^ r) (min k n)` (`main.tex:311, 344`). -/
def roundTarget (n k r : ℕ) : ℕ :=
  min (2 ^ r) (kEff n k)

/-- Per-query failure parameter for each `SupportFind` sketch $\mathcal{M}_r$:
`min (n⁻¹ ^ 10) (1 / (32 * max R 1 * n ^ 9))` (tightening Table 1's `n⁻¹⁰` by a constant factor
so the union bound holds unconditionally for every `n ≥ 2`, not only asymptotically). -/
noncomputable def roundDelta (n k : ℕ) : ℝ :=
  min ((n : ℝ)⁻¹ ^ 10) (1 / (32 * (max (numRounds n k) 1 : ℝ) * (n : ℝ) ^ 9))

/-- `roundTarget n k 0 = 1` whenever `1 ≤ n` and `1 ≤ k`. -/
theorem roundTarget_zero {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    roundTarget n k 0 = 1 := by
  unfold roundTarget kEff
  omega

/-- `roundTarget n k (numRounds n k) = kEff n k`. -/
theorem roundTarget_numRounds (n k : ℕ) :
    roundTarget n k (numRounds n k) = kEff n k := by
  unfold roundTarget numRounds
  exact min_eq_right (Nat.le_pow_clog (by decide : 1 < 2) (kEff n k))

/-- Each round at most doubles the connectivity target:
`roundTarget n k (r + 1) ≤ 2 * roundTarget n k r`. -/
theorem roundTarget_succ_le_two_mul (n k r : ℕ) :
    roundTarget n k (r + 1) ≤ 2 * roundTarget n k r := by
  unfold roundTarget
  rw [pow_succ']
  omega

/-- `1 ≤ roundTarget n k r` whenever `1 ≤ n` and `1 ≤ k`. -/
theorem one_le_roundTarget {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (r : ℕ) :
    1 ≤ roundTarget n k r := by
  unfold roundTarget kEff
  have hpow : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  omega

/-- `roundTarget n k r ≤ k`. -/
theorem roundTarget_le_k (n k r : ℕ) : roundTarget n k r ≤ k := by
  unfold roundTarget kEff
  omega

/-- `numRounds n k ≤ n` for every `n`. -/
theorem numRounds_le_n (n k : ℕ) : numRounds n k ≤ n := by
  unfold numRounds kEff
  have h1 : Nat.clog 2 (min k n) ≤ Nat.clog 2 n := Nat.clog_mono_right 2 (min_le_right k n)
  have h2 : Nat.clog 2 n ≤ n := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    exact Nat.le_of_lt Nat.lt_two_pow_self
  exact h1.trans h2

/-- `0 < roundDelta n k` for every `2 ≤ n`. -/
theorem roundDelta_pos {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : 0 < roundDelta n k := by
  unfold roundDelta
  refine lt_min (by positivity) ?_
  have hmax : (0 : ℝ) < (max (numRounds n k) 1 : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  positivity

/-- `roundDelta n k < 1` for every `2 ≤ n`. -/
theorem roundDelta_lt_one {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : roundDelta n k < 1 := by
  unfold roundDelta
  refine (min_le_left _ _).trans_lt ?_
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hinv : (n : ℝ)⁻¹ ≤ (1 : ℝ) / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hn2
  have hpow : (n : ℝ)⁻¹ ^ 10 ≤ ((1 : ℝ) / 2) ^ 10 :=
    pow_le_pow_left₀ (by positivity) hinv 10
  linarith [show ((1 : ℝ) / 2) ^ 10 < 1 by norm_num]

/-- Upper bound on the aggregate `SupportFind` error across all `R` rounds:
`R * (16 * n^4 * roundDelta n k) ≤ 1 / (2 * n^5)`. -/
theorem round_union_error_le {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (numRounds n k : ℝ) * (16 * (n : ℝ) ^ 4 * roundDelta n k) ≤ 1 / (2 * (n : ℝ) ^ 5) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmax_pos : (0 : ℝ) < (max (numRounds n k) 1 : ℝ) := by positivity
  have hle_max : (numRounds n k : ℝ) ≤ (max (numRounds n k) 1 : ℝ) := by
    exact_mod_cast le_max_left (numRounds n k) 1
  have hδ : roundDelta n k ≤ 1 / (32 * (max (numRounds n k) 1 : ℝ) * (n : ℝ) ^ 9) :=
    min_le_right _ _
  have hδ_nn : 0 ≤ roundDelta n k := (roundDelta_pos hn k).le
  calc (numRounds n k : ℝ) * (16 * (n : ℝ) ^ 4 * roundDelta n k)
      ≤ (max (numRounds n k) 1 : ℝ) *
          (16 * (n : ℝ) ^ 4 * (1 / (32 * (max (numRounds n k) 1 : ℝ) * (n : ℝ) ^ 9))) := by
        gcongr
    _ = 1 / (2 * (n : ℝ) ^ 5) := by
        have h1 : (max (numRounds n k) 1 : ℝ) ≠ 0 := hmax_pos.ne'
        have h2 : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp
        ring

/-- Logarithmic bound `Real.log (1 / roundDelta n k) ≤ 15 * Real.log n` for `2 ≤ n`. -/
theorem log_inv_roundDelta_le {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    Real.log (1 / roundDelta n k) ≤ 15 * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hδ_pos : 0 < roundDelta n k := roundDelta_pos hn k
  have hmax_le : (max (numRounds n k) 1 : ℝ) ≤ (n : ℝ) := by
    have h1 : numRounds n k ≤ n := numRounds_le_n n k
    have h2 : 1 ≤ n := by omega
    exact_mod_cast max_le h1 h2
  have hlow : 1 / (32 * (n : ℝ) ^ 10) ≤ roundDelta n k := by
    unfold roundDelta
    refine le_min ?_ ?_
    · rw [inv_pow, ← one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (0 : ℝ) ≤ (n : ℝ) ^ 10 := by positivity
      linarith
    · refine one_div_le_one_div_of_le (by positivity) ?_
      have hpow : (n : ℝ) ^ 10 = (n : ℝ) * (n : ℝ) ^ 9 := by ring
      rw [hpow]
      have hnn : (0 : ℝ) ≤ 32 * (n : ℝ) ^ 9 := by positivity
      nlinarith
  have hinv_le : 1 / roundDelta n k ≤ 32 * (n : ℝ) ^ 10 := by
    calc 1 / roundDelta n k
        ≤ 1 / (1 / (32 * (n : ℝ) ^ 10)) := one_div_le_one_div_of_le (by positivity) hlow
      _ = 32 * (n : ℝ) ^ 10 := one_div_one_div _
  have hlog : Real.log (1 / roundDelta n k) ≤ Real.log (32 * (n : ℝ) ^ 10) :=
    Real.log_le_log (by positivity) hinv_le
  have hlog_eq : Real.log (32 * (n : ℝ) ^ 10) = 5 * Real.log 2 + 10 * Real.log (n : ℝ) := by
    rw [Real.log_mul (by norm_num) (by positivity), show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num,
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  linarith

/-! ### Sketch types, linear encoding, and dynamic stream updates (`main.tex:308-324`) -/

/-- Shared randomness seed for the $k$-connectivity sketch: one AGM seed plus `numRounds n k`
independent `SupportFind` seeds (Table 1, `main.tex:308-319`). -/
abbrev ConnSeed (n k : ℕ) : Type :=
  AgmSeed n ×
    ((r : Fin (numRounds n k)) →
      SupportFindSeed (roundTarget n k (r.val + 1)) (n.choose 2) (roundDelta n k))

/-- Per-vertex linear sketch maintained across the AGM sketch and all `numRounds n k`
`SupportFind` instances (Table 1, `main.tex:308-319`). -/
abbrev ConnVertexSketch (n k : ℕ) : Type :=
  AgmVertexSketch n ×
    ((r : Fin (numRounds n k)) →
      SupportFindVertexSketch (roundTarget n k (r.val + 1)) (n.choose 2) 1 (roundDelta n k))

/-- Full memory state of the streaming $k$-connectivity sketch: shared seed plus `n` per-vertex
linear sketches. -/
abbrev ConnSketchState (n k : ℕ) : Type :=
  ConnSeed n k × (Fin n → ConnVertexSketch n k)

/-- Linear encoder mapping an incidence vector `x : Fin (n.choose 2) → ℤ` to its per-vertex
sketch across $\mathcal{M}_0, \mathcal{M}_1, \ldots, \mathcal{M}_R$. -/
noncomputable def connEncode (n k : ℕ) (seed : ConnSeed n k) (x : Fin (n.choose 2) → ℤ) :
    ConnVertexSketch n k :=
  (agmEncode n seed.1 x, fun r ↦
    sfEncode (roundTarget n k (r.val + 1)) (n.choose 2) 1 (roundDelta n k) (seed.2 r) x)

/-- AGM projection of `connEncode`. -/
theorem connEncode_fst (n k : ℕ) (seed : ConnSeed n k) (x : Fin (n.choose 2) → ℤ) :
    (connEncode n k seed x).1 = agmEncode n seed.1 x := by
  rfl

/-- Round-`r` `SupportFind` projection of `connEncode`. -/
theorem connEncode_snd (n k : ℕ) (seed : ConnSeed n k) (x : Fin (n.choose 2) → ℤ)
    (r : Fin (numRounds n k)) :
    (connEncode n k seed x).2 r =
      sfEncode (roundTarget n k (r.val + 1)) (n.choose 2) 1 (roundDelta n k) (seed.2 r) x := by
  rfl

/-- `connEncode` maps `0` to `0`. -/
theorem connEncode_zero (n k : ℕ) (seed : ConnSeed n k) :
    connEncode n k seed 0 = 0 := by
  apply Prod.ext
  · exact agmEncode_zero n seed.1
  · funext r
    exact sfEncode_zero _ _ _ _ (seed.2 r)

/-- `connEncode` is additive. -/
theorem connEncode_add (n k : ℕ) (seed : ConnSeed n k) (x y : Fin (n.choose 2) → ℤ) :
    connEncode n k seed (x + y) = connEncode n k seed x + connEncode n k seed y := by
  apply Prod.ext
  · exact agmEncode_add n seed.1 x y
  · funext r
    exact sfEncode_add _ _ _ _ (seed.2 r) x y

/-- Coordinatewise signed update vector on `Fin (n.choose 2)` induced by stream update `u` at
vertex `v` (`main.tex:322-324`). -/
noncomputable def updateVertexDeltaFin {n : ℕ} (u : GraphStreamUpdate n) (v : Fin n) :
    Fin (n.choose 2) → ℤ :=
  fun idx ↦ updateVertexDelta u v ((orderedPairEquivFin n).symm idx)

/-- `updateVertexDeltaFin u v` vanishes for every vertex `v` not incident to `u.pair`. -/
theorem updateVertexDeltaFin_eq_zero_of_ne {n : ℕ} (u : GraphStreamUpdate n) {v : Fin n}
    (h1 : v ≠ u.pair.fst) (h2 : v ≠ u.pair.snd) :
    updateVertexDeltaFin u v = 0 := by
  funext idx
  exact updateVertexDelta_eq_zero_of_ne u h1 h2 _

/-- Single-update transition function on `ConnSketchState n k` (`main.tex:322-324`): modifies only
the two endpoint sketches `u.pair.fst` and `u.pair.snd` by adding their linear encodings. -/
noncomputable def connStreamUpdate {n k : ℕ} (st : ConnSketchState n k)
    (u : GraphStreamUpdate n) : ConnSketchState n k :=
  (st.1, fun v ↦
    if v = u.pair.fst ∨ v = u.pair.snd then
      st.2 v + connEncode n k st.1 (updateVertexDeltaFin u v)
    else st.2 v)

/-- Folding `connStreamUpdate` over any valid dynamic graph stream `s` from `(seed, 0)` reproduces
the exact vertex incidence sketches of `streamGraph s` (`main.tex:322-324`). -/
theorem foldl_connStreamUpdate_eq {n k : ℕ} (seed : ConnSeed n k)
    {s : List (GraphStreamUpdate n)} (hs : IsValidGraphStream s) :
    s.foldl connStreamUpdate (seed, 0) =
      (seed, fun v ↦ connEncode n k seed (vertexIncidenceFin (streamGraph s) v)) := by
  have hgen : ∀ (init : Fin n → ConnVertexSketch n k) (t : List (GraphStreamUpdate n)),
      t.foldl connStreamUpdate (seed, init) =
        (seed, fun v ↦ init v +
          connEncode n k seed (fun idx ↦ (t.map fun u ↦ updateVertexDeltaFin u v idx).sum)) := by
    intro init t
    induction t generalizing init with
    | nil =>
      refine Prod.ext rfl ?_
      funext v
      have h0 : (fun _idx : Fin (n.choose 2) ↦ (0 : ℤ)) = 0 := rfl
      simp only [List.foldl_nil, List.map_nil, List.sum_nil, h0, connEncode_zero, add_zero]
    | cons u rest ih =>
      rw [List.foldl_cons]
      have hupd : connStreamUpdate (seed, init) u =
          (seed, fun v ↦ init v + connEncode n k seed (updateVertexDeltaFin u v)) := by
        refine Prod.ext rfl ?_
        funext v
        unfold connStreamUpdate
        dsimp only
        by_cases hv : v = u.pair.fst ∨ v = u.pair.snd
        · rw [ite_eq_left hv]
        · push Not at hv
          rw [ite_eq_right (by tauto), updateVertexDeltaFin_eq_zero_of_ne u hv.1 hv.2,
            connEncode_zero, add_zero]
      rw [hupd, ih]
      refine Prod.ext rfl ?_
      dsimp only
      funext v
      rw [add_assoc, ← connEncode_add]
      congr 2
  rw [hgen 0 s]
  refine Prod.ext rfl ?_
  dsimp only
  funext v
  rw [Pi.zero_apply, zero_add]
  congr 1
  funext idx
  rw [vertexIncidenceFin_apply]
  exact sum_updateVertexDelta_eq_vertexIncidence hs v ((orderedPairEquivFin n).symm idx)

/-! ### Claim 3.1: Exact and asymptotic sketch bit-space bounds (`main.tex:328-336`) -/

/-- Exact bit-length of one per-vertex connectivity sketch `ConnVertexSketch n k`. -/
noncomputable def connVertexBits (n k : ℕ) : ℕ :=
  agmVertexBits n +
    ∑ r : Fin (numRounds n k),
      sfVertexBits (roundTarget n k (r.val + 1)) (n.choose 2) 1 (roundDelta n k)

/-- Exact bit-length of the shared connectivity seed `ConnSeed n k`. -/
noncomputable def connSeedBits (n k : ℕ) : ℕ :=
  agmSeedBits n +
    ∑ r : Fin (numRounds n k),
      sfSeedBits (roundTarget n k (r.val + 1)) (n.choose 2) (roundDelta n k)

/-- Exact total bit-length of `ConnSketchState n k` (shared seed plus all `n` vertex sketches). -/
noncomputable def connTotalBits (n k : ℕ) : ℕ :=
  connSeedBits n k + n * connVertexBits n k

/-- Cardinality of `ConnVertexSketch n k` is at most `2 ^ connVertexBits n k`. -/
theorem card_connVertexSketch_le_two_pow (n k : ℕ) :
    Fintype.card (ConnVertexSketch n k) ≤ 2 ^ connVertexBits n k := by
  unfold ConnVertexSketch connVertexBits
  rw [Fintype.card_prod, pow_add]
  refine Nat.mul_le_mul (card_agmVertexSketch_le_two_pow n) ?_
  rw [Fintype.card_pi]
  calc ∏ r : Fin (numRounds n k),
        Fintype.card (SupportFindVertexSketch
          (roundTarget n k (r.val + 1)) (n.choose 2) 1 (roundDelta n k))
      ≤ ∏ r : Fin (numRounds n k),
          2 ^ sfVertexBits (roundTarget n k (r.val + 1)) (n.choose 2) 1 (roundDelta n k) :=
        Finset.prod_le_prod (fun r _ ↦ card_sfVertexSketch_le_two_pow _ _ _ _)
    _ = 2 ^ ∑ r : Fin (numRounds n k),
          sfVertexBits (roundTarget n k (r.val + 1)) (n.choose 2) 1 (roundDelta n k) :=
        Finset.prod_pow_eq_pow_sum _ _ _

/-- Cardinality of `ConnSeed n k` is at most `2 ^ connSeedBits n k`. -/
theorem card_connSeed_le_two_pow (n k : ℕ) :
    Fintype.card (ConnSeed n k) ≤ 2 ^ connSeedBits n k := by
  unfold ConnSeed connSeedBits
  rw [Fintype.card_prod, pow_add]
  refine Nat.mul_le_mul (card_agmSeed_le_two_pow n) ?_
  rw [Fintype.card_pi]
  calc ∏ r : Fin (numRounds n k),
        Fintype.card (SupportFindSeed (roundTarget n k (r.val + 1)) (n.choose 2) (roundDelta n k))
      ≤ ∏ r : Fin (numRounds n k),
          2 ^ sfSeedBits (roundTarget n k (r.val + 1)) (n.choose 2) (roundDelta n k) :=
        Finset.prod_le_prod (fun r _ ↦ card_sfSeed_le_two_pow _ _ _)
    _ = 2 ^ ∑ r : Fin (numRounds n k),
          sfSeedBits (roundTarget n k (r.val + 1)) (n.choose 2) (roundDelta n k) :=
        Finset.prod_pow_eq_pow_sum _ _ _

/-- Cardinality of `ConnSketchState n k` is at most `2 ^ connTotalBits n k`. -/
theorem card_connSketchState_le_two_pow (n k : ℕ) :
    Fintype.card (ConnSketchState n k) ≤ 2 ^ connTotalBits n k := by
  unfold ConnSketchState connTotalBits
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_add]
  refine Nat.mul_le_mul (card_connSeed_le_two_pow n k) ?_
  calc (Fintype.card (ConnVertexSketch n k)) ^ n
      ≤ (2 ^ connVertexBits n k) ^ n := Nat.pow_le_pow_left (card_connVertexSketch_le_two_pow n k) n
    _ = 2 ^ (n * connVertexBits n k) := by rw [← pow_mul, mul_comm]

/-- Helper bound: `∑ r : Fin (numRounds n k), (roundTarget n k (r.val + 1) : ℝ) ≤ 4 * (k : ℝ)`. -/
private theorem sum_roundTarget_le_four_mul_k (n k : ℕ) :
    ∑ r : Fin (numRounds n k), (roundTarget n k (r.val + 1) : ℝ) ≤ 4 * (k : ℝ) := by
  have hgeo : ∀ R : ℕ, ∑ r : Fin R, (2 : ℕ) ^ (r.val + 1) ≤ 2 ^ (R + 1) := by
    intro R
    induction R with
    | zero => simp
    | succ R ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have : 2 ^ (R + 1 + 1) = 2 ^ (R + 1) + 2 ^ (R + 1) := by rw [pow_succ]; ring
      omega
  have hsum_nat : ∑ r : Fin (numRounds n k), roundTarget n k (r.val + 1) ≤ 4 * k := by
    by_cases hR : numRounds n k = 0
    · rw [hR]; simp
    · have hkEff_gt : 1 < kEff n k := by
        by_contra hle
        push Not at hle
        have hclog0 : Nat.clog 2 (kEff n k) = 0 := Nat.clog_of_right_le_one hle 2
        exact hR hclog0
      have hpred : 2 ^ (numRounds n k - 1) < kEff n k :=
        Nat.pow_pred_clog_lt_self 2 hkEff_gt
      have hpow_le : 2 ^ (numRounds n k + 1) ≤ 4 * kEff n k := by
        have hpos : 1 ≤ numRounds n k := Nat.pos_of_ne_zero hR
        have hsplit : numRounds n k + 1 = (numRounds n k - 1) + 2 := by omega
        rw [hsplit, pow_add]
        omega
      have hkEff_le : kEff n k ≤ k := min_le_left k n
      calc ∑ r : Fin (numRounds n k), roundTarget n k (r.val + 1)
          ≤ ∑ r : Fin (numRounds n k), 2 ^ (r.val + 1) :=
            Finset.sum_le_sum fun r _ ↦ min_le_left _ _
        _ ≤ 2 ^ (numRounds n k + 1) := hgeo (numRounds n k)
        _ ≤ 4 * kEff n k := hpow_le
        _ ≤ 4 * k := by omega
  exact_mod_cast hsum_nat

/-- **Claim 3.1** (`main.tex:328-336`, all `n ≥ 2` and `k ≥ 1`): there exists a universal constant
`C > 0` such that for all `2 ≤ n` and `1 ≤ k`, each per-vertex sketch uses at most
`C * (log n)^2 * max k (log n * log (max 2 k))` bits and the full sketch (including shared seed)
uses at most `C * n * (log n)^2 * max k (log n * log (max 2 k))` bits. -/
theorem claim_sketch_size :
    ∃ C > (0 : ℝ), ∀ {n k : ℕ}, 2 ≤ n → 1 ≤ k →
      (connVertexBits n k : ℝ) ≤
        C * (Real.log (n : ℝ)) ^ 2 *
          max (k : ℝ) (Real.log (n : ℝ) * Real.log ((max 2 k : ℕ) : ℝ)) ∧
      (connTotalBits n k : ℝ) ≤
        C * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 *
          max (k : ℝ) (Real.log (n : ℝ) * Real.log ((max 2 k : ℕ) : ℝ)) := by
  obtain ⟨C_agm, hC_agm_pos, hC_agm⟩ := agm_space_bound
  obtain ⟨C_sf, hC_sf_pos, hC_sf⟩ := lemma_find_support_space 1 le_rfl
  refine ⟨2 * C_agm + 512 * C_sf, by positivity, fun {n k} hn hk ↦ ?_⟩
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogn : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hlogk : (1 : ℝ) / 2 ≤ Real.log ((max 2 k : ℕ) : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast le_max_left 2 k))
  set W : ℝ := max (k : ℝ) (Real.log (n : ℝ) * Real.log ((max 2 k : ℕ) : ℝ))
  have hW_pos : (0 : ℝ) < W :=
    lt_of_lt_of_le (by exact_mod_cast hk : (0 : ℝ) < k) (le_max_left _ _)
  have hlogn_le_2W : Real.log (n : ℝ) ≤ 2 * W := by
    have h1 : Real.log (n : ℝ) * Real.log ((max 2 k : ℕ) : ℝ) ≤ W := le_max_right _ _
    nlinarith
  have hR_le : (numRounds n k : ℝ) ≤ 4 * Real.log ((max 2 k : ℕ) : ℝ) := by
    have hle1 : numRounds n k ≤ Nat.clog 2 (max 2 k) := by
      unfold numRounds kEff
      exact Nat.clog_mono_right 2 ((min_le_left k n).trans (le_max_right 2 k))
    have hle2 := nat_clog_two_le_four_mul_log (a := max 2 k) (le_max_left 2 k)
    exact (by exact_mod_cast hle1 : (numRounds n k : ℝ) ≤ Nat.clog 2 (max 2 k)).trans hle2
  have hsum_t : ∑ r : Fin (numRounds n k),
        max (roundTarget n k (r.val + 1) : ℝ) (Real.log (1 / roundDelta n k)) ≤ 128 * W := by
    have hlogδ : Real.log (1 / roundDelta n k) ≤ 15 * Real.log (n : ℝ) := log_inv_roundDelta_le hn k
    have hlogδ_nn : 0 ≤ Real.log (1 / roundDelta n k) := by
      have h0 := roundDelta_pos hn k
      have h1 := roundDelta_lt_one hn k
      exact Real.log_nonneg (by rw [one_le_div h0]; exact h1.le)
    calc ∑ r : Fin (numRounds n k),
          max (roundTarget n k (r.val + 1) : ℝ) (Real.log (1 / roundDelta n k))
        ≤ ∑ r : Fin (numRounds n k),
            ((roundTarget n k (r.val + 1) : ℝ) + Real.log (1 / roundDelta n k)) := by
          refine Finset.sum_le_sum fun r _ ↦ max_le ?_ ?_ <;> linarith [
            (Nat.cast_nonneg (roundTarget n k (r.val + 1)) : (0 : ℝ) ≤ _)]
      _ = (∑ r : Fin (numRounds n k), (roundTarget n k (r.val + 1) : ℝ)) +
            (numRounds n k : ℝ) * Real.log (1 / roundDelta n k) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ 4 * (k : ℝ) + (4 * Real.log ((max 2 k : ℕ) : ℝ)) * (15 * Real.log (n : ℝ)) := by
          gcongr
          exact sum_roundTarget_le_four_mul_k n k
      _ = 4 * (k : ℝ) + 60 * (Real.log (n : ℝ) * Real.log ((max 2 k : ℕ) : ℝ)) := by ring
      _ ≤ 4 * W + 60 * W := by
          have hkW : (k : ℝ) ≤ W := le_max_left _ _
          have hlW : Real.log (n : ℝ) * Real.log ((max 2 k : ℕ) : ℝ) ≤ W := le_max_right _ _
          linarith
      _ ≤ 128 * W := by linarith
  -- Uniform bound on each SupportFind round for `m = max (n.choose 2) 2 ≤ n^2`
  set mEff : ℕ := max (n.choose 2) 2
  have hmEff_ge : 2 ≤ mEff := le_max_right _ _
  have hmEff_le : mEff ≤ n ^ 2 := by
    refine max_le ?_ (by nlinarith)
    rw [Nat.choose_two_right]
    calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
      _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      _ = n ^ 2 := (sq n).symm
  have hlog_mEff : Real.log (mEff : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have h1 : Real.log (mEff : ℝ) ≤ Real.log ((n ^ 2 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hmEff_le)
    have h2 : Real.log ((n ^ 2 : ℕ) : ℝ) = 2 * Real.log (n : ℝ) := by
      push_cast; rw [Real.log_pow]; ring
    linarith
  have hlog_mEff_sq : (Real.log (mEff : ℝ)) ^ 2 ≤ 4 * (Real.log (n : ℝ)) ^ 2 := by
    have hm_nn : 0 ≤ Real.log (mEff : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ mEff))
    nlinarith
  have hsf_round : ∀ r : Fin (numRounds n k),
      (sfVertexBits (roundTarget n k (r.val + 1)) (n.choose 2) 1 (roundDelta n k) : ℝ) ≤
        4 * C_sf * max (roundTarget n k (r.val + 1) : ℝ) (Real.log (1 / roundDelta n k)) *
          (Real.log (n : ℝ)) ^ 2 ∧
      ((sfSeedBits (roundTarget n k (r.val + 1)) (n.choose 2) (roundDelta n k) +
          n * sfVertexBits (roundTarget n k (r.val + 1)) (n.choose 2) 1 (roundDelta n k) : ℕ) :
          ℝ) ≤
        4 * C_sf * max (roundTarget n k (r.val + 1) : ℝ) (Real.log (1 / roundDelta n k)) *
          (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    intro r
    have hkr : 1 ≤ roundTarget n k (r.val + 1) := one_le_roundTarget (by omega) hk _
    have hδ0 := roundDelta_pos hn k
    have hδ1 := roundDelta_lt_one hn k
    have hm1 : 1 ≤ mEff ^ 1 := by rw [pow_one]; omega
    obtain ⟨hv, ht⟩ := hC_sf (n := n) hkr (by omega) hmEff_ge hδ0 hδ1 hm1
    have hv_mono :
        sfVertexBits (roundTarget n k (r.val + 1)) (n.choose 2) 1 (roundDelta n k) ≤
          sfVertexBits (roundTarget n k (r.val + 1)) mEff 1 (roundDelta n k) := by
      by_cases hch : 2 ≤ n.choose 2
      · rw [show mEff = n.choose 2 from max_eq_left hch]
      · have hch1 : n.choose 2 = 1 := by
          have : 1 ≤ n.choose 2 := by
            rw [Nat.choose_two_right]
            have : 2 ≤ n * (n - 1) := by
              have h1 : 1 ≤ n - 1 := by omega
              nlinarith
            omega
          omega
        rw [show mEff = 2 from max_eq_right (by omega), hch1]
        exact sfVertexBits_one_le_two _ _
    have hs_mono :
        sfSeedBits (roundTarget n k (r.val + 1)) (n.choose 2) (roundDelta n k) ≤
          sfSeedBits (roundTarget n k (r.val + 1)) mEff (roundDelta n k) := by
      by_cases hch : 2 ≤ n.choose 2
      · rw [show mEff = n.choose 2 from max_eq_left hch]
      · have hch1 : n.choose 2 = 1 := by
          have : 1 ≤ n.choose 2 := by
            rw [Nat.choose_two_right]
            have : 2 ≤ n * (n - 1) := by
              have h1 : 1 ≤ n - 1 := by omega
              nlinarith
            omega
          omega
        rw [show mEff = 2 from max_eq_right (by omega), hch1, sfSeedBits_one_eq_two]
    have hT_nn : 0 ≤ max (roundTarget n k (r.val + 1) : ℝ) (Real.log (1 / roundDelta n k)) :=
      le_trans (Nat.cast_nonneg _) (le_max_left _ _)
    refine ⟨?_, ?_⟩
    · calc (sfVertexBits (roundTarget n k (r.val + 1)) (n.choose 2) 1 (roundDelta n k) : ℝ)
          ≤ (sfVertexBits (roundTarget n k (r.val + 1)) mEff 1 (roundDelta n k) : ℝ) := by
            exact_mod_cast hv_mono
        _ ≤ C_sf * max (roundTarget n k (r.val + 1) : ℝ) (Real.log (1 / roundDelta n k)) *
              (Real.log (mEff : ℝ)) ^ 2 := hv
        _ ≤ C_sf * max (roundTarget n k (r.val + 1) : ℝ) (Real.log (1 / roundDelta n k)) *
              (4 * (Real.log (n : ℝ)) ^ 2) := by gcongr
        _ = 4 * C_sf * max (roundTarget n k (r.val + 1) : ℝ) (Real.log (1 / roundDelta n k)) *
              (Real.log (n : ℝ)) ^ 2 := by ring
    · have hsum_mono :
          sfSeedBits (roundTarget n k (r.val + 1)) (n.choose 2) (roundDelta n k) +
            n * sfVertexBits (roundTarget n k (r.val + 1)) (n.choose 2) 1 (roundDelta n k) ≤
          sfSeedBits (roundTarget n k (r.val + 1)) mEff (roundDelta n k) +
            n * sfVertexBits (roundTarget n k (r.val + 1)) mEff 1 (roundDelta n k) :=
        Nat.add_le_add hs_mono (Nat.mul_le_mul_left n hv_mono)
      calc ((sfSeedBits (roundTarget n k (r.val + 1)) (n.choose 2) (roundDelta n k) +
              n * sfVertexBits (roundTarget n k (r.val + 1)) (n.choose 2) 1 (roundDelta n k) : ℕ) :
              ℝ)
          ≤ ((sfSeedBits (roundTarget n k (r.val + 1)) mEff (roundDelta n k) +
              n * sfVertexBits (roundTarget n k (r.val + 1)) mEff 1 (roundDelta n k) : ℕ) : ℝ) := by
            exact_mod_cast hsum_mono
        _ ≤ C_sf * max (roundTarget n k (r.val + 1) : ℝ) (Real.log (1 / roundDelta n k)) *
              (n : ℝ) * (Real.log (mEff : ℝ)) ^ 2 := ht
        _ ≤ C_sf * max (roundTarget n k (r.val + 1) : ℝ) (Real.log (1 / roundDelta n k)) *
              (n : ℝ) * (4 * (Real.log (n : ℝ)) ^ 2) := by gcongr
        _ = 4 * C_sf * max (roundTarget n k (r.val + 1) : ℝ) (Real.log (1 / roundDelta n k)) *
              (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by ring
  obtain ⟨hagm_v, hagm_tot⟩ := hC_agm hn
  have hlog3 : (Real.log (n : ℝ)) ^ 3 ≤ 2 * (Real.log (n : ℝ)) ^ 2 * W := by
    have hcub : (Real.log (n : ℝ)) ^ 3 = (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) := by ring
    rw [hcub]
    nlinarith [sq_nonneg (Real.log (n : ℝ))]
  refine ⟨?_, ?_⟩
  · unfold connVertexBits
    push_cast
    calc (agmVertexBits n : ℝ) + ∑ r : Fin (numRounds n k),
            (sfVertexBits (roundTarget n k (r.val + 1)) (n.choose 2) 1 (roundDelta n k) : ℝ)
        ≤ C_agm * (Real.log (n : ℝ)) ^ 3 + ∑ r : Fin (numRounds n k),
            (4 * C_sf * max (roundTarget n k (r.val + 1) : ℝ) (Real.log (1 / roundDelta n k)) *
              (Real.log (n : ℝ)) ^ 2) :=
          add_le_add hagm_v (Finset.sum_le_sum fun r _ ↦ (hsf_round r).1)
      _ = C_agm * (Real.log (n : ℝ)) ^ 3 +
            (4 * C_sf * (Real.log (n : ℝ)) ^ 2) *
              ∑ r : Fin (numRounds n k),
                max (roundTarget n k (r.val + 1) : ℝ) (Real.log (1 / roundDelta n k)) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ ≤ C_agm * (2 * (Real.log (n : ℝ)) ^ 2 * W) +
            (4 * C_sf * (Real.log (n : ℝ)) ^ 2) * (128 * W) := by
          gcongr
      _ = (2 * C_agm + 512 * C_sf) * (Real.log (n : ℝ)) ^ 2 * W := by ring
  · have htot_split : connTotalBits n k =
        (agmSeedBits n + n * agmVertexBits n) +
          ∑ r : Fin (numRounds n k),
            (sfSeedBits (roundTarget n k (r.val + 1)) (n.choose 2) (roundDelta n k) +
              n * sfVertexBits (roundTarget n k (r.val + 1)) (n.choose 2) 1 (roundDelta n k)) := by
      unfold connTotalBits connSeedBits connVertexBits
      rw [Nat.mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      omega
    rw [htot_split]
    push_cast
    calc ((agmSeedBits n : ℝ) + (n : ℝ) * (agmVertexBits n : ℝ)) +
          ∑ r : Fin (numRounds n k),
            ((sfSeedBits (roundTarget n k (r.val + 1)) (n.choose 2) (roundDelta n k) : ℝ) +
              (n : ℝ) *
                (sfVertexBits (roundTarget n k (r.val + 1)) (n.choose 2) 1 (roundDelta n k) : ℝ))
        ≤ C_agm * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 + ∑ r : Fin (numRounds n k),
            (4 * C_sf * max (roundTarget n k (r.val + 1) : ℝ) (Real.log (1 / roundDelta n k)) *
              (n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
          refine add_le_add (by exact_mod_cast hagm_tot) (Finset.sum_le_sum fun r _ ↦ ?_)
          exact_mod_cast (hsf_round r).2
      _ = C_agm * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 +
            (4 * C_sf * (n : ℝ) * (Real.log (n : ℝ)) ^ 2) *
              ∑ r : Fin (numRounds n k),
                max (roundTarget n k (r.val + 1) : ℝ) (Real.log (1 / roundDelta n k)) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ ≤ C_agm * (n : ℝ) * (2 * (Real.log (n : ℝ)) ^ 2 * W) +
            (4 * C_sf * (n : ℝ) * (Real.log (n : ℝ)) ^ 2) * (128 * W) := by
          gcongr
      _ = (2 * C_agm + 512 * C_sf) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 * W := by ring

/-- **Claim 3.1** (`main.tex:328-336`) in literal `max k (log n * log k)` form for all `n ≥ 2` and
`k ≥ 2` (where `max 2 k = k`). -/
theorem claim_sketch_size_ge_two :
    ∃ C > (0 : ℝ), ∀ {n k : ℕ}, 2 ≤ n → 2 ≤ k →
      (connVertexBits n k : ℝ) ≤
        C * (Real.log (n : ℝ)) ^ 2 * max (k : ℝ) (Real.log (n : ℝ) * Real.log (k : ℝ)) ∧
      (connTotalBits n k : ℝ) ≤
        C * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 *
          max (k : ℝ) (Real.log (n : ℝ) * Real.log (k : ℝ)) := by
  obtain ⟨C, hCpos, hC⟩ := claim_sketch_size
  refine ⟨C, hCpos, fun {n k} hn hk ↦ ?_⟩
  have h := hC hn (by omega : 1 ≤ k)
  rwa [max_eq_right hk] at h

/-! ### Algorithm 1: Querying a $k$-connectivity certificate (`main.tex:370-404`) -/

/-- The family $\mathcal{S}_r$ of non-trivial cuts `S` of `H` with fewer than `t` crossing edges
(Algorithm 1 Line 6, `main.tex:390`). -/
noncomputable def smallCuts {n : ℕ} (H : SimpleGraph (Fin n)) (t : ℕ) :
    Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun S : Finset (Fin n) ↦
    S.Nonempty ∧ S ≠ Finset.univ ∧ (cutEdges H S).card < t

/-- Membership criterion for `smallCuts H t`. -/
theorem mem_smallCuts {n : ℕ} (H : SimpleGraph (Fin n)) (t : ℕ) (S : Finset (Fin n)) :
    S ∈ smallCuts H t ↔ IsNonTrivialCut S ∧ (cutEdges H S).card < t := by
  classical
  simp [smallCuts, IsNonTrivialCut, and_assoc]

/-- Query the round-`r` `SupportFind` sketch on cut `S` and map coordinates back to
`OrderedPair n` (Algorithm 1 Line 8, `main.tex:392`). -/
noncomputable def queryCutEdges {n k : ℕ} (r : Fin (numRounds n k))
    (sk : Fin n → ConnVertexSketch n k) (S : Finset (Fin n)) : Finset (OrderedPair n) :=
  (sfQuery (fun v ↦ (sk v).2 r) S).image (orderedPairEquivFin n).symm

/-- One iteration `r` (Lines 6–11 of Algorithm 1, `main.tex:390-395`) applied to `H = G_{r-1}`:
either terminates immediately at Line 10 with a negative cut certificate (`Sum.inl`) or outputs
the augmented graph `G_r` at Line 11 (`Sum.inr`). -/
noncomputable def queryRound {n k : ℕ} (r : Fin (numRounds n k))
    (sk : Fin n → ConnVertexSketch n k) (H : SimpleGraph (Fin n)) :
    ConnectivityCertificate n ⊕ SimpleGraph (Fin n) := by
  classical
  let t := roundTarget n k (r.val + 1)
  let cuts := smallCuts H t
  by_cases hsmall : ∃ S ∈ cuts, (queryCutEdges r sk S).card < t
  · exact Sum.inl (.neg (Classical.choose hsmall) (queryCutEdges r sk (Classical.choose hsmall)))
  · exact Sum.inr (H ⊔ graphOfPairs (cuts.biUnion fun S ↦ queryCutEdges r sk S))

/-- Execute the first `r` iterations of the `for` loop in Algorithm 1 (`0 ≤ r ≤ numRounds n k`,
Lines 5–11 of `main.tex:389-395`) starting from `G_0`. -/
noncomputable def queryLoop {n k : ℕ} (sk : Fin n → ConnVertexSketch n k)
    (G0 : SimpleGraph (Fin n)) :
    (r : ℕ) → r ≤ numRounds n k → ConnectivityCertificate n ⊕ SimpleGraph (Fin n)
  | 0, _ => Sum.inr G0
  | r + 1, hr =>
    match queryLoop sk G0 r (Nat.le_of_succ_le hr) with
    | Sum.inl cert => Sum.inl cert
    | Sum.inr H => queryRound ⟨r, hr⟩ sk H

/-- **Algorithm 1** (`alg:k-conn-sketch`, `main.tex:370-404`): query a $k$-connectivity
certificate directly from the sketch state `(seed, sk)`. -/
noncomputable def queryCertificate {n k : ℕ} (seed : ConnSeed n k)
    (sk : Fin n → ConnVertexSketch n k) : ConnectivityCertificate n := by
  classical
  exact if hn : 0 < n then
    let G0 := agmQuery seed.1 (fun v ↦ (sk v).1)
    if G0.Connected then
      match queryLoop sk G0 (numRounds n k) le_rfl with
      | Sum.inl cert => cert
      | Sum.inr GR => .pos GR
    else
      .neg (compVertices G0 (G0.connectedComponentMk ⟨0, hn⟩)) ∅
  else
    .pos ⊥

/-! ### Shared probabilistic analysis of Algorithm 1 (`main.tex:411-457`) -/

/-- `queryLoop` up to step `r` depends only on the `SupportFind` sketches of rounds `i < r`. -/
private theorem queryLoop_eq_of_prefix_eq {n k : ℕ}
    {sk₁ sk₂ : Fin n → ConnVertexSketch n k} {G0 : SimpleGraph (Fin n)} :
    ∀ (r : ℕ) (hr : r ≤ numRounds n k),
      (∀ i : Fin (numRounds n k), i.val < r → ∀ v, (sk₁ v).2 i = (sk₂ v).2 i) →
      queryLoop sk₁ G0 r hr = queryLoop sk₂ G0 r hr := by
  intro r
  induction r with
  | zero => intro _ _; rfl
  | succ r ih =>
    intro hr hpref
    change (match queryLoop sk₁ G0 r (Nat.le_of_succ_le hr) with
        | Sum.inl cert => Sum.inl cert
        | Sum.inr H => queryRound ⟨r, hr⟩ sk₁ H) =
      (match queryLoop sk₂ G0 r (Nat.le_of_succ_le hr) with
        | Sum.inl cert => Sum.inl cert
        | Sum.inr H => queryRound ⟨r, hr⟩ sk₂ H)
    have hprev := ih (Nat.le_of_succ_le hr) fun i hi ↦ hpref i (Nat.lt_succ_of_lt hi)
    rw [hprev]
    cases queryLoop sk₂ G0 r (Nat.le_of_succ_le hr) with
    | inl cert => rfl
    | inr H =>
      have hcut_eq : queryCutEdges ⟨r, hr⟩ sk₁ = queryCutEdges ⟨r, hr⟩ sk₂ := by
        funext S
        unfold queryCutEdges
        have hfn : (fun v ↦ (sk₁ v).2 ⟨r, hr⟩) = (fun v ↦ (sk₂ v).2 ⟨r, hr⟩) := by
          funext v; exact hpref ⟨r, hr⟩ (Nat.lt_succ_self r) v
        rw [hfn]
      unfold queryRound
      simp only [hcut_eq]

/-- When `sfQuery` returns a valid `SupportFind` answer for `cutIncidenceFin G S`,
`queryCutEdges` returns a subset of `cutEdges G S` of cardinality `min t (cutEdges G S).card`. -/
private theorem queryCutEdges_spec {n k : ℕ} (G : SimpleGraph (Fin n)) (seed : ConnSeed n k)
    (r : Fin (numRounds n k)) (S : Finset (Fin n))
    (hgood : IsSupportFindAnswer (roundTarget n k (r.val + 1)) (cutIncidenceFin G S)
      (sfQuery (fun v ↦ (connEncode n k seed (vertexIncidenceFin G v)).2 r) S)) :
    queryCutEdges r (fun v ↦ connEncode n k seed (vertexIncidenceFin G v)) S ⊆ cutEdges G S ∧
      (queryCutEdges r (fun v ↦ connEncode n k seed (vertexIncidenceFin G v)) S).card =
        min (roundTarget n k (r.val + 1)) (cutEdges G S).card := by
  obtain ⟨hsub, hcard⟩ := (isSupportFindAnswer_iff _ _ _).mp hgood
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp he
    exact (mem_vectorSupport_cutIncidenceFin G S idx).mp (hsub hidx)
  · unfold queryCutEdges
    rw [Finset.card_image_of_injective _ (orderedPairEquivFin n).symm.injective, hcard,
      card_vectorSupport_cutIncidenceFin]

/-- Round-`r` failure predicate on a seed `seed : ConnSeed n k`: the algorithm enters iteration `r`
with a `roundTarget n k r`-edge-connected graph `H`, yet `SupportFind` fails on some cut in
`smallCuts H (roundTarget n k (r + 1))`. -/
private def RoundBad {n k : ℕ} (G : SimpleGraph (Fin n)) (r : Fin (numRounds n k))
    (seed : ConnSeed n k) : Prop :=
  let skG := fun v ↦ connEncode n k seed (vertexIncidenceFin G v)
  let G0 := agmQuery seed.1 (fun v ↦ (skG v).1)
  match queryLoop skG G0 r.val r.isLt.le with
  | Sum.inl _ => False
  | Sum.inr H =>
    H.IsEdgeConnected (roundTarget n k r.val) ∧
      ∃ S ∈ smallCuts H (roundTarget n k (r.val + 1)),
        ¬ IsSupportFindAnswer (roundTarget n k (r.val + 1)) (cutIncidenceFin G S)
            (sfQuery (fun v ↦ (skG v).2 r) S)

/-- Per-round failure density bound: for each `r : Fin (numRounds n k)`, `RoundBad G r` holds on
at most a `16 * n ^ 4 * roundDelta n k` fraction of seeds. -/
private theorem dens_roundBad_le {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (G : SimpleGraph (Fin n))
    (r : Fin (numRounds n k)) [DecidablePred (RoundBad (k := k) G r)] :
    ((Finset.univ.filter (RoundBad (k := k) G r)).dens : ℝ) ≤
      16 * (n : ℝ) ^ 4 * roundDelta n k := by
  classical
  let R := numRounds n k
  let t := roundTarget n k (r.val + 1)
  let δ := roundDelta n k
  let SeedR := SupportFindSeed t (n.choose 2) δ
  let RestSF := (i : { j : Fin R // j ≠ r }) →
    SupportFindSeed (roundTarget n k (i.1.val + 1)) (n.choose 2) δ
  let piSplit := Equiv.piSplitAt r
    (fun i : Fin R ↦ SupportFindSeed (roundTarget n k (i.val + 1)) (n.choose 2) δ)
  let splitEquiv : ConnSeed n k ≃ SeedR × (AgmSeed n × RestSF) :=
    ((Equiv.refl (AgmSeed n)).prodCongr piSplit).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        (((Equiv.prodComm (AgmSeed n) SeedR).prodCongr (Equiv.refl RestSF)).trans
          (Equiv.prodAssoc _ _ _)))
  rw [← Fintype.expect_boole (𝕜 := ℝ)]
  have hreidx : (𝔼 seed : ConnSeed n k, if RoundBad (k := k) G r seed then (1 : ℝ) else 0) =
      𝔼 q : SeedR × (AgmSeed n × RestSF),
        if RoundBad (k := k) G r (splitEquiv.symm q) then (1 : ℝ) else 0 :=
    Fintype.expect_equiv splitEquiv _ _ fun seed ↦ by simp
  rw [hreidx, Fintype.expect_prod_type, Finset.expect_comm]
  refine expect_le Finset.univ_nonempty fun rest _ ↦ ?_
  -- Fix a reference seed `sRef` to name the prefix outcome `res₀` (which is independent of `s_r`)
  obtain ⟨s0_r⟩ := (inferInstance : Nonempty SeedR)
  let seedOf (s_r : SeedR) : ConnSeed n k := splitEquiv.symm (s_r, rest)
  have hfst_eq : ∀ s_r : SeedR, (seedOf s_r).1 = rest.1 := fun s_r ↦ by
    simp [seedOf, splitEquiv]
  have hsnd_r : ∀ s_r : SeedR, (seedOf s_r).2 r = s_r := by
    intro s_r
    change (piSplit.symm (s_r, rest.2)) r = s_r
    unfold piSplit
    rw [Equiv.piSplitAt_symm_apply]
    simp
  have hsnd_ne : ∀ (s_r : SeedR) (i : Fin R) (hi : i ≠ r),
      (seedOf s_r).2 i = rest.2 ⟨i, hi⟩ := by
    intro s_r i hi
    change (piSplit.symm (s_r, rest.2)) i = rest.2 ⟨i, hi⟩
    unfold piSplit
    rw [Equiv.piSplitAt_symm_apply]
    exact dite_eq_right hi
  let skOf (s_r : SeedR) (v : Fin n) : ConnVertexSketch n k :=
    connEncode n k (seedOf s_r) (vertexIncidenceFin G v)
  let G0_rest : SimpleGraph (Fin n) :=
    agmQuery rest.1 (fun v ↦ agmEncode n rest.1 (vertexIncidenceFin G v))
  have hG0_eq : ∀ s_r : SeedR,
      agmQuery (seedOf s_r).1 (fun v ↦ (skOf s_r v).1) = G0_rest := by
    intro s_r
    simp only [skOf, connEncode_fst, hfst_eq]
    rfl
  let res₀ := queryLoop (skOf s0_r) G0_rest r.val r.isLt.le
  have hloop_const : ∀ s_r : SeedR,
      queryLoop (skOf s_r) (agmQuery (seedOf s_r).1 (fun v ↦ (skOf s_r v).1)) r.val r.isLt.le =
        res₀ := by
    intro s_r
    rw [hG0_eq s_r]
    refine queryLoop_eq_of_prefix_eq r.val r.isLt.le fun i hi v ↦ ?_
    have hne : i ≠ r := fun heq ↦ by rw [heq] at hi; exact lt_irrefl _ hi
    simp only [skOf, connEncode_snd, hsnd_ne s_r i hne, hsnd_ne s0_r i hne]
  cases hres : res₀ with
  | inl cert =>
    have hzero : ∀ s_r : SeedR, ¬ RoundBad (k := k) G r (seedOf s_r) := by
      intro s_r
      unfold RoundBad
      dsimp only
      change ¬ (match queryLoop (skOf s_r) (agmQuery (seedOf s_r).1 (fun v ↦ (skOf s_r v).1))
          r.val r.isLt.le with | Sum.inl _ => False | Sum.inr _ => _)
      rw [hloop_const s_r, hres]
      exact id
    have hexp0 : (𝔼 s_r : SeedR,
        if RoundBad (k := k) G r (seedOf s_r) then (1 : ℝ) else 0) = 0 := by
      have : ∀ s_r : SeedR, (if RoundBad (k := k) G r (seedOf s_r) then (1 : ℝ) else 0) = 0 :=
        fun s_r ↦ ite_eq_right (hzero s_r)
      simp_rw [this]
      exact Fintype.expect_const (0 : ℝ)
    rw [hexp0]
    have hδ0 := roundDelta_pos hn k
    positivity
  | inr H =>
    by_cases hHconn : H.IsEdgeConnected (roundTarget n k r.val)
    · let Q : Finset (Finset (Fin n)) := smallCuts H t
      have hQ_card : Q.card ≤ 16 * n ^ 4 := by
        have hsub : Q ⊆ Finset.univ.filter fun S : Finset (Fin n) ↦
            S.Nonempty ∧ S ≠ Finset.univ ∧ (cutEdges H S).card < 2 * roundTarget n k r.val := by
          intro S hS
          rw [mem_smallCuts] at hS
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.1.1, hS.1.2, ?_⟩
          have h2 : t ≤ 2 * roundTarget n k r.val := roundTarget_succ_le_two_mul n k r.val
          exact lt_of_lt_of_le hS.2 h2
        have hpos : 0 < roundTarget n k r.val :=
          Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_roundTarget (by omega) hk r.val)
        exact (Finset.card_le_card hsub).trans
          (card_smallCuts_le_sixteen_mul_pow_four hpos H hHconn)
      have hM : ∀ S ∈ Q, ∀ e, |(∑ v ∈ S, vertexIncidenceFin G v) e| ≤ (1 : ℤ) := by
        intro S _ e
        rw [← cutIncidenceFin_eq_sum]
        exact cutIncidenceFin_abs_le_one G S e
      have hsf_union := dens_sfQuery_nonadaptive_union_le (k := t) (M := 1)
        (roundDelta_pos hn k) (roundDelta_lt_one hn k) (vertexIncidenceFin G) Q hM
      have hiff_bad : ∀ s_r : SeedR,
          RoundBad (k := k) G r (seedOf s_r) ↔
            ∃ S ∈ Q, ¬ IsSupportFindAnswer t (∑ v ∈ S, vertexIncidenceFin G v)
              (sfQuery (fun v ↦ sfEncode t (n.choose 2) 1 δ s_r (vertexIncidenceFin G v)) S) := by
        intro s_r
        unfold RoundBad
        dsimp only
        change (match queryLoop (skOf s_r) (agmQuery (seedOf s_r).1 (fun v ↦ (skOf s_r v).1))
            r.val r.isLt.le with | Sum.inl _ => False | Sum.inr H' => _) ↔ _
        rw [hloop_const s_r, hres]
        simp only [hHconn, true_and]
        refine exists_congr fun S ↦ and_congr_right fun _ ↦ not_congr ?_
        rw [cutIncidenceFin_eq_sum]
        have hfn : (fun v ↦ (skOf s_r v).2 r) =
            (fun v ↦ sfEncode t (n.choose 2) 1 δ s_r (vertexIncidenceFin G v)) := by
          funext v
          simp only [skOf, connEncode_snd, hsnd_r s_r]
          rfl
        rw [hfn]
      have hexp_eq : (𝔼 s_r : SeedR,
            if RoundBad (k := k) G r (seedOf s_r) then (1 : ℝ) else 0) =
          (Finset.dens {s_r : SeedR |
            ∃ S ∈ Q, ¬ IsSupportFindAnswer t (∑ v ∈ S, vertexIncidenceFin G v)
              (sfQuery (fun v ↦ sfEncode t (n.choose 2) 1 δ s_r (vertexIncidenceFin G v)) S)} :
            ℝ) := by
        rw [← Fintype.expect_boole (𝕜 := ℝ)]
        refine Finset.expect_congr rfl fun s_r _ ↦ ?_
        simp only [hiff_bad s_r]
      rw [hexp_eq]
      have hQ_r : (Q.card : ℝ) ≤ 16 * (n : ℝ) ^ 4 := by exact_mod_cast hQ_card
      have hδ0 := roundDelta_pos hn k
      exact hsf_union.trans (mul_le_mul_of_nonneg_right hQ_r hδ0.le)
    · have hzero : ∀ s_r : SeedR, ¬ RoundBad (k := k) G r (seedOf s_r) := by
        intro s_r
        unfold RoundBad
        dsimp only
        change ¬ (match queryLoop (skOf s_r) (agmQuery (seedOf s_r).1 (fun v ↦ (skOf s_r v).1))
            r.val r.isLt.le with | Sum.inl _ => False | Sum.inr _ => _)
        rw [hloop_const s_r, hres]
        rintro ⟨hc, _⟩
        exact hHconn hc
      have hexp0 : (𝔼 s_r : SeedR,
          if RoundBad (k := k) G r (seedOf s_r) then (1 : ℝ) else 0) = 0 := by
        have : ∀ s_r : SeedR, (if RoundBad (k := k) G r (seedOf s_r) then (1 : ℝ) else 0) = 0 :=
          fun s_r ↦ ite_eq_right (hzero s_r)
        simp_rw [this]
        exact Fintype.expect_const (0 : ℝ)
      rw [hexp0]
      have hδ0 := roundDelta_pos hn k
      positivity

/-- Combined bad-seed predicate: either the AGM sketch $\mathcal{M}_0$ fails to return a spanning
forest of `G`, or some `SupportFind` round `r` fails (`RoundBad G r`). -/
private def ConnBadSeed {n k : ℕ} (G : SimpleGraph (Fin n)) (seed : ConnSeed n k) : Prop :=
  ¬ IsSpanningForest G (agmQuery seed.1 (fun v ↦ agmEncode n seed.1 (vertexIncidenceFin G v))) ∨
    ∃ r : Fin (numRounds n k), RoundBad (k := k) G r seed

/-- Universal bad-seed density bound: `ConnBadSeed G` holds on at most an `n⁻¹ ^ 5` fraction of
`ConnSeed n k` for every `2 ≤ n`, `1 ≤ k`, and `G : SimpleGraph (Fin n)`. -/
private theorem dens_connBadSeed_le {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidablePred (ConnBadSeed (k := k) G)] :
    ((Finset.univ.filter (ConnBadSeed (k := k) G)).dens : ℝ) ≤ (n : ℝ)⁻¹ ^ 5 := by
  classical
  let evAgm : Finset (ConnSeed n k) :=
    Finset.univ.filter fun seed ↦
      ¬ IsSpanningForest G (agmQuery seed.1 (fun v ↦ agmEncode n seed.1 (vertexIncidenceFin G v)))
  let evRound (r : Fin (numRounds n k)) : Finset (ConnSeed n k) :=
    Finset.univ.filter (RoundBad (k := k) G r)
  have hsub : Finset.univ.filter (ConnBadSeed (k := k) G) ⊆
      evAgm ∪ Finset.univ.biUnion evRound := by
    intro seed hseed
    rw [Finset.mem_filter] at hseed
    rw [Finset.mem_union, Finset.mem_biUnion]
    rcases hseed.2 with hagm | ⟨r, hr⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hagm⟩)
    · exact Or.inr ⟨r, Finset.mem_univ r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card (ConnSeed n k) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hunion : ((Finset.univ.filter (ConnBadSeed (k := k) G)).dens : ℝ) ≤
      (evAgm.dens : ℝ) + ∑ r : Fin (numRounds n k), ((evRound r).dens : ℝ) := by
    have hc : ((Finset.univ.filter (ConnBadSeed (k := k) G)).card : ℝ) ≤
        (evAgm.card : ℝ) + ∑ r : Fin (numRounds n k), ((evRound r).card : ℝ) := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le evAgm (Finset.univ.biUnion evRound)
      have h3 : (Finset.univ.biUnion evRound).card ≤
          ∑ r : Fin (numRounds n k), (evRound r).card := Finset.card_biUnion_le
      exact_mod_cast h1.trans (h2.trans (Nat.add_le_add_left h3 _))
    simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast]
    rw [← Finset.sum_div, ← add_div]
    exact div_le_div_of_nonneg_right hc hcard_pos.le
  have hagm_dens : (evAgm.dens : ℝ) ≤ 1 / (2 * (n : ℝ) ^ 6) := by
    rw [← Fintype.expect_boole (𝕜 := ℝ)]
    have hcomp := Fintype.expect_comp_fst
      (β := (r : Fin (numRounds n k)) →
        SupportFindSeed (roundTarget n k (r.val + 1)) (n.choose 2) (roundDelta n k))
      (fun s0 : AgmSeed n ↦
        if ¬ IsSpanningForest G (agmQuery s0 (fun v ↦ agmEncode n s0 (vertexIncidenceFin G v)))
        then (1 : ℝ) else 0)
    change (𝔼 seed : ConnSeed n k,
      if ¬ IsSpanningForest G
          (agmQuery seed.1 (fun v ↦ agmEncode n seed.1 (vertexIncidenceFin G v)))
      then (1 : ℝ) else 0) ≤ _
    rw [hcomp, Fintype.expect_boole]
    exact dens_agmQuery_err_le hn G
  have hagm_le5 : 1 / (2 * (n : ℝ) ^ 6) ≤ 1 / (2 * (n : ℝ) ^ 5) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hpow : (n : ℝ) ^ 6 = (n : ℝ) ^ 5 * (n : ℝ) := by ring
    rw [hpow]
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)) 5]
  have hsum_rounds : ∑ r : Fin (numRounds n k), ((evRound r).dens : ℝ) ≤
      1 / (2 * (n : ℝ) ^ 5) := by
    calc ∑ r : Fin (numRounds n k), ((evRound r).dens : ℝ)
        ≤ ∑ _r : Fin (numRounds n k), (16 * (n : ℝ) ^ 4 * roundDelta n k) :=
          Finset.sum_le_sum fun r _ ↦ dens_roundBad_le hn hk G r
      _ = (numRounds n k : ℝ) * (16 * (n : ℝ) ^ 4 * roundDelta n k) := by simp
      _ ≤ 1 / (2 * (n : ℝ) ^ 5) := round_union_error_le hn k
  calc ((Finset.univ.filter (ConnBadSeed (k := k) G)).dens : ℝ)
      ≤ (evAgm.dens : ℝ) + ∑ r : Fin (numRounds n k), ((evRound r).dens : ℝ) := hunion
    _ ≤ 1 / (2 * (n : ℝ) ^ 5) + 1 / (2 * (n : ℝ) ^ 5) :=
        add_le_add (hagm_dens.trans hagm_le5) hsum_rounds
    _ = (n : ℝ)⁻¹ ^ 5 := by rw [inv_pow, one_div]; ring

/-- Deterministic loop invariant on any good seed (`¬ ConnBadSeed G seed`) for a connected graph
`G`: after every stage `r ≤ numRounds n k`, `queryLoop` has either terminated early with a valid
negative certificate `(S, E_S)` of size `< k` (`Sum.inl`), or maintains a subgraph `H ≤ G` that is
`roundTarget n k r`-edge-connected (`Sum.inr`). -/
private theorem queryLoop_invariant_of_good {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) (hGconn : G.Connected) {seed : ConnSeed n k}
    (hgood : ¬ ConnBadSeed (k := k) G seed) :
    ∀ (r : ℕ) (hr : r ≤ numRounds n k),
      let skG := fun v ↦ connEncode n k seed (vertexIncidenceFin G v)
      let G0 := agmQuery seed.1 (fun v ↦ (skG v).1)
      match queryLoop skG G0 r hr with
      | Sum.inl cert =>
        ∃ S E, cert = .neg S E ∧ IsNonTrivialCut S ∧ (cutEdges G S).card < k ∧ E = cutEdges G S
      | Sum.inr H => H ≤ G ∧ H.IsEdgeConnected (roundTarget n k r) := by
  have hagm : IsSpanningForest G
      (agmQuery seed.1 (fun v ↦ agmEncode n seed.1 (vertexIncidenceFin G v))) := by
    by_contra h
    exact hgood (Or.inl h)
  rw [isSpanningForest_iff] at hagm
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hno_round : ∀ r : Fin (numRounds n k), ¬ RoundBad (k := k) G r seed :=
    fun r hr ↦ hgood (Or.inr ⟨r, hr⟩)
  intro r
  induction r with
  | zero =>
    intro _
    dsimp only [queryLoop]
    have hG0_le : agmQuery seed.1 (fun v ↦ agmEncode n seed.1 (vertexIncidenceFin G v)) ≤ G :=
      hagm.1
    have hG0_conn :
        (agmQuery seed.1 (fun v ↦ agmEncode n seed.1 (vertexIncidenceFin G v))).Connected := by
      refine ⟨fun u v ↦ ?_⟩
      have hreach := congrFun (congrFun hagm.2.2 u) v
      exact hreach.mpr (hGconn.preconnected u v)
    have hG0_ec1 :
        (agmQuery seed.1 (fun v ↦ agmEncode n seed.1 (vertexIncidenceFin G v))).IsEdgeConnected 1 :=
      (isEdgeConnected_iff_forall_cutEdges _).mpr fun S hS ↦ by
        obtain ⟨u, hu⟩ := hS.1
        obtain ⟨v, hv⟩ : ∃ v : Fin n, v ∉ S := by
          by_contra hall
          push Not at hall
          exact hS.2 (Finset.eq_univ_iff_forall.mpr hall)
        obtain ⟨w⟩ := hG0_conn.preconnected u v
        have hcross : ∀ {a b : Fin n} (p :
            (agmQuery seed.1 (fun v ↦ agmEncode n seed.1 (vertexIncidenceFin G v))).Walk a b),
            a ∈ S → b ∉ S →
            (cutEdges
              (agmQuery seed.1
                (fun v ↦ agmEncode n seed.1 (vertexIncidenceFin G v))) S).Nonempty := by
          intro a b p ha hb
          induction p with
          | nil => exact False.elim (hb ha)
          | @cons x y z hxy tail ih =>
            by_cases hy : y ∈ S
            · exact ih hy hb
            · rcases lt_or_gt_of_ne hxy.ne with hlt | hgt
              · refine ⟨⟨x, y, hlt⟩, ?_⟩
                rw [mem_cutEdges]
                exact ⟨hxy, ⟨fun _ ↦ hy, fun _ ↦ ha⟩⟩
              · refine ⟨⟨y, x, hgt⟩, ?_⟩
                rw [mem_cutEdges]
                exact ⟨hxy.symm, ⟨fun h ↦ False.elim (hy h), fun h ↦ False.elim (h ha)⟩⟩
        exact Finset.one_le_card.mpr (hcross w hu hv)
    rw [roundTarget_zero (by omega) hk]
    exact ⟨hG0_le, hG0_ec1⟩
  | succ r ih =>
    intro hr
    set skG := fun v ↦ connEncode n k seed (vertexIncidenceFin G v)
    set G0 := agmQuery seed.1 (fun v ↦ (skG v).1)
    have hprev := ih (Nat.le_of_succ_le hr)
    dsimp only at hprev
    change match (match queryLoop skG G0 r (Nat.le_of_succ_le hr) with
        | Sum.inl cert => Sum.inl cert
        | Sum.inr H => queryRound ⟨r, hr⟩ skG H) with
      | Sum.inl cert => _
      | Sum.inr H => _
    cases hloop : queryLoop skG G0 r (Nat.le_of_succ_le hr) with
    | inl cert =>
      rw [hloop] at hprev
      exact hprev
    | inr H =>
      rw [hloop] at hprev
      obtain ⟨hHG, hHconn⟩ := hprev
      have hsf_all : ∀ S ∈ smallCuts H (roundTarget n k (r + 1)),
          IsSupportFindAnswer (roundTarget n k (r + 1)) (cutIncidenceFin G S)
            (sfQuery (fun v ↦ (skG v).2 ⟨r, hr⟩) S) := by
        intro S hS
        by_contra hfail
        refine hno_round ⟨r, hr⟩ ?_
        unfold RoundBad
        dsimp only
        change match queryLoop skG G0 r (Nat.le_of_succ_le hr) with
            | Sum.inl _ => False | Sum.inr H' => _
        rw [hloop]
        exact ⟨hHconn, S, hS, hfail⟩
      unfold queryRound
      dsimp only
      by_cases hsmall :
          ∃ S ∈ smallCuts H (roundTarget n k (r + 1)),
            (queryCutEdges ⟨r, hr⟩ skG S).card < roundTarget n k (r + 1)
      · rw [dite_eq_left hsmall]
        dsimp only
        let S := Classical.choose hsmall
        have hS_spec := Classical.choose_spec hsmall
        obtain ⟨hS_mem, hS_lt⟩ := hS_spec
        change (queryCutEdges ⟨r, hr⟩ skG S).card < roundTarget n k (r + 1) at hS_lt
        obtain ⟨hS_sub, hS_card⟩ := queryCutEdges_spec G seed ⟨r, hr⟩ S (hsf_all S hS_mem)
        change (queryCutEdges ⟨r, hr⟩ skG S).card =
          min (roundTarget n k (r + 1)) (cutEdges G S).card at hS_card
        have hcut_lt : (cutEdges G S).card < roundTarget n k (r + 1) := by omega
        have hcut_eq : queryCutEdges ⟨r, hr⟩ skG S = cutEdges G S :=
          Finset.eq_of_subset_of_card_le hS_sub (by omega)
        exact ⟨S, queryCutEdges ⟨r, hr⟩ skG S, rfl, (mem_smallCuts H _ S).mp hS_mem |>.1,
          lt_of_lt_of_le hcut_lt (roundTarget_le_k n k (r + 1)), hcut_eq⟩
      · rw [dite_eq_right hsmall]
        dsimp only
        set H' := H ⊔ graphOfPairs
          ((smallCuts H (roundTarget n k (r + 1))).biUnion fun S ↦ queryCutEdges ⟨r, hr⟩ skG S)
        have hH'_le : H' ≤ G := by
          refine sup_le hHG ?_
          rw [graphOfPairs_le_iff]
          intro e he
          obtain ⟨S, hS, heS⟩ := Finset.mem_biUnion.mp he
          obtain ⟨hS_sub, _⟩ := queryCutEdges_spec G seed ⟨r, hr⟩ S (hsf_all S hS)
          exact ((mem_cutEdges G S e).mp (hS_sub heS)).1
        have hH'_conn : H'.IsEdgeConnected (roundTarget n k (r + 1)) := by
          rw [isEdgeConnected_iff_forall_cutEdges]
          intro S hS
          by_cases hge : roundTarget n k (r + 1) ≤ (cutEdges H S).card
          · exact hge.trans (Finset.card_le_card (cutEdges_mono le_sup_left S))
          · have hS_mem : S ∈ smallCuts H (roundTarget n k (r + 1)) :=
              (mem_smallCuts H _ S).mpr ⟨hS, by omega⟩
            obtain ⟨hS_sub, hS_card⟩ := queryCutEdges_spec G seed ⟨r, hr⟩ S (hsf_all S hS_mem)
            have hnot_lt : ¬ (queryCutEdges ⟨r, hr⟩ skG S).card < roundTarget n k (r + 1) :=
              fun hlt ↦ hsmall ⟨S, hS_mem, hlt⟩
            have hsub_H' : queryCutEdges ⟨r, hr⟩ skG S ⊆ cutEdges H' S := by
              intro e he
              have heG := (mem_cutEdges G S e).mp (hS_sub he)
              rw [mem_cutEdges]
              refine ⟨Or.inr ?_, heG.2⟩
              rw [graphOfPairs_adj_iff]
              exact Finset.mem_biUnion.mpr ⟨S, hS_mem, he⟩
            have hcard_ge : roundTarget n k (r + 1) ≤ (queryCutEdges ⟨r, hr⟩ skG S).card := by
              omega
            exact hcard_ge.trans (Finset.card_le_card hsub_H')
        exact ⟨hH'_le, hH'_conn⟩

/-! ### Claim 3.2 and Claim 3.3 (`main.tex:411-457`) -/

/-- **Claim 3.2** (`clm:correctness_positive`, `main.tex:411-430`): if `G` is `k`-edge-connected
(`2 ≤ n`, `1 ≤ k`), then with failure probability at most `n⁻¹ ^ 5`, Algorithm 1 outputs a
positive certificate `.pos H` via Line 12 such that `H ≤ G` and `H.IsEdgeConnected k`. -/
theorem claim_correctness_positive {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) (hconn : G.IsEdgeConnected k)
    [DecidablePred fun seed : ConnSeed n k ↦
      ¬ ∃ H : SimpleGraph (Fin n),
        queryCertificate seed (fun v ↦ connEncode n k seed (vertexIncidenceFin G v)) = .pos H ∧
          H ≤ G ∧ H.IsEdgeConnected k] :
    ((Finset.univ.filter fun seed : ConnSeed n k ↦
      ¬ ∃ H : SimpleGraph (Fin n),
        queryCertificate seed (fun v ↦ connEncode n k seed (vertexIncidenceFin G v)) = .pos H ∧
          H ≤ G ∧ H.IsEdgeConnected k).dens : ℝ) ≤ (n : ℝ)⁻¹ ^ 5 := by
  classical
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hGconn : G.Connected := by
    by_contra hnc
    obtain ⟨u, v, huv⟩ : ∃ u v : Fin n, ¬ G.Reachable u v := by
      by_contra hall
      push Not at hall
      exact hnc ⟨hall⟩
    let S := compVertices G (G.connectedComponentMk u)
    have hSnontriv : IsNonTrivialCut S := by
      refine ⟨⟨u, (mem_compVertices G _ u).mpr rfl⟩, fun huniv ↦ ?_⟩
      have hv : v ∈ S := huniv ▸ Finset.mem_univ v
      exact huv (SimpleGraph.ConnectedComponent.eq.mp ((mem_compVertices G _ v).mp hv).symm)
    have hempty : cutEdges G S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [mem_cutEdges] at he
      have hreach : G.Reachable e.fst e.snd := he.1.reachable
      have hiff : e.fst ∈ S ↔ e.snd ∈ S := by
        simp only [S, mem_compVertices]
        constructor <;> intro h
        · exact (SimpleGraph.ConnectedComponent.eq.mpr hreach.symm).trans h
        · exact (SimpleGraph.ConnectedComponent.eq.mpr hreach).trans h
      tauto
    have h0 : (cutEdges G S).card = 0 := by rw [hempty, Finset.card_empty]
    have hgek : k ≤ (cutEdges G S).card :=
      (isEdgeConnected_iff_forall_cutEdges G).mp hconn S hSnontriv
    omega
  have hk_lt_n : k < n := lt_of_isEdgeConnected hn G hconn
  have hkEff_eq : kEff n k = k := min_eq_left hk_lt_n.le
  have hsub : (Finset.univ.filter fun seed : ConnSeed n k ↦
      ¬ ∃ H : SimpleGraph (Fin n),
        queryCertificate seed (fun v ↦ connEncode n k seed (vertexIncidenceFin G v)) = .pos H ∧
          H ≤ G ∧ H.IsEdgeConnected k) ⊆
      Finset.univ.filter (ConnBadSeed (k := k) G) := by
    intro seed hseed
    rw [Finset.mem_filter] at hseed ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hgood
    apply hseed.2
    have hinv := queryLoop_invariant_of_good hn hk G hGconn hgood (numRounds n k) le_rfl
    dsimp only at hinv
    have hagm : IsSpanningForest G
        (agmQuery seed.1 (fun v ↦ agmEncode n seed.1 (vertexIncidenceFin G v))) := by
      by_contra h; exact hgood (Or.inl h)
    rw [isSpanningForest_iff] at hagm
    set skG := fun v ↦ connEncode n k seed (vertexIncidenceFin G v)
    set G0 := agmQuery seed.1 (fun v ↦ (skG v).1)
    have hG0_conn : G0.Connected := by
      refine ⟨fun u v ↦ ?_⟩
      have hreach := congrFun (congrFun hagm.2.2 u) v
      exact hreach.mpr (hGconn.preconnected u v)
    have hqc : queryCertificate seed skG =
        match queryLoop skG G0 (numRounds n k) le_rfl with
        | Sum.inl cert => cert
        | Sum.inr GR => .pos GR := by
      unfold queryCertificate
      rw [dite_eq_left (by omega : 0 < n)]
      dsimp only
      exact ite_eq_left hG0_conn
    rw [hqc]
    cases hloop : queryLoop skG G0 (numRounds n k) le_rfl with
    | inl cert =>
      rw [hloop] at hinv
      obtain ⟨S, _, _, hSnontriv, hSlt, _⟩ := hinv
      have hge := (isEdgeConnected_iff_forall_cutEdges G).mp hconn S hSnontriv
      omega
    | inr GR =>
      rw [hloop] at hinv
      rw [roundTarget_numRounds, hkEff_eq] at hinv
      exact ⟨GR, rfl, hinv.1, hinv.2⟩
  have hle : ((Finset.univ.filter fun seed : ConnSeed n k ↦
        ¬ ∃ H : SimpleGraph (Fin n),
          queryCertificate seed (fun v ↦ connEncode n k seed (vertexIncidenceFin G v)) = .pos H ∧
            H ≤ G ∧ H.IsEdgeConnected k).dens : ℝ) ≤
      ((Finset.univ.filter (ConnBadSeed (k := k) G)).dens : ℝ) := by
    exact_mod_cast Finset.dens_le_dens hsub
  exact hle.trans (dens_connBadSeed_le hn hk G)

/-- **Claim 3.3** (`clm:correctness_negative`, `main.tex:434-457`): if `G` is not
`k`-edge-connected (`2 ≤ n`, `1 ≤ k`), then with failure probability at most `n⁻¹ ^ 5`:
1. if `¬ G.Connected`, Algorithm 1 outputs via Line 4 a non-trivial cut `(C, Cᶜ)` with
   `cutEdges G C = ∅`;
2. if `G.Connected`, Algorithm 1 outputs via Line 10 a non-trivial cut `(S, Sᶜ)` with
   `(cutEdges G S).card < k` together with the exact set of crossing edges `E = cutEdges G S`. -/
theorem claim_correctness_negative {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) (hnot : ¬ G.IsEdgeConnected k)
    [DecidablePred fun seed : ConnSeed n k ↦
      ¬ ((G.Connected →
            ∃ S E,
              queryCertificate seed (fun v ↦ connEncode n k seed (vertexIncidenceFin G v)) =
                .neg S E ∧ IsNonTrivialCut S ∧ (cutEdges G S).card < k ∧ E = cutEdges G S) ∧
          (¬ G.Connected →
            ∃ C,
              queryCertificate seed (fun v ↦ connEncode n k seed (vertexIncidenceFin G v)) =
                .neg C ∅ ∧ IsNonTrivialCut C ∧ cutEdges G C = ∅))] :
    ((Finset.univ.filter fun seed : ConnSeed n k ↦
      ¬ ((G.Connected →
            ∃ S E,
              queryCertificate seed (fun v ↦ connEncode n k seed (vertexIncidenceFin G v)) =
                .neg S E ∧ IsNonTrivialCut S ∧ (cutEdges G S).card < k ∧ E = cutEdges G S) ∧
          (¬ G.Connected →
            ∃ C,
              queryCertificate seed (fun v ↦ connEncode n k seed (vertexIncidenceFin G v)) =
                .neg C ∅ ∧ IsNonTrivialCut C ∧ cutEdges G C = ∅))).dens : ℝ) ≤ (n : ℝ)⁻¹ ^ 5 := by
  classical
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hsub : (Finset.univ.filter fun seed : ConnSeed n k ↦
      ¬ ((G.Connected →
            ∃ S E,
              queryCertificate seed (fun v ↦ connEncode n k seed (vertexIncidenceFin G v)) =
                .neg S E ∧ IsNonTrivialCut S ∧ (cutEdges G S).card < k ∧ E = cutEdges G S) ∧
          (¬ G.Connected →
            ∃ C,
              queryCertificate seed (fun v ↦ connEncode n k seed (vertexIncidenceFin G v)) =
                .neg C ∅ ∧ IsNonTrivialCut C ∧ cutEdges G C = ∅))) ⊆
      Finset.univ.filter (ConnBadSeed (k := k) G) := by
    intro seed hseed
    rw [Finset.mem_filter] at hseed ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hgood
    apply hseed.2
    have hagm : IsSpanningForest G
        (agmQuery seed.1 (fun v ↦ agmEncode n seed.1 (vertexIncidenceFin G v))) := by
      by_contra h; exact hgood (Or.inl h)
    rw [isSpanningForest_iff] at hagm
    set skG := fun v ↦ connEncode n k seed (vertexIncidenceFin G v)
    set G0 := agmQuery seed.1 (fun v ↦ (skG v).1)
    refine ⟨fun hGconn ↦ ?_, fun hGnc ↦ ?_⟩
    · have hG0_conn : G0.Connected := by
        refine ⟨fun u v ↦ ?_⟩
        have hreach := congrFun (congrFun hagm.2.2 u) v
        exact hreach.mpr (hGconn.preconnected u v)
      have hinv := queryLoop_invariant_of_good hn hk G hGconn hgood (numRounds n k) le_rfl
      dsimp only at hinv
      have hqc : queryCertificate seed skG =
          match queryLoop skG G0 (numRounds n k) le_rfl with
          | Sum.inl cert => cert
          | Sum.inr GR => .pos GR := by
        unfold queryCertificate
        rw [dite_eq_left (by omega : 0 < n), ite_eq_left hG0_conn]
      rw [hqc]
      cases hloop : queryLoop skG G0 (numRounds n k) le_rfl with
      | inl cert =>
        rw [hloop] at hinv
        exact hinv
      | inr GR =>
        rw [hloop] at hinv
        rw [roundTarget_numRounds] at hinv
        have hG_kEff : G.IsEdgeConnected (kEff n k) := by
          rw [isEdgeConnected_iff_forall_cutEdges]
          intro S hS
          have h1 := (isEdgeConnected_iff_forall_cutEdges GR).mp hinv.2 S hS
          exact h1.trans (Finset.card_le_card (cutEdges_mono hinv.1 S))
        by_cases hkn : k ≤ n
        · rw [show kEff n k = k from min_eq_left hkn] at hG_kEff
          exact False.elim (hnot hG_kEff)
        · rw [show kEff n k = n from min_eq_right (by omega)] at hG_kEff
          have hlt := lt_of_isEdgeConnected hn G hG_kEff
          omega
    · have hG0_nconn : ¬ G0.Connected := fun hc ↦ by
        apply hGnc
        refine ⟨fun u v ↦ ?_⟩
        have hreach := congrFun (congrFun hagm.2.2 u) v
        exact hreach.mp (hc.preconnected u v)
      have hqc : queryCertificate seed skG =
          .neg (compVertices G0 (G0.connectedComponentMk ⟨0, by omega⟩)) ∅ := by
        unfold queryCertificate
        rw [dite_eq_left (by omega : 0 < n), ite_eq_right hG0_nconn]
      rw [hqc]
      let C := compVertices G0 (G0.connectedComponentMk ⟨0, by omega⟩)
      refine ⟨C, rfl, ?_, ?_⟩
      · refine ⟨⟨⟨0, by omega⟩, (mem_compVertices G0 _ _).mpr rfl⟩, fun huniv ↦ ?_⟩
        apply hG0_nconn
        refine ⟨fun u v ↦ ?_⟩
        have huC : u ∈ C := huniv ▸ Finset.mem_univ u
        have hvC : v ∈ C := huniv ▸ Finset.mem_univ v
        have hu : G0.connectedComponentMk u = G0.connectedComponentMk ⟨0, by omega⟩ :=
          (mem_compVertices G0 _ u).mp huC
        have hv : G0.connectedComponentMk v = G0.connectedComponentMk ⟨0, by omega⟩ :=
          (mem_compVertices G0 _ v).mp hvC
        exact SimpleGraph.ConnectedComponent.eq.mp (hu.trans hv.symm)
      · rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        rw [mem_cutEdges] at he
        have hreach : G0.Reachable e.fst e.snd :=
          (congrFun (congrFun hagm.2.2 e.fst) e.snd).mpr he.1.reachable
        have hiff : e.fst ∈ C ↔ e.snd ∈ C := by
          simp only [C, mem_compVertices]
          constructor <;> intro h
          · exact (SimpleGraph.ConnectedComponent.eq.mpr hreach.symm).trans h
          · exact (SimpleGraph.ConnectedComponent.eq.mpr hreach).trans h
        tauto
  have hle : ((Finset.univ.filter fun seed : ConnSeed n k ↦
        ¬ ((G.Connected →
              ∃ S E,
                queryCertificate seed (fun v ↦ connEncode n k seed (vertexIncidenceFin G v)) =
                  .neg S E ∧ IsNonTrivialCut S ∧ (cutEdges G S).card < k ∧ E = cutEdges G S) ∧
            (¬ G.Connected →
              ∃ C,
                queryCertificate seed (fun v ↦ connEncode n k seed (vertexIncidenceFin G v)) =
                  .neg C ∅ ∧ IsNonTrivialCut C ∧ cutEdges G C = ∅))).dens : ℝ) ≤
      ((Finset.univ.filter (ConnBadSeed (k := k) G)).dens : ℝ) := by
    exact_mod_cast Finset.dens_le_dens hsub
  exact hle.trans (dens_connBadSeed_le hn hk G)

/-- Unified certificate correctness (`main.tex:407`): for every `2 ≤ n`, `1 ≤ k`, and
`G : SimpleGraph (Fin n)`, Algorithm 1 outputs a valid `k`-connectivity certificate of `G` with
error probability at most `n⁻¹ ^ 5`. -/
theorem dens_queryCertificate_err_le {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n))
    [DecidablePred fun seed : ConnSeed n k ↦
      ¬ IsConnectivityCertificate G k
        (queryCertificate seed (fun v ↦ connEncode n k seed (vertexIncidenceFin G v)))] :
    ((Finset.univ.filter fun seed : ConnSeed n k ↦
      ¬ IsConnectivityCertificate G k
        (queryCertificate seed (fun v ↦ connEncode n k seed (vertexIncidenceFin G v)))).dens :
      ℝ) ≤ (n : ℝ)⁻¹ ^ 5 := by
  classical
  by_cases hconn : G.IsEdgeConnected k
  · have hsub : (Finset.univ.filter fun seed : ConnSeed n k ↦
        ¬ IsConnectivityCertificate G k
          (queryCertificate seed (fun v ↦ connEncode n k seed (vertexIncidenceFin G v)))) ⊆
        (Finset.univ.filter fun seed : ConnSeed n k ↦
          ¬ ∃ H : SimpleGraph (Fin n),
            queryCertificate seed (fun v ↦ connEncode n k seed (vertexIncidenceFin G v)) =
              .pos H ∧ H ≤ G ∧ H.IsEdgeConnected k) := by
      intro seed hseed
      rw [Finset.mem_filter] at hseed ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨H, hq, hHG, hHconn⟩
      exact hseed.2 (by rw [hq, isConnectivityCertificate_pos_iff]; exact ⟨hconn, hHG, hHconn⟩)
    have hle : ((Finset.univ.filter fun seed : ConnSeed n k ↦
          ¬ IsConnectivityCertificate G k
            (queryCertificate seed (fun v ↦ connEncode n k seed (vertexIncidenceFin G v)))).dens :
          ℝ) ≤
        ((Finset.univ.filter fun seed : ConnSeed n k ↦
          ¬ ∃ H : SimpleGraph (Fin n),
            queryCertificate seed (fun v ↦ connEncode n k seed (vertexIncidenceFin G v)) =
              .pos H ∧ H ≤ G ∧ H.IsEdgeConnected k).dens : ℝ) := by
      exact_mod_cast Finset.dens_le_dens hsub
    exact hle.trans (claim_correctness_positive hn hk G hconn)
  · have hsub : (Finset.univ.filter fun seed : ConnSeed n k ↦
        ¬ IsConnectivityCertificate G k
          (queryCertificate seed (fun v ↦ connEncode n k seed (vertexIncidenceFin G v)))) ⊆
        (Finset.univ.filter fun seed : ConnSeed n k ↦
          ¬ ((G.Connected →
                ∃ S E,
                  queryCertificate seed (fun v ↦ connEncode n k seed (vertexIncidenceFin G v)) =
                    .neg S E ∧ IsNonTrivialCut S ∧ (cutEdges G S).card < k ∧ E = cutEdges G S) ∧
              (¬ G.Connected →
                ∃ C,
                  queryCertificate seed (fun v ↦ connEncode n k seed (vertexIncidenceFin G v)) =
                    .neg C ∅ ∧ IsNonTrivialCut C ∧ cutEdges G C = ∅))) := by
      intro seed hseed
      rw [Finset.mem_filter] at hseed ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨hpos, hneg⟩
      apply hseed.2
      by_cases hGc : G.Connected
      · obtain ⟨S, E, hq, hSn, hSlt, hEq⟩ := hpos hGc
        rw [hq, isConnectivityCertificate_neg_iff]
        exact ⟨hconn, hSn, hSlt, hEq⟩
      · obtain ⟨C, hq, hCn, hCemp⟩ := hneg hGc
        rw [hq, isConnectivityCertificate_neg_iff]
        refine ⟨hconn, hCn, ?_, hCemp.symm⟩
        rw [hCemp, Finset.card_empty]
        omega
    have hle : ((Finset.univ.filter fun seed : ConnSeed n k ↦
          ¬ IsConnectivityCertificate G k
            (queryCertificate seed (fun v ↦ connEncode n k seed (vertexIncidenceFin G v)))).dens :
          ℝ) ≤
        ((Finset.univ.filter fun seed : ConnSeed n k ↦
          ¬ ((G.Connected →
                ∃ S E,
                  queryCertificate seed (fun v ↦ connEncode n k seed (vertexIncidenceFin G v)) =
                    .neg S E ∧ IsNonTrivialCut S ∧ (cutEdges G S).card < k ∧ E = cutEdges G S) ∧
              (¬ G.Connected →
                ∃ C,
                  queryCertificate seed (fun v ↦ connEncode n k seed (vertexIncidenceFin G v)) =
                    .neg C ∅ ∧ IsNonTrivialCut C ∧ cutEdges G C = ∅))).dens : ℝ) := by
      exact_mod_cast Finset.dens_le_dens hsub
    exact hle.trans (claim_correctness_negative hn hk G hconn)

end Papers.arxiv_2510_16336
