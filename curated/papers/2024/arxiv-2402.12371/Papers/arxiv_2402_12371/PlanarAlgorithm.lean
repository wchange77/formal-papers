module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Gärtner, Fatime Rasiti, Patrick
   Schnider, "Computing Enclosing Depth", arXiv:2402.12371, https://arxiv.org/abs/2402.12371.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2402_12371.PlanarIntervals

import Cslib.Algorithms.Lean.Query.FreeM
import Cslib.Algorithms.Lean.Query.Sort.Merge.Defs
import Cslib.Algorithms.Lean.Query.Sort.Merge.Lemmas
import CslibFrontier.Algorithms.Lean.Query.BinarySearch
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort

/-!
# Planar $O(n \log n)$ Enclosing Depth Algorithm (`arXiv:2402.12371`, Theorem 1)

Implementation of the planar enclosing-depth algorithm (`main.tex:179-191`) in
`Cslib.Algorithms.Lean.TimeM ℕ ℕ` using `Cslib.Query.mergeSort` and `Cslib.Query.lowerBoundQ`,
with proofs of exactness (`planarEnclosingDepthAlg_correct`) and $O(n \log n)$ runtime
(`planarEnclosingDepthAlg_time`, `planarEnclosingDepthAlg_time_le_mul_log`).
-/

public section

namespace Papers.arxiv_2402_12371

open scoped BigOperators
open Cslib.Algorithms.Lean (TimeM)

section PlanarAlgorithm

/-- Helper bridging `Cslib.FreeM` query algorithms to `Cslib.Algorithms.Lean.TimeM ℕ`. -/
private def runQueryTimeM {Q : Type → Type} {α : Type}
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℕ)
    (p : Cslib.FreeM Q α) : TimeM ℕ α :=
  ⟨p.eval oracle, p.cost oracle weight⟩

/-- `O(1)` decision procedure checking whether two cyclic intervals `[a, b]` and `[c, d]` on
`Fin n` are disjoint. -/
def cyclicIntervalsDisjointBool {n : ℕ} (a b c d : Fin n) : Bool :=
  !(decide (c ∈ cyclicIdxSet a b) || decide (d ∈ cyclicIdxSet a b) ||
    decide (a ∈ cyclicIdxSet c d))

theorem cyclicIntervalsDisjointBool_eq_true_iff {n : ℕ} (a b c d : Fin n) :
    cyclicIntervalsDisjointBool a b c d = true ↔
      Disjoint (cyclicIdxSet a b) (cyclicIdxSet c d) := by
  rw [disjoint_cyclicIdxSet_iff]
  simp only [cyclicIntervalsDisjointBool, Bool.not_eq_true', Bool.or_eq_false_iff,
    decide_eq_false_iff_not, and_assoc]

/-- `O(1)` orientation check testing whether `0 ∈ convexHull ℝ {a, b, c}` for three planar vectors
in general position with the origin. -/
noncomputable def originInTriangleBool (a b c : EuclideanSpace ℝ (Fin 2)) : Bool := by
  classical
  exact decide ((0 < cross2D a b ∧ 0 < cross2D b c ∧ 0 < cross2D c a) ∨
    (cross2D a b < 0 ∧ cross2D b c < 0 ∧ cross2D c a < 0))

/-- `O(1)` check of a candidate starting index `i` for `(k + 1)`-enclosing intervals
(`main.tex:181`): tests pairwise disjointness of `[i, i+k]`, `[j-k, j]`, `[m, m+k]` and all 8
endpoint triangles in `TimeM ℕ Bool` (cost `11` ticks). -/
noncomputable def planarCheckAtM {n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin 2))
    (oppR oppL : Fin n → Fin n) (k : ℕ) (i : Fin n) : TimeM ℕ Bool := do
  TimeM.tick 11
  let ik := modShift i k
  let j := oppR i
  let jk := modSub j k
  let m := oppL ik
  let mk := modShift m k
  let disj :=
    cyclicIntervalsDisjointBool i ik jk j &&
    cyclicIntervalsDisjointBool jk j m mk &&
    cyclicIntervalsDisjointBool m mk i ik
  let tri :=
    originInTriangleBool (s i) (s jk) (s m) &&
    originInTriangleBool (s i) (s jk) (s mk) &&
    originInTriangleBool (s i) (s j) (s m) &&
    originInTriangleBool (s i) (s j) (s mk) &&
    originInTriangleBool (s ik) (s jk) (s m) &&
    originInTriangleBool (s ik) (s jk) (s mk) &&
    originInTriangleBool (s ik) (s j) (s m) &&
    originInTriangleBool (s ik) (s j) (s mk)
  pure (decide (3 * (k + 1) ≤ n) && disj && tri)

/-- `O(n)` subroutine testing whether there exist three `(k + 1)`-enclosing subsets of `S`
(`main.tex:181`), iterating over all `i ∈ Fin n`. -/
noncomputable def planarSubroutineAuxM {n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin 2))
    (oppR oppL : Fin n → Fin n) (k : ℕ) : (idx : ℕ) → idx ≤ n → TimeM ℕ Bool
  | 0, _ => pure false
  | idx + 1, h => do
    let prev ← planarSubroutineAuxM s oppR oppL k idx (Nat.le_of_succ_le h)
    let cur ← planarCheckAtM s oppR oppL k ⟨idx, h⟩
    pure (prev || cur)

/-- `O(n)` subroutine for a given `k : ℕ` (`main.tex:181`). -/
noncomputable def planarSubroutineM {n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin 2))
    (oppR oppL : Fin n → Fin n) (k : ℕ) : TimeM ℕ Bool :=
  planarSubroutineAuxM s oppR oppL k n le_rfl

private theorem planarSubroutineAuxM_time {n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin 2))
    (oppR oppL : Fin n → Fin n) (k : ℕ) :
    ∀ (idx : ℕ) (h : idx ≤ n), (planarSubroutineAuxM s oppR oppL k idx h).time = 11 * idx
  | 0, _ => rfl
  | idx + 1, h => by
    simp [planarSubroutineAuxM, planarCheckAtM, planarSubroutineAuxM_time s oppR oppL k idx
      (Nat.le_of_succ_le h)]
    ring

private theorem planarSubroutineAuxM_ret {n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin 2))
    (oppR oppL : Fin n → Fin n) (k : ℕ) :
    ∀ (idx : ℕ) (h : idx ≤ n),
      (planarSubroutineAuxM s oppR oppL k idx h).ret = true ↔
        ∃ i : Fin n, i.val < idx ∧ (planarCheckAtM s oppR oppL k i).ret = true
  | 0, _ => by simp [planarSubroutineAuxM]
  | idx + 1, h => by
    simp only [planarSubroutineAuxM, TimeM.ret_bind, TimeM.ret_pure, Bool.or_eq_true,
      planarSubroutineAuxM_ret s oppR oppL k idx (Nat.le_of_succ_le h)]
    constructor
    · rintro (⟨i, hi, hci⟩ | hcur)
      · exact ⟨i, Nat.lt_succ_of_lt hi, hci⟩
      · exact ⟨⟨idx, h⟩, Nat.lt_succ_self idx, hcur⟩
    · rintro ⟨i, hi, hci⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · left; exact ⟨i, hlt, hci⟩
      · right
        have : i = ⟨idx, h⟩ := Fin.ext heq
        exact this ▸ hci

/-- Precompute the `n` opposite-neighbor indices in `TimeM ℕ`, performing `2n` binary searches
via `Cslib.Query.lowerBoundQ` (`main.tex:180, 190`) and populating both lookup tables directly
from the returned binary-search indices. -/
noncomputable def precomputeOppM {n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin 2)) :
    (idx : ℕ) → idx ≤ n → TimeM ℕ ((Fin n → Fin n) × (Fin n → Fin n))
  | 0, _ => pure (fun i ↦ i, fun i ↦ i)
  | idx + 1, h => do
    let res ← precomputeOppM s idx (Nat.le_of_succ_le h)
    let i : Fin n := ⟨idx, h⟩
    let oracle : {ι : Type} → Cslib.Query.ProbeQuery ι → ι :=
      Cslib.Query.ProbeQuery.oracleOf fun m ↦
        if hm : m < n then
          by classical exact decide (polarAngle (s ⟨m, hm⟩) < oppAngle (polarAngle (s i)))
        else false
    let kR ← runQueryTimeM oracle (fun _ ↦ 1) (Cslib.Query.lowerBoundQ 0 n)
    let kL ← runQueryTimeM oracle (fun _ ↦ 1) (Cslib.Query.lowerBoundQ 0 n)
    let r : Fin n := ⟨(kR + n - 1) % n, Nat.mod_lt _ i.pos⟩
    let l : Fin n := ⟨kL % n, Nat.mod_lt _ i.pos⟩
    pure (Function.update res.1 i r, Function.update res.2 i l)

private theorem precomputeOppM_ret_lt {n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ∀ (idx : ℕ) (h : idx ≤ n) (j : Fin n), j.val < idx →
      (precomputeOppM s idx h).ret.1 j = oppRight s j ∧
        (precomputeOppM s idx h).ret.2 j = oppLeft s j
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | idx + 1, h, j, hj => by
    classical
    simp only [precomputeOppM, TimeM.ret_bind, TimeM.ret_pure]
    by_cases hji : j = ⟨idx, h⟩
    · subst hji
      simp only [Function.update_self]
      have heval :
          (runQueryTimeM
              (Cslib.Query.ProbeQuery.oracleOf fun m ↦
                if hm : m < n then
                  decide (polarAngle (s ⟨m, hm⟩) < oppAngle (polarAngle (s ⟨idx, h⟩)))
                else false)
              (fun _ ↦ 1) (Cslib.Query.lowerBoundQ 0 n)).ret =
            oppSearchIdx s ⟨idx, h⟩ := by
        dsimp only [runQueryTimeM]
        rw [Cslib.Query.eval_lowerBoundQ]
        refine lowerBound_eq_oppSearchIdx fun m ↦ ?_
        by_cases hm : m < n <;> simp [hm]
      constructor
      · apply Fin.ext
        rw [oppRight_val, heval]
      · apply Fin.ext
        rw [oppLeft_val, heval]
    · have hj_lt : j.val < idx := by
        have hne : j.val ≠ idx := fun heq ↦ hji (Fin.ext heq)
        omega
      simpa [Function.update_of_ne hji] using
        precomputeOppM_ret_lt s idx (Nat.le_of_succ_le h) j hj_lt

private theorem precomputeOppM_ret {n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin 2)) :
    (precomputeOppM s n le_rfl).ret = (oppRight s, oppLeft s) :=
  Prod.ext
    (funext fun j ↦ (precomputeOppM_ret_lt s n le_rfl j j.isLt).1)
    (funext fun j ↦ (precomputeOppM_ret_lt s n le_rfl j j.isLt).2)

private theorem precomputeOppM_time {n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ∀ (idx : ℕ) (h : idx ≤ n), (precomputeOppM s idx h).time ≤ 2 * idx * (Nat.log 2 n + 1)
  | 0, _ => by simp [precomputeOppM]
  | idx + 1, h => by
    classical
    have hih := precomputeOppM_time s idx (Nat.le_of_succ_le h)
    let oracle : {ι : Type} → Cslib.Query.ProbeQuery ι → ι :=
      Cslib.Query.ProbeQuery.oracleOf fun m ↦
        if hm : m < n then
          decide (polarAngle (s ⟨m, hm⟩) < oppAngle (polarAngle (s ⟨idx, h⟩)))
        else false
    have hq : (runQueryTimeM oracle (fun _ ↦ 1) (Cslib.Query.lowerBoundQ 0 n)).time ≤
        Nat.log 2 n + 1 := by
      simpa [runQueryTimeM] using
        Cslib.Query.cost_lowerBoundQ_le oracle (fun _ ↦ 1) (c := 1) (lo := 0) (hi := n)
          (fun _ _ _ ↦ le_rfl)
    simp only [precomputeOppM, TimeM.time_bind, TimeM.time_pure, add_zero]
    calc
      (precomputeOppM s idx (Nat.le_of_succ_le h)).time +
          ((runQueryTimeM oracle (fun _ ↦ 1) (Cslib.Query.lowerBoundQ 0 n)).time +
            (runQueryTimeM oracle (fun _ ↦ 1) (Cslib.Query.lowerBoundQ 0 n)).time)
        ≤ 2 * idx * (Nat.log 2 n + 1) + ((Nat.log 2 n + 1) + (Nat.log 2 n + 1)) := by omega
      _ = 2 * (idx + 1) * (Nat.log 2 n + 1) := by ring

/-- **Planar Algorithm (`main.tex:179-185`)**: Given `S ⊂ ℝ²` and `q ∈ ℝ²`:
1. Centrally project and radially sort `S` around `q` via `Cslib.Query.mergeSort` (`O(n log n)`).
2. Precompute opposite neighbors `s^(r)` and `s^(ℓ)` via `2n` binary searches (`O(n log n)`).
3. Binary search over `k ∈ {0, …, n}` via `Cslib.Query.lowerBoundQ` calling the `O(n)`
   subroutine `planarSubroutineM` (`O(n log n)`), returning `0` if `k = 0` fails and otherwise the
   largest `k + 1` for which `(k + 1)`-enclosing intervals exist. -/
noncomputable def planarEnclosingDepthAlg
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (q : EuclideanSpace ℝ (Fin 2)) : TimeM ℕ ℕ := by
  classical
  let raw : List (EuclideanSpace ℝ (Fin 2)) := S.toList.map (fun p ↦ (‖p - q‖⁻¹) • (p - q))
  let sortOracle : {ι : Type} → Cslib.Query.LEQuery (EuclideanSpace ℝ (Fin 2)) ι → ι :=
    fun | .le a b => decide (polarAngle a ≤ polarAngle b)
  exact do
    let sorted ← runQueryTimeM sortOracle (fun _ ↦ 1) (Cslib.Query.mergeSort raw)
    let n := sorted.length
    let s : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ sorted[i.val]'(i.isLt)
    let (oppR, oppL) ← precomputeOppM s n le_rfl
    let subOracle : {ι : Type} → Cslib.Query.ProbeQuery ι → ι :=
      Cslib.Query.ProbeQuery.oracleOf fun k ↦ (planarSubroutineM s oppR oppL k).ret
    let subWeight : {ι : Type} → Cslib.Query.ProbeQuery ι → ℕ :=
      fun | .probe k => (planarSubroutineM s oppR oppL k).time
    let kStar ← runQueryTimeM subOracle subWeight (Cslib.Query.lowerBoundQ 0 n)
    pure kStar

/-- Helper: `Set.range p` for a `Fin 3`-indexed triple `p` equals `{p 0, p 1, p 2}`. -/
private theorem range_fin3 {α : Type*} (p : Fin 3 → α) :
    Set.range p = ({p 0, p 1, p 2} : Set α) := by
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨r, rfl⟩; fin_cases r <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- Helper: any `(k + 1)`-enclosing family `P₀, P₁, P₂` on a CCW unit circle can have `P₀` replaced
by a cyclic interval `[s_a, s_{a+k}]` while remaining `(k + 1)`-enclosing. -/
private theorem exists_interval_first_of_kEncloses {n : ℕ}
    {s : Fin n → EuclideanSpace ℝ (Fin 2)} (hs : IsCCWUnitCircle s) {k : ℕ}
    {I₁ I₂ I₃ : Finset (Fin n)}
    (henc : KEncloses (k + 1) ![I₁.image s, I₂.image s, I₃.image s] 0) :
    ∃ a : Fin n, KEncloses (k + 1)
      ![cyclicInterval s a (modShift a k), I₂.image s, I₃.image s] 0 := by
  classical
  rcases kEncloses_iff.mp henc with ⟨henc_e, henc_c⟩
  rcases encloses_iff.mp henc_e with ⟨henc_disj, henc_trans⟩
  let θ : Fin n → ℝ := fun x ↦ polarAngle (s x)
  have hI₁_card : I₁.card = k + 1 := by
    have h := henc_c 0
    simpa [Finset.card_image_of_injective _ hs.injective] using h
  have hI₂_card : I₂.card = k + 1 := by
    have h := henc_c 1
    simpa [Finset.card_image_of_injective _ hs.injective] using h
  have hI₃_card : I₃.card = k + 1 := by
    have h := henc_c 2
    simpa [Finset.card_image_of_injective _ hs.injective] using h
  have hdisj12 : Disjoint I₁ I₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Finset.disjoint_left.mp (henc_disj (show (0 : Fin 3) ≠ 1 by decide))
      (Finset.mem_image_of_mem s hx1) (Finset.mem_image_of_mem s hx2)
  have hdisj13 : Disjoint I₁ I₃ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx3
    exact Finset.disjoint_left.mp (henc_disj (show (0 : Fin 3) ≠ 2 by decide))
      (Finset.mem_image_of_mem s hx1) (Finset.mem_image_of_mem s hx3)
  have hdisj23 : Disjoint I₂ I₃ := by
    rw [Finset.disjoint_left]
    intro x hx2 hx3
    exact Finset.disjoint_left.mp (henc_disj (show (1 : Fin 3) ≠ 2 by decide))
      (Finset.mem_image_of_mem s hx2) (Finset.mem_image_of_mem s hx3)
  have hkn : k + 1 ≤ n := by
    have hle : I₁.card ≤ n := by simpa using Finset.card_le_univ I₁
    omega
  have hk_lt : k < n := by omega
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (show 0 < I₂.card by omega)
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (show 0 < I₃.card by omega)
  have hI₁_ne : I₁.Nonempty := Finset.card_pos.mp (show 0 < I₁.card by omega)
  -- Fix `b₀ ∈ I₂`: every `a ∈ I₁` lies on the SAME open semicircle wrt `s b₀`, so `I₁` lies in an
  -- open semicircle `(b₀, -b₀)` or `(-b₀, b₀)`. Pick `a_min ∈ I₁` minimizing `cyclicDist b₀ a`!
  obtain ⟨a_min, ha_min, ha_min_le⟩ :=
    Finset.exists_min_image I₁ (fun a ↦ cyclicDist b₀ a) hI₁_ne
  obtain ⟨a_max, ha_max, ha_max_ge⟩ :=
    Finset.exists_max_image I₁ (fun a ↦ cyclicDist b₀ a) hI₁_ne
  -- Every `a ∈ I₁` lies in `cyclicIdxSet a_min a_max`!
  have hI₁_sub : I₁ ⊆ cyclicIdxSet a_min a_max := fun a ha ↦
    mem_cyclicIdxSet_of_cyclicDist_between (ha_min_le a ha) (ha_max_ge a ha)
  have hk_le : k ≤ cyclicDist a_min a_max := by
    have := Finset.card_le_card hI₁_sub
    rw [hI₁_card, card_cyclicIdxSet] at this
    omega
  have hint_sub : cyclicIdxSet a_min (modShift a_min k) ⊆ cyclicIdxSet a_min a_max := by
    intro x hx
    rw [mem_cyclicIdxSet_iff_cyclicDist_le, cyclicDist_modShift hk_lt] at hx
    rw [mem_cyclicIdxSet_iff_cyclicDist_le]
    exact le_trans hx hk_le
  -- Crucial claim: for EVERY `b ∈ I₂` and `c ∈ I₃`, neither `b` nor `c` lies in `[a_min, a_max]`,
  -- AND every `x ∈ [a_min, a_max]` satisfies `0 ∈ conv {s x, s b, s c}`!
  have htrans : ∀ a ∈ I₁, ∀ b ∈ I₂, ∀ c ∈ I₃,
      (0 : EuclideanSpace ℝ (Fin 2)) ∈
        convexHull ℝ ({s a, s b, s c} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro a ha b hb c hc
    have hmem := henc_trans ![s a, s b, s c] (fun r ↦ by
      fin_cases r
      · exact Finset.mem_image_of_mem s ha
      · exact Finset.mem_image_of_mem s hb
      · exact Finset.mem_image_of_mem s hc)
    rwa [range_fin3] at hmem
  -- For fixed `b ∈ I₂, c ∈ I₃`, all of `I₁` lies in the open arc opposite to the shorter arc
  -- `(b,c)`, which has angular length `< π` and does not contain `b` or `c`. Since `b₀ ∈ I₂` is
  -- outside `[a_min, a_max]` (as `cyclicDist b₀ a_min > 0`), `[a_min, a_max]` stays inside it!
  have hb₀_not : b₀ ∉ cyclicIdxSet a_min a_max := by
    have hne1 : a_min ≠ b₀ := fun h ↦ Finset.disjoint_left.mp hdisj12 ha_min (h ▸ hb₀)
    have hne2 : a_max ≠ b₀ := fun h ↦ Finset.disjoint_left.mp hdisj12 ha_max (h ▸ hb₀)
    exact not_mem_cyclicIdxSet_of_ne_of_cyclicDist_le hne1 hne2 (ha_min_le a_max ha_max)
  have hsame_side : ∀ (x : Fin n), x ∈ cyclicIdxSet a_min a_max →
      ∀ (y : Fin n), y ∉ cyclicIdxSet a_min a_max →
      ((0 < cross2D (s y) (s a_min) ∧ 0 < cross2D (s y) (s a_max)) → 0 < cross2D (s y) (s x)) ∧
      ((cross2D (s y) (s a_min) < 0 ∧ cross2D (s y) (s a_max) < 0) → cross2D (s y) (s x) < 0) := by
    intro x hx y hy
    have hrot_pos : ∀ z : Fin n, 0 < cross2D (s y) (s z) ↔
        0 < ccwAngle (θ y) (θ z) ∧ ccwAngle (θ y) (θ z) < Real.pi := fun z ↦ by
      rw [← unitVec_polarAngle (hs.norm_eq y), ← unitVec_polarAngle (hs.norm_eq z)]
      exact cross2D_unitVec_pos_iff (polarAngle_nonneg _) (polarAngle_lt_two_pi _)
        (polarAngle_nonneg _) (polarAngle_lt_two_pi _)
    have hrot_neg : ∀ z : Fin n, cross2D (s y) (s z) < 0 ↔
        Real.pi < ccwAngle (θ y) (θ z) := fun z ↦ by
      have h0 := ccwAngle_nonneg (polarAngle_lt_two_pi (s y)) (polarAngle_nonneg (s z))
      have h1 := hrot_pos z
      have hzero : cross2D (s y) (s z) = 0 ↔
          ccwAngle (θ y) (θ z) = 0 ∨ ccwAngle (θ y) (θ z) = Real.pi := by
        rw [← unitVec_polarAngle (hs.norm_eq y), ← unitVec_polarAngle (hs.norm_eq z)]
        exact cross2D_unitVec_eq_zero_iff (polarAngle_nonneg _) (polarAngle_lt_two_pi _)
          (polarAngle_nonneg _) (polarAngle_lt_two_pi _)
      constructor
      · intro hlt
        by_contra hle
        have hle' : ccwAngle (θ y) (θ z) ≤ Real.pi := not_lt.mp hle
        rcases eq_or_lt_of_le h0 with h0' | h0'
        · linarith [hzero.mpr (Or.inl h0'.symm)]
        · rcases eq_or_lt_of_le hle' with hp' | hp'
          · linarith [hzero.mpr (Or.inr hp')]
          · linarith [h1.mpr ⟨h0', hp'⟩]
      · intro hgt
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with h0' | hpos
        · rcases hzero.mp h0'.symm with h | h <;> linarith [Real.pi_pos]
        · linarith [(h1.mp hpos).2]
    -- Since `y ∉ [a_min, a_max]` and `x ∈ [a_min, a_max]`, in the cyclic order starting from `y`,
    -- we have `ccwAngle y a_min ≤ ccwAngle y x ≤ ccwAngle y a_max`!
    have h1 : cyclicDist y a_min ≤ cyclicDist y x ∧ cyclicDist y x ≤ cyclicDist y a_max :=
      cyclicDist_le_of_mem_of_not_mem hx hy
    have hθ1 : ccwAngle (θ y) (θ a_min) ≤ ccwAngle (θ y) (θ x) :=
      (mem_cyclicIdxSet_iff_ccwAngle_le hs).mp (mem_cyclicIdxSet_iff_cyclicDist_le.mpr h1.1)
    have hθ2 : ccwAngle (θ y) (θ x) ≤ ccwAngle (θ y) (θ a_max) :=
      (mem_cyclicIdxSet_iff_ccwAngle_le hs).mp (mem_cyclicIdxSet_iff_cyclicDist_le.mpr h1.2)
    constructor
    · rintro ⟨hmin, hmax⟩
      rw [hrot_pos] at hmin hmax ⊢
      exact ⟨lt_of_lt_of_le hmin.1 hθ1, lt_of_le_of_lt hθ2 hmax.2⟩
    · rintro ⟨hmin, hmax⟩
      rw [hrot_neg] at hmin hmax ⊢
      exact lt_of_lt_of_le hmin hθ1
  -- Show first that `c ∈ I₃` cannot lie in `[a_min, a_max]`, and `b ∈ I₂` cannot lie in `[a_min,
  -- a_max]`!
  have hsign_all : ∀ a ∈ I₁, ∀ b ∈ I₂, ∀ c ∈ I₃,
      (0 < cross2D (s a) (s b) ∧ 0 < cross2D (s b) (s c) ∧ 0 < cross2D (s c) (s a)) ∨
        (cross2D (s a) (s b) < 0 ∧ cross2D (s b) (s c) < 0 ∧ cross2D (s c) (s a) < 0) := by
    intro a ha b hb c hc
    have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj12 ha (h ▸ hb)
    have hbc : b ≠ c := fun h ↦ Finset.disjoint_left.mp hdisj23 hb (h ▸ hc)
    have hca : c ≠ a := fun h ↦ Finset.disjoint_left.mp hdisj13 ha (h ▸ hc)
    exact (zero_mem_convexHull_triple_iff_cross2D (hs.cross2D_ne_zero hab)
      (hs.cross2D_ne_zero hbc) (hs.cross2D_ne_zero hca)).mp (htrans a ha b hb c hc)
  have hI₃_disj : ∀ c ∈ I₃, c ∉ cyclicIdxSet a_min a_max := by
    intro c hc hc_in
    -- `a_min` and `a_max` are on the SAME side of `b₀` (opposite to `c`), so EVERY `x ∈ [a_min,
    -- a_max]`
    -- (including `c`!) is on the SAME side of `b₀` as `a_min`!
    -- Wait: `c` is on the OPPOSITE side of `b₀` from `a_min` because `0 ∈ conv {a_min, b₀, c}`!
    rcases hsign_all a_min ha_min b₀ hb₀ c hc with hpos | hneg
    · have hmax : cross2D (s b₀) (s a_max) < 0 := by
        rcases hsign_all a_max ha_max b₀ hb₀ c hc with h | h
        · rw [cross2D_antisymm (s b₀) (s a_max)]; linarith [h.1]
        · linarith [h.2.1, hpos.2.1]
      have hmin : cross2D (s b₀) (s a_min) < 0 := by
        rw [cross2D_antisymm (s b₀) (s a_min)]; linarith [hpos.1]
      have hc_neg := (hsame_side c hc_in b₀ hb₀_not).2 ⟨hmin, hmax⟩
      linarith [hpos.2.1]
    · have hmax : 0 < cross2D (s b₀) (s a_max) := by
        rcases hsign_all a_max ha_max b₀ hb₀ c hc with h | h
        · linarith [h.2.1, hneg.2.1]
        · rw [cross2D_antisymm (s b₀) (s a_max)]; linarith [h.1]
      have hmin : 0 < cross2D (s b₀) (s a_min) := by
        rw [cross2D_antisymm (s b₀) (s a_min)]; linarith [hneg.1]
      have hc_pos := (hsame_side c hc_in b₀ hb₀_not).1 ⟨hmin, hmax⟩
      linarith [hneg.2.1]
  have hI₂_disj : ∀ b ∈ I₂, b ∉ cyclicIdxSet a_min a_max := by
    intro b hb hb_in
    have hc₀_not : c₀ ∉ cyclicIdxSet a_min a_max := hI₃_disj c₀ hc₀
    rcases hsign_all a_min ha_min b hb c₀ hc₀ with hpos | hneg
    · have hmax : 0 < cross2D (s c₀) (s a_max) := by
        rcases hsign_all a_max ha_max b hb c₀ hc₀ with h | h
        · exact h.2.2
        · linarith [h.2.1, hpos.2.1]
      have hb_pos := (hsame_side b hb_in c₀ hc₀_not).1 ⟨hpos.2.2, hmax⟩
      rw [cross2D_antisymm (s c₀) (s b)] at hb_pos
      linarith [hpos.2.1]
    · have hmax : cross2D (s c₀) (s a_max) < 0 := by
        rcases hsign_all a_max ha_max b hb c₀ hc₀ with h | h
        · linarith [h.2.1, hneg.2.1]
        · exact h.2.2
      have hb_neg := (hsame_side b hb_in c₀ hc₀_not).2 ⟨hneg.2.2, hmax⟩
      rw [cross2D_antisymm (s c₀) (s b)] at hb_neg
      linarith [hneg.2.1]
  -- Now prove `KEncloses (k + 1) ![cyclicInterval s a_min (modShift a_min k), I₂.image s, I₃.image
  -- s] 0`!
  refine ⟨a_min, ?_⟩
  rw [kEncloses_iff, encloses_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u v huv
    have hdisj_idx : ∀ u v : Fin 3, u ≠ v →
        Disjoint (![cyclicIdxSet a_min (modShift a_min k), I₂, I₃] u)
          (![cyclicIdxSet a_min (modShift a_min k), I₂, I₃] v) := by
      intro u v huv
      fin_cases u <;> fin_cases v
      · exact (huv rfl).elim
      · exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦ hI₂_disj x hx2 (hint_sub hx1)
      · exact Finset.disjoint_left.mpr fun x hx1 hx3 ↦ hI₃_disj x hx3 (hint_sub hx1)
      · exact (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ hI₂_disj x hx2 (hint_sub hx1)).symm
      · exact (huv rfl).elim
      · exact hdisj23
      · exact (Finset.disjoint_left.mpr fun x hx1 hx3 ↦ hI₃_disj x hx3 (hint_sub hx1)).symm
      · exact hdisj23.symm
      · exact (huv rfl).elim
    have himg : ∀ r : Fin 3,
        (![cyclicInterval s a_min (modShift a_min k), I₂.image s, I₃.image s] r) =
          (![cyclicIdxSet a_min (modShift a_min k), I₂, I₃] r).image s := by
      intro r
      fin_cases r
      · exact cyclicInterval_eq_image s a_min (modShift a_min k)
      · rfl
      · rfl
    change Disjoint _ _
    rw [himg u, himg v, Finset.disjoint_left]
    intro p hpu hpv
    rcases Finset.mem_image.mp hpu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hpv with ⟨y, hy, hyx⟩
    exact Finset.disjoint_left.mp (hdisj_idx u v huv) hx (hs.injective hyx ▸ hy)
  · intro p hp
    have hp0 : p 0 ∈ (cyclicIdxSet a_min (modShift a_min k)).image s := by
      have h := hp 0
      rwa [Matrix.cons_val_zero, cyclicInterval_eq_image] at h
    rcases Finset.mem_image.mp hp0 with ⟨x, hx, hx_eq⟩
    rcases Finset.mem_image.mp (hp 1) with ⟨b, hb, hb_eq⟩
    rcases Finset.mem_image.mp (hp 2) with ⟨c, hc, hc_eq⟩
    have hx_big : x ∈ cyclicIdxSet a_min a_max := hint_sub hx
    have hb_not : b ∉ cyclicIdxSet a_min a_max := hI₂_disj b hb
    have hc_not : c ∉ cyclicIdxSet a_min a_max := hI₃_disj c hc
    have hxb : x ≠ b := fun h ↦ hb_not (h ▸ hx_big)
    have hbc : b ≠ c := fun h ↦ Finset.disjoint_left.mp hdisj23 hb (h ▸ hc)
    have hcx : c ≠ x := fun h ↦ hc_not (h ▸ hx_big)
    have hrange : Set.range p = ({s x, s b, s c} : Set _) := by
      rw [range_fin3, hx_eq, hb_eq, hc_eq]
    rw [hrange, zero_mem_convexHull_triple_iff_cross2D (hs.cross2D_ne_zero hxb)
      (hs.cross2D_ne_zero hbc) (hs.cross2D_ne_zero hcx)]
    rcases hsign_all a_min ha_min b hb c hc with hpos | hneg
    · left
      have hmax : 0 < cross2D (s a_max) (s b) ∧ 0 < cross2D (s c) (s a_max) := by
        rcases hsign_all a_max ha_max b hb c hc with h | h
        · exact ⟨h.1, h.2.2⟩
        · linarith [h.2.1, hpos.2.1]
      have h1 : cross2D (s b) (s x) < 0 :=
        (hsame_side x hx_big b hb_not).2
          ⟨by rw [cross2D_antisymm (s b) (s a_min)]; linarith [hpos.1],
           by rw [cross2D_antisymm (s b) (s a_max)]; linarith [hmax.1]⟩
      have h2 : 0 < cross2D (s c) (s x) :=
        (hsame_side x hx_big c hc_not).1 ⟨hpos.2.2, hmax.2⟩
      rw [cross2D_antisymm (s b) (s x)] at h1
      exact ⟨by linarith, hpos.2.1, h2⟩
    · right
      have hmax : cross2D (s a_max) (s b) < 0 ∧ cross2D (s c) (s a_max) < 0 := by
        rcases hsign_all a_max ha_max b hb c hc with h | h
        · linarith [h.2.1, hneg.2.1]
        · exact ⟨h.1, h.2.2⟩
      have h1 : 0 < cross2D (s b) (s x) :=
        (hsame_side x hx_big b hb_not).1
          ⟨by rw [cross2D_antisymm (s b) (s a_min)]; linarith [hneg.1],
           by rw [cross2D_antisymm (s b) (s a_max)]; linarith [hmax.1]⟩
      have h2 : cross2D (s c) (s x) < 0 :=
        (hsame_side x hx_big c hc_not).2 ⟨hneg.2.2, hmax.2⟩
      rw [cross2D_antisymm (s b) (s x)] at h1
      exact ⟨by linarith, hneg.2.1, h2⟩
  · intro r
    fin_cases r
    · change (cyclicInterval s a_min (modShift a_min k)).card = k + 1
      rw [card_cyclicInterval_of_injective hs.injective, cyclicDist_modShift hk_lt]
    · exact henc_c 1
    · exact henc_c 2

/-- **Theorem 1 — Correctness (`main.tex:183-191`)**: For any finite point set `S ⊂ ℝ²` and query
point `q ∉ S` with `S ∪ {q}` in general position, `planarEnclosingDepthAlg S q` returns the exact
enclosing depth `enclosingDepth S q`. -/
theorem planarEnclosingDepthAlg_correct
    {S : Finset (EuclideanSpace ℝ (Fin 2))} {q : EuclideanSpace ℝ (Fin 2)}
    (hgp : InGeneralPositionSet (insert q (S : Set (EuclideanSpace ℝ (Fin 2)))))
    (hq : q ∉ S) :
    (planarEnclosingDepthAlg S q).ret = enclosingDepth S q := by
  classical
  -- Step 1: Translate by `-q` and project onto the unit circle centered at `0`.
  let proj : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ (‖p - q‖⁻¹) • (p - q)
  have hS_eq : enclosingDepth (S.image proj) 0 = enclosingDepth S q := by
    have h1 := enclosingDepth_centralProject hgp hq
    have h2 := enclosingDepth_image_sub (S.image (centralProject q)) q
    have himg : (S.image (centralProject q)).image (· - q) = S.image proj := by
      ext x
      simp only [Finset.mem_image, proj]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, (centralProject_sub_eq q p).symm⟩
      · rintro ⟨p, hp, rfl⟩; exact ⟨centralProject q p, ⟨p, hp, rfl⟩, centralProject_sub_eq q p⟩
    rw [himg] at h2
    exact h2.trans h1
  -- Show `proj` is injective on `S` and `S.image proj` has no antipodal pairs and unit norms.
  have hproj_inj : Set.InjOn proj (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro a ha b hb heq
    apply centralProject_injOn hgp hq ha hb
    exact (centralProject_eq_iff q a b).mpr heq
  let raw : List (EuclideanSpace ℝ (Fin 2)) := S.toList.map proj
  let sortOracle : {ι : Type} → Cslib.Query.LEQuery (EuclideanSpace ℝ (Fin 2)) ι → ι :=
    fun | .le a b => decide (polarAngle a ≤ polarAngle b)
  let sorted : List (EuclideanSpace ℝ (Fin 2)) :=
    (Cslib.Query.mergeSort raw).eval sortOracle
  have hperm : List.Perm sorted raw := Cslib.Query.mergeSort_perm sortOracle raw
  have hsorted_nodup : sorted.Nodup := by
    rw [hperm.nodup_iff]
    exact (S.nodup_toList).map_on fun a ha b hb h ↦
      hproj_inj (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb) h
  have hsorted_mem : ∀ x, x ∈ sorted ↔ x ∈ S.image proj := fun x ↦ by
    rw [hperm.mem_iff, List.mem_map, Finset.mem_image]
    simp [Finset.mem_toList]
  have hsorted_pw : sorted.Pairwise (fun a b ↦ polarAngle a ≤ polarAngle b) := by
    have hr_total : Std.Total (fun a b : EuclideanSpace ℝ (Fin 2) ↦ polarAngle a ≤ polarAngle b) :=
      ⟨fun a b ↦ le_total (polarAngle a) (polarAngle b)⟩
    have hr_trans : IsTrans (EuclideanSpace ℝ (Fin 2))
        (fun a b ↦ polarAngle a ≤ polarAngle b) :=
      ⟨fun _ _ _ h1 h2 ↦ le_trans h1 h2⟩
    exact Cslib.Query.mergeSort_sorted (fun a b ↦ polarAngle a ≤ polarAngle b)
      sortOracle (fun _ _ ↦ rfl) raw
  let n := sorted.length
  let s : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ sorted[i.val]'(i.isLt)
  -- Verify `IsCCWUnitCircle s`!
  have hs_unit : ∀ i : Fin n, ‖s i‖ = 1 := by
    intro i
    have hmem : s i ∈ S.image proj := (hsorted_mem (s i)).mp (List.getElem_mem i.isLt)
    rcases Finset.mem_image.mp hmem with ⟨p, hp, hp_eq⟩
    rw [← hp_eq]
    have hpq : p ≠ q := fun h ↦ hq (h ▸ hp)
    have hpos : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
    simp [proj, norm_smul, inv_mul_cancel₀ hpos.ne']
  have hs_inj : Function.Injective s := fun i j hij ↦ by
    ext
    exact (List.Nodup.getElem_inj_iff hsorted_nodup).mp hij
  have hs_ccw : IsCCWUnitCircle s := by
    rw [isCCWUnitCircle_iff]
    refine ⟨hs_unit, ?_, ?_⟩
    · intro i j hij
      have hle : polarAngle (s i) ≤ polarAngle (s j) :=
        List.pairwise_iff_getElem.mp hsorted_pw i.val j.val i.isLt j.isLt hij
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hseq : s i = s j := by
        rw [← unitVec_polarAngle (hs_unit i), ← unitVec_polarAngle (hs_unit j), heq]
      exact (ne_of_lt hij) (hs_inj hseq)
    · intro i j hanti
      rcases Finset.mem_image.mp ((hsorted_mem (s i)).mp (List.getElem_mem i.isLt)) with
        ⟨a, ha, ha_eq⟩
      rcases Finset.mem_image.mp ((hsorted_mem (s j)).mp (List.getElem_mem j.isLt)) with
        ⟨b, hb, hb_eq⟩
      have ha_ne : a ≠ q := fun h ↦ hq (h ▸ ha)
      have hb_ne : b ≠ q := fun h ↦ hq (h ▸ hb)
      have hab : a ≠ b := by
        rintro rfl
        have : s i = s j := by rw [← ha_eq, ← hb_eq]
        rw [this] at hanti
        have hzero : s j = 0 := by
          have : (2 : ℝ) • s j = 0 := by
            rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hanti
          exact (smul_eq_zero.mp this).resolve_left two_ne_zero
        have := hs_unit j; rw [hzero, norm_zero] at this; norm_num at this
      have hgp0 : InGeneralPositionSet (insert 0 ((· + (-q)) '' (S : Set _))) := by
        have h := hgp.image_add (-q)
        simpa [Set.image_insert_eq] using h
      have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ (· + (-q)) '' (S : Set _) := by
        rintro ⟨x, hx, hxq⟩
        have : x = q := by have := congrArg (· + q) hxq; simpa using this
        exact hq (this ▸ Finset.mem_coe.mp hx)
      have hcr := cross2D_ne_zero_of_inGeneralPosition hgp0 h0
        ⟨a, Finset.mem_coe.mpr ha, rfl⟩ ⟨b, Finset.mem_coe.mpr hb, rfl⟩
        (fun h ↦ hab (by have := congrArg (· + q) h; simpa using this))
      have hzero : cross2D (s i) (s j) = 0 := by
        rw [hanti, cross2D_neg_left, cross2D_self, neg_zero]
      rw [← ha_eq, ← hb_eq] at hzero
      simp only [proj, cross2D_smul_left, cross2D_smul_right] at hzero
      have hna : ‖a - q‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ha_ne))
      have hnb : ‖b - q‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hb_ne))
      have hcr0 := (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hnb)).resolve_left hna
      rw [sub_eq_add_neg, sub_eq_add_neg] at hcr0
      exact hcr hcr0
  have hSimg_eq : Finset.univ.image s = S.image proj := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, ← hsorted_mem x, List.mem_iff_getElem]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, i.isLt, hi⟩, fun ⟨idx, hidx, hx⟩ ↦ ⟨⟨idx, hidx⟩, hx⟩⟩
  -- Step 2: Characterize `planarSubroutineM s (oppRight s) (oppLeft s) k`!
  have hsub_iff : ∀ k : ℕ,
      (planarSubroutineM s (oppRight s) (oppLeft s) k).ret = true ↔
        k + 1 ≤ enclosingDepth (S.image proj) 0 := by
    intro k
    rw [planarSubroutineM, planarSubroutineAuxM_ret, le_enclosingDepth_iff]
    constructor
    · rintro ⟨i, _, hcheck⟩
      simp only [planarCheckAtM, TimeM.ret_bind, TimeM.ret_pure,
        Bool.and_eq_true, decide_eq_true_eq] at hcheck
      rcases hcheck with ⟨⟨h3k, ⟨⟨hd1, hd2⟩, hd3⟩⟩, htri⟩
      let ik := modShift i k
      let j := oppRight s i
      let jk := modSub j k
      let m := oppLeft s ik
      let mk := modShift m k
      have hk_lt : k < n := by omega
      have hd1' : Disjoint (cyclicIdxSet i ik) (cyclicIdxSet jk j) :=
        (cyclicIntervalsDisjointBool_eq_true_iff _ _ _ _).mp hd1
      have hd2' : Disjoint (cyclicIdxSet jk j) (cyclicIdxSet m mk) :=
        (cyclicIntervalsDisjointBool_eq_true_iff _ _ _ _).mp hd2
      have hd3' : Disjoint (cyclicIdxSet m mk) (cyclicIdxSet i ik) :=
        (cyclicIntervalsDisjointBool_eq_true_iff _ _ _ _).mp hd3
      have hend : ∀ a ∈ ({i, ik} : Finset (Fin n)), ∀ b ∈ ({jk, j} : Finset (Fin n)),
          ∀ c ∈ ({m, mk} : Finset (Fin n)),
          (0 : EuclideanSpace ℝ (Fin 2)) ∈
            convexHull ℝ ({s a, s b, s c} : Set (EuclideanSpace ℝ (Fin 2))) := by
        intro a ha b hb c hc
        have hab : a ≠ b := fun h ↦ by
          have ha' : a ∈ cyclicIdxSet i ik := by
            rcases Finset.mem_insert.mp ha with rfl | h1
            · exact left_mem_cyclicIdxSet _ _
            · rw [Finset.mem_singleton.mp h1]; exact right_mem_cyclicIdxSet _ _
          have hb' : b ∈ cyclicIdxSet jk j := by
            rcases Finset.mem_insert.mp hb with rfl | h1
            · exact left_mem_cyclicIdxSet _ _
            · rw [Finset.mem_singleton.mp h1]; exact right_mem_cyclicIdxSet _ _
          exact Finset.disjoint_left.mp hd1' ha' (h ▸ hb')
        have hbc : b ≠ c := fun h ↦ by
          have hb' : b ∈ cyclicIdxSet jk j := by
            rcases Finset.mem_insert.mp hb with rfl | h1
            · exact left_mem_cyclicIdxSet _ _
            · rw [Finset.mem_singleton.mp h1]; exact right_mem_cyclicIdxSet _ _
          have hc' : c ∈ cyclicIdxSet m mk := by
            rcases Finset.mem_insert.mp hc with rfl | h1
            · exact left_mem_cyclicIdxSet _ _
            · rw [Finset.mem_singleton.mp h1]; exact right_mem_cyclicIdxSet _ _
          exact Finset.disjoint_left.mp hd2' hb' (h ▸ hc')
        have hca : c ≠ a := fun h ↦ by
          have ha' : a ∈ cyclicIdxSet i ik := by
            rcases Finset.mem_insert.mp ha with rfl | h1
            · exact left_mem_cyclicIdxSet _ _
            · rw [Finset.mem_singleton.mp h1]; exact right_mem_cyclicIdxSet _ _
          have hc' : c ∈ cyclicIdxSet m mk := by
            rcases Finset.mem_insert.mp hc with rfl | h1
            · exact left_mem_cyclicIdxSet _ _
            · rw [Finset.mem_singleton.mp h1]; exact right_mem_cyclicIdxSet _ _
          exact Finset.disjoint_left.mp hd3' hc' (h ▸ ha')
        rw [zero_mem_convexHull_triple_iff_cross2D (hs_ccw.cross2D_ne_zero hab)
          (hs_ccw.cross2D_ne_zero hbc) (hs_ccw.cross2D_ne_zero hca)]
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
        rcases htri with ⟨⟨⟨⟨⟨⟨⟨h000, h001⟩, h010⟩, h011⟩, h100⟩, h101⟩, h110⟩, h111⟩
        simp only [originInTriangleBool, decide_eq_true_eq] at h000 h001 h010 h011
        simp only [originInTriangleBool, decide_eq_true_eq] at h100 h101 h110 h111
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
        · exact h000
        · exact h001
        · exact h010
        · exact h011
        · exact h100
        · exact h101
        · exact h110
        · exact h111
      have hall := origin_mem_convexHull_of_endpoint_intervals hs_ccw hd1' hd2' hd3' hend
      refine ⟨![cyclicInterval s i ik, cyclicInterval s jk j, cyclicInterval s m mk], ?_, ?_⟩
      · intro r x hx
        rw [← hSimg_eq]
        fin_cases r
        · change x ∈ cyclicInterval s i ik at hx
          rw [cyclicInterval_eq_image] at hx
          rcases Finset.mem_image.mp hx with ⟨idx, _, rfl⟩
          exact Finset.mem_image_of_mem s (Finset.mem_univ idx)
        · change x ∈ cyclicInterval s jk j at hx
          rw [cyclicInterval_eq_image] at hx
          rcases Finset.mem_image.mp hx with ⟨idx, _, rfl⟩
          exact Finset.mem_image_of_mem s (Finset.mem_univ idx)
        · change x ∈ cyclicInterval s m mk at hx
          rw [cyclicInterval_eq_image] at hx
          rcases Finset.mem_image.mp hx with ⟨idx, _, rfl⟩
          exact Finset.mem_image_of_mem s (Finset.mem_univ idx)
      · rw [kEncloses_iff, encloses_iff]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro u v huv
          have hidx : Disjoint (![cyclicIdxSet i ik, cyclicIdxSet jk j, cyclicIdxSet m mk] u)
              (![cyclicIdxSet i ik, cyclicIdxSet jk j, cyclicIdxSet m mk] v) := by
            fin_cases u <;> fin_cases v
            · exact (huv rfl).elim
            · exact hd1'
            · exact hd3'.symm
            · exact hd1'.symm
            · exact (huv rfl).elim
            · exact hd2'
            · exact hd3'
            · exact hd2'.symm
            · exact (huv rfl).elim
          have himg : ∀ r : Fin 3,
              (![cyclicInterval s i ik, cyclicInterval s jk j, cyclicInterval s m mk] r) =
                (![cyclicIdxSet i ik, cyclicIdxSet jk j, cyclicIdxSet m mk] r).image s := by
            intro r; fin_cases r <;> exact cyclicInterval_eq_image s _ _
          change Disjoint _ _
          rw [himg u, himg v, Finset.disjoint_left]
          intro p hpu hpv
          rcases Finset.mem_image.mp hpu with ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp hpv with ⟨b, hb, hba⟩
          exact Finset.disjoint_left.mp hidx ha (hs_ccw.injective hba ▸ hb)
        · intro p hp
          have hp0 : p 0 ∈ (cyclicIdxSet i ik).image s := by
            have h : p 0 ∈ cyclicInterval s i ik := hp 0
            rwa [cyclicInterval_eq_image] at h
          have hp1 : p 1 ∈ (cyclicIdxSet jk j).image s := by
            have h : p 1 ∈ cyclicInterval s jk j := hp 1
            rwa [cyclicInterval_eq_image] at h
          have hp2 : p 2 ∈ (cyclicIdxSet m mk).image s := by
            have h : p 2 ∈ cyclicInterval s m mk := hp 2
            rwa [cyclicInterval_eq_image] at h
          rcases Finset.mem_image.mp hp0 with ⟨a, ha, ha_eq⟩
          rcases Finset.mem_image.mp hp1 with ⟨b, hb, hb_eq⟩
          rcases Finset.mem_image.mp hp2 with ⟨c, hc, hc_eq⟩
          rw [range_fin3, ← ha_eq, ← hb_eq, ← hc_eq]
          exact hall a ha b hb c hc
        · intro r
          fin_cases r
          · change (cyclicInterval s i ik).card = k + 1
            rw [card_cyclicInterval_of_injective hs_ccw.injective, cyclicDist_modShift hk_lt]
          · change (cyclicInterval s jk j).card = k + 1
            have hdist : cyclicDist jk j = k := by
              have h := cyclicDist_modShift (a := jk) hk_lt
              rwa [modShift_modSub hk_lt] at h
            rw [card_cyclicInterval_of_injective hs_ccw.injective, hdist]
          · change (cyclicInterval s m mk).card = k + 1
            rw [card_cyclicInterval_of_injective hs_ccw.injective, cyclicDist_modShift hk_lt]
    · rintro ⟨P, hPsub, hP⟩
      have h3k : 3 * (k + 1) ≤ n := by
        have h := hP.mul_le_card hPsub
        have hcard : (S.image proj).card = n := by
          rw [← hSimg_eq, Finset.card_image_of_injective _ hs_ccw.injective, Finset.card_univ,
            Fintype.card_fin]
        omega
      let I : Fin 3 → Finset (Fin n) := fun r ↦ Finset.univ.filter (fun idx ↦ s idx ∈ P r)
      have hI_img : ∀ r : Fin 3, (I r).image s = P r := by
        intro r; ext x
        simp only [Finset.mem_image, I, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨idx, hidx, rfl⟩; exact hidx
        · intro hx
          have hxS : x ∈ Finset.univ.image s := hSimg_eq.symm ▸ hPsub r hx
          rcases Finset.mem_image.mp hxS with ⟨idx, _, rfl⟩
          exact ⟨idx, hx, rfl⟩
      have hP' : KEncloses (k + 1) ![(I 0).image s, (I 1).image s, (I 2).image s] 0 := by
        convert hP using 1
        funext r; fin_cases r <;> exact hI_img _
      obtain ⟨i, hi_enc⟩ := exists_interval_first_of_kEncloses hs_ccw hP'
      have hnbs := encloses_opposite_neighbors hs_ccw hi_enc
      rcases kEncloses_iff.mp hnbs with ⟨hnbs_e, _⟩
      rcases encloses_iff.mp hnbs_e with ⟨hnbs_disj, hnbs_trans⟩
      refine ⟨i, i.isLt, ?_⟩
      simp only [planarCheckAtM, TimeM.ret_bind, TimeM.ret_pure,
        Bool.and_eq_true, decide_eq_true_eq]
      let ik := modShift i k
      let j := oppRight s i
      let jk := modSub j k
      let m := oppLeft s ik
      let mk := modShift m k
      have hdisj_idx : ∀ u v : Fin 3, u ≠ v →
          Disjoint (![cyclicIdxSet i ik, cyclicIdxSet jk j, cyclicIdxSet m mk] u)
            (![cyclicIdxSet i ik, cyclicIdxSet jk j, cyclicIdxSet m mk] v) := by
        intro u v huv
        rw [Finset.disjoint_left]
        intro idx h1 h2
        have himg : ∀ r : Fin 3,
            (![cyclicInterval s i ik, cyclicInterval s jk j, cyclicInterval s m mk] r) =
              (![cyclicIdxSet i ik, cyclicIdxSet jk j, cyclicIdxSet m mk] r).image s := by
          intro r; fin_cases r <;> exact cyclicInterval_eq_image s _ _
        exact Finset.disjoint_left.mp (hnbs_disj huv)
          (by rw [himg u]; exact Finset.mem_image_of_mem s h1)
          (by rw [himg v]; exact Finset.mem_image_of_mem s h2)
      have htri_ok : ∀ a ∈ cyclicIdxSet i ik, ∀ b ∈ cyclicIdxSet jk j,
          ∀ c ∈ cyclicIdxSet m mk, originInTriangleBool (s a) (s b) (s c) = true := by
        intro a ha b hb c hc
        have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp
          (hdisj_idx 0 1 (by decide)) ha (h ▸ hb)
        have hbc : b ≠ c := fun h ↦ Finset.disjoint_left.mp
          (hdisj_idx 1 2 (by decide)) hb (h ▸ hc)
        have hca : c ≠ a := fun h ↦ Finset.disjoint_left.mp
          (hdisj_idx 2 0 (by decide)) hc (h ▸ ha)
        have hmem := hnbs_trans ![s a, s b, s c] (fun r ↦ by
          fin_cases r
          · change s a ∈ cyclicInterval s i ik
            rw [cyclicInterval_eq_image]; exact Finset.mem_image_of_mem s ha
          · change s b ∈ cyclicInterval s jk j
            rw [cyclicInterval_eq_image]; exact Finset.mem_image_of_mem s hb
          · change s c ∈ cyclicInterval s m mk
            rw [cyclicInterval_eq_image]; exact Finset.mem_image_of_mem s hc)
        rw [range_fin3] at hmem
        change (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ ({s a, s b, s c} : Set _) at hmem
        rw [zero_mem_convexHull_triple_iff_cross2D (hs_ccw.cross2D_ne_zero hab)
          (hs_ccw.cross2D_ne_zero hbc) (hs_ccw.cross2D_ne_zero hca)] at hmem
        simp [originInTriangleBool, hmem]
      refine ⟨⟨h3k, ⟨⟨(cyclicIntervalsDisjointBool_eq_true_iff _ _ _ _).mpr
          (hdisj_idx 0 1 (by decide)),
        (cyclicIntervalsDisjointBool_eq_true_iff _ _ _ _).mpr
          (hdisj_idx 1 2 (by decide))⟩,
        (cyclicIntervalsDisjointBool_eq_true_iff _ _ _ _).mpr
          (hdisj_idx 2 0 (by decide))⟩⟩, ?_⟩
      exact ⟨⟨⟨⟨⟨⟨⟨
        htri_ok _ (left_mem_cyclicIdxSet _ _) _ (left_mem_cyclicIdxSet _ _)
          _ (left_mem_cyclicIdxSet _ _),
        htri_ok _ (left_mem_cyclicIdxSet _ _) _ (left_mem_cyclicIdxSet _ _)
          _ (right_mem_cyclicIdxSet _ _)⟩,
        htri_ok _ (left_mem_cyclicIdxSet _ _) _ (right_mem_cyclicIdxSet _ _)
          _ (left_mem_cyclicIdxSet _ _)⟩,
        htri_ok _ (left_mem_cyclicIdxSet _ _) _ (right_mem_cyclicIdxSet _ _)
          _ (right_mem_cyclicIdxSet _ _)⟩,
        htri_ok _ (right_mem_cyclicIdxSet _ _) _ (left_mem_cyclicIdxSet _ _)
          _ (left_mem_cyclicIdxSet _ _)⟩,
        htri_ok _ (right_mem_cyclicIdxSet _ _) _ (left_mem_cyclicIdxSet _ _)
          _ (right_mem_cyclicIdxSet _ _)⟩,
        htri_ok _ (right_mem_cyclicIdxSet _ _) _ (right_mem_cyclicIdxSet _ _)
          _ (left_mem_cyclicIdxSet _ _)⟩,
        htri_ok _ (right_mem_cyclicIdxSet _ _) _ (right_mem_cyclicIdxSet _ _)
          _ (right_mem_cyclicIdxSet _ _)⟩
  -- Step 3: Binary search specification!
  rw [← hS_eq]
  change (Cslib.Query.lowerBoundQ 0 n).eval
      (Cslib.Query.ProbeQuery.oracleOf fun k ↦
        (planarSubroutineM s (precomputeOppM s n le_rfl).ret.1
          (precomputeOppM s n le_rfl).ret.2 k).ret) =
    enclosingDepth (S.image proj) 0
  rw [precomputeOppM_ret, Cslib.Query.eval_lowerBoundQ]
  simp only [Cslib.Query.ProbeQuery.oracleOf_probe]
  let t : ℕ → Bool := fun k ↦ (planarSubroutineM s (oppRight s) (oppLeft s) k).ret
  have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < n → t m' = true → t m = true := by
    intro m m' _ hmm' _ hm'
    rw [hsub_iff] at hm' ⊢
    omega
  obtain ⟨_, _, hlt_true, hge_false⟩ := Cslib.Algorithms.Lean.lowerBound_spec t hmono
  let d := enclosingDepth (S.image proj) 0
  have hd_le_n : d ≤ n := by
    have hmul := mul_enclosingDepth_le_card (S.image proj) 0
    have hcard : (S.image proj).card = n := by
      rw [← hSimg_eq, Finset.card_image_of_injective _ hs_ccw.injective, Finset.card_univ,
        Fintype.card_fin]
    omega
  change Cslib.Algorithms.Lean.lowerBound t 0 n = d
  apply le_antisymm
  · rcases eq_or_lt_of_le (Nat.zero_le (Cslib.Algorithms.Lean.lowerBound t 0 n)) with h0 | hpos
    · omega
    · have hprev := hlt_true (Cslib.Algorithms.Lean.lowerBound t 0 n - 1) (Nat.zero_le _)
        (by omega)
      rw [hsub_iff] at hprev
      omega
  · by_contra hlt
    have hge : Cslib.Algorithms.Lean.lowerBound t 0 n < d := not_le.mp hlt
    have hf := hge_false (Cslib.Algorithms.Lean.lowerBound t 0 n) le_rfl
      (lt_of_lt_of_le hge hd_le_n)
    have ht : t (Cslib.Algorithms.Lean.lowerBound t 0 n) = true := (hsub_iff _).mpr (by omega)
    rw [ht] at hf
    exact Bool.noConfusion hf

/-- **Theorem 1 — Runtime (`main.tex:183-191`)**: Unconditionally for every finite point set
`S ⊂ ℝ²` of size `n` and query point `q`, `planarEnclosingDepthAlg S q` runs in time
`O(n log n)` (`≤ n * ⌈log₂ n⌉ + 13 * n * (⌊log₂ n⌋ + 1)`). -/
theorem planarEnclosingDepthAlg_time
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (q : EuclideanSpace ℝ (Fin 2)) :
    (planarEnclosingDepthAlg S q).time ≤
      S.card * Nat.clog 2 S.card + 13 * S.card * (Nat.log 2 S.card + 1) := by
  classical
  dsimp only [planarEnclosingDepthAlg]
  simp only [TimeM.time_bind]
  let proj : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ (‖p - q‖⁻¹) • (p - q)
  let raw : List (EuclideanSpace ℝ (Fin 2)) := S.toList.map proj
  have hraw_len : raw.length = S.card := by
    simp [raw, Finset.length_toList]
  let sortOracle : {ι : Type} → Cslib.Query.LEQuery (EuclideanSpace ℝ (Fin 2)) ι → ι :=
    fun | .le a b => decide (polarAngle a ≤ polarAngle b)
  let sorted := (Cslib.Query.mergeSort raw).eval sortOracle
  have hsorted_len : sorted.length = S.card := by
    rw [(Cslib.Query.mergeSort_perm sortOracle raw).length_eq, hraw_len]
  have h1 : (runQueryTimeM sortOracle (fun _ ↦ 1) (Cslib.Query.mergeSort raw)).time ≤
      S.card * Nat.clog 2 S.card := by
    have h := Cslib.Query.mergeSort_countQueries_le sortOracle raw
    rw [hraw_len] at h
    exact h
  let s : Fin sorted.length → EuclideanSpace ℝ (Fin 2) := fun i ↦ sorted[i.val]'(i.isLt)
  have h2 : (precomputeOppM s sorted.length le_rfl).time ≤
      2 * S.card * (Nat.log 2 S.card + 1) := by
    have h := precomputeOppM_time s sorted.length le_rfl
    conv_rhs at h => rw [hsorted_len]
    exact h
  let subOracle : {ι : Type} → Cslib.Query.ProbeQuery ι → ι :=
    Cslib.Query.ProbeQuery.oracleOf fun k ↦
      (planarSubroutineM s (precomputeOppM s sorted.length le_rfl).ret.1
        (precomputeOppM s sorted.length le_rfl).ret.2 k).ret
  let subWeight : {ι : Type} → Cslib.Query.ProbeQuery ι → ℕ :=
    fun | .probe k =>
          (planarSubroutineM s (precomputeOppM s sorted.length le_rfl).ret.1
            (precomputeOppM s sorted.length le_rfl).ret.2 k).time
  have h3 :
      (runQueryTimeM subOracle subWeight (Cslib.Query.lowerBoundQ 0 sorted.length)).time ≤
        11 * S.card * (Nat.log 2 S.card + 1) := by
    have h := Cslib.Query.cost_lowerBoundQ_le subOracle subWeight
      (c := 11 * sorted.length) (lo := 0) (hi := sorted.length)
      (fun m _ _ ↦ by
        simp only [subWeight, planarSubroutineM, planarSubroutineAuxM_time]
        exact le_rfl)
    have h' : (runQueryTimeM subOracle subWeight (Cslib.Query.lowerBoundQ 0 sorted.length)).time ≤
        11 * sorted.length * (Nat.log 2 sorted.length + 1) := by
      simpa [runQueryTimeM] using h
    conv_rhs at h' => rw [hsorted_len]
    exact h'
  change (runQueryTimeM sortOracle (fun _ ↦ 1) (Cslib.Query.mergeSort raw)).time +
      ((precomputeOppM s sorted.length le_rfl).time +
        (runQueryTimeM subOracle subWeight (Cslib.Query.lowerBoundQ 0 sorted.length)).time) ≤ _
  calc
    (runQueryTimeM sortOracle (fun _ ↦ 1) (Cslib.Query.mergeSort raw)).time +
        ((precomputeOppM s sorted.length le_rfl).time +
          (runQueryTimeM subOracle subWeight (Cslib.Query.lowerBoundQ 0 sorted.length)).time)
      ≤ S.card * Nat.clog 2 S.card +
          (2 * S.card * (Nat.log 2 S.card + 1) + 11 * S.card * (Nat.log 2 S.card + 1)) := by
        omega
    _ = S.card * Nat.clog 2 S.card + 13 * S.card * (Nat.log 2 S.card + 1) := by ring

/-- Concrete `O(n log n)` corollary for `2 ≤ S.card`:
`(planarEnclosingDepthAlg S q).time ≤ 28 * (S.card * Nat.log 2 S.card)`. -/
theorem planarEnclosingDepthAlg_time_le_mul_log
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS : 2 ≤ S.card)
    (q : EuclideanSpace ℝ (Fin 2)) :
    (planarEnclosingDepthAlg S q).time ≤ 28 * (S.card * Nat.log 2 S.card) := by
  have hlog : 1 ≤ Nat.log 2 S.card := Nat.log_pos one_lt_two hS
  have hclog : Nat.clog 2 S.card ≤ Nat.log 2 S.card + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self one_lt_two S.card).le
  have h := planarEnclosingDepthAlg_time S q
  have h1 : S.card * Nat.clog 2 S.card ≤ S.card * (Nat.log 2 S.card + 1) :=
    Nat.mul_le_mul_left S.card hclog
  have h2 : Nat.log 2 S.card + 1 ≤ 2 * Nat.log 2 S.card := by omega
  have h3 : 14 * S.card * (Nat.log 2 S.card + 1) ≤ 14 * S.card * (2 * Nat.log 2 S.card) :=
    Nat.mul_le_mul_left _ h2
  calc
    (planarEnclosingDepthAlg S q).time
      ≤ S.card * Nat.clog 2 S.card + 13 * S.card * (Nat.log 2 S.card + 1) := h
    _ ≤ S.card * (Nat.log 2 S.card + 1) + 13 * S.card * (Nat.log 2 S.card + 1) := by omega
    _ = 14 * S.card * (Nat.log 2 S.card + 1) := by ring
    _ ≤ 14 * S.card * (2 * Nat.log 2 S.card) := h3
    _ = 28 * (S.card * Nat.log 2 S.card) := by ring

end PlanarAlgorithm

end Papers.arxiv_2402_12371
