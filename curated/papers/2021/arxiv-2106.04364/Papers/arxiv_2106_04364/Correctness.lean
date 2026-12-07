module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabuzima Nayak, Ripon Patgiri, "countBF: A
   General-purpose High Accuracy and Space Efficient Counting Bloom Filter", arXiv:2106.04364,
   https://arxiv.org/abs/2106.04364. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.ApproximateMembership.Spec
public import CslibFrontier.DataStructure.CountMin.Basic
public import CslibFrontier.DataStructure.StateTransition.Resource
public import CslibFrontier.Probability.PMF.Uniform
public import Papers.arxiv_2106_04364.Analysis
public import Papers.arxiv_2106_04364.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

/-!
# countBF: Semantic Correctness, Approximate Membership, Count-Min Sketch, and O(k) Bounds

This module establishes the end-to-end functional, probabilistic, frequency-estimation, and
operation-cost guarantees of `countBF` from Sabuzima Nayak and Ripon Patgiri, *"countBF: A
General-purpose High Accuracy and Space Efficient Counting Bloom Filter"* (`arXiv:2106.04364`,
Sections 2, 4.2, and 5, `main.tex:78-187, 1033-1038, 1052`), directly connecting to upstream
`CslibFrontier` specifications (`Cslib.DataStructure.ApproximateMembership`,
`Cslib.DataStructure.CountMin`, and `Cslib.DataStructure.StateTransition` / `Module` / `Bound`).

## Main definitions

* `Papers.arxiv_2106_04364.insertAll`: batch insertion of a key list via Algorithm 1.
* `Papers.arxiv_2106_04364.stepFilter`, `Papers.arxiv_2106_04364.runFilter`,
  `Papers.arxiv_2106_04364.execTranscript`, `Papers.arxiv_2106_04364.randomCountBF`:
  deterministic and randomized execution of `countBF` against
  `Cslib.DataStructure.ApproximateMembership.Op`.
* `Papers.arxiv_2106_04364.singleCounterSpec`, `Papers.arxiv_2106_04364.countBFSpec`,
  `Papers.arxiv_2106_04364.countBFModule`:
  compositional `Cslib.DataStructure.Module` expressing Algorithms 1, 3, and 5 (`insert`,
  `lookup`, `delete`) over the single-counter primitives of Algorithms 2, 4, and 6.

## Main results

* `Papers.arxiv_2106_04364.lookup_insertAll_of_mem`: unconditional zero false negatives for
  insert-only workloads (even in the presence of counter saturation/overflow).
* `Papers.arxiv_2106_04364.readCounter_runFilter_eq_activeLoad`,
  `Papers.arxiv_2106_04364.noFalseNegatives_execTranscript`:
  exact counter invariant and pathwise zero false negatives under dynamic insertions and
  deletions whenever `n * k ≤ L.counterCap`.
* `Papers.arxiv_2106_04364.randomCountBF_satisfies_spec`:
  under independent uniform hashes and coprime dimensions `(x, η)`, `(y, η)`, `countBF` satisfies
  `Cslib.DataStructure.ApproximateMembership.spec U n (((k * n) / (x * y * η)) ^ k)`.
* `Papers.arxiv_2106_04364.countMin_frequency_le_frequencyCount`,
  `Papers.arxiv_2106_04364.frequencyCount_eq_countMin_frequency_of_isolated`:
  Equation `(1)` (`main.tex:1035-1037`) never underestimates
  `Cslib.DataStructure.CountMin.frequency` in the no-overflow regime and recovers exact frequency
  whenever at least one hash counter is collision-free.
* `Papers.arxiv_2106_04364.countBFModule_bound`,
  `Papers.arxiv_2106_04364.countBFModule_client_cost_le`:
  formal `O(k)` per-operation time complexity (`main.tex:1052`) via `Cslib.DataStructure.Bound`:
  every `insert`, `lookup`, and `delete` executes exactly `k` single-counter operations, giving
  per-operation cost `≤ k * c₀` and total cost `≤ T * (k * c₀)` on any `T`-operation client.
-/

public section

namespace Papers.arxiv_2106_04364

open Finset
open scoped ENNReal

/-! ### Insert-only monotonicity and unconditional zero false negatives (`main.tex:78-149`) -/

/-- Insert every key of `xs` sequentially into `B` using Algorithm 1 (`main.tex:78-89`). -/
def insertAll {L : CountBFLayout} {K : Type*} {k : ℕ} (hashes : Fin k → K → ℕ)
    (B : CountBF L) (xs : List K) : CountBF L :=
  xs.foldl (fun acc x ↦ acc.insert hashes x) B

/-- `insertAll` never decreases any counter in `B`. -/
theorem readCounter_le_insertAll {L : CountBFLayout} {K : Type*} {k : ℕ}
    (hashes : Fin k → K → ℕ) (B : CountBF L) (xs : List K) (a : L.Addr) :
    B.readCounter a ≤ (insertAll hashes B xs).readCounter a := by
  unfold insertAll
  induction xs generalizing B with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.foldl_cons]
    exact le_trans (B.insert_mono hashes x a) (ih (B.insert hashes x))

/-- Inserting `key` makes `lookup` immediately return `true` for `key`, even under saturation. -/
theorem lookup_insert_self {L : CountBFLayout} {K : Type*} {k : ℕ}
    (hashes : Fin k → K → ℕ) (B : CountBF L) (key : K) :
    (B.insert hashes key).lookup hashes key = true := by
  rw [CountBF.lookup_eq_true_iff]
  intro r
  rw [CountBF.readCounter_insert]
  have hhit : 1 ≤ CountBF.hashHits L hashes key (L.addr (hashes r key)) :=
    CountBF.one_le_hashHits_of_eq hashes key r
  have hcap : 1 ≤ L.counterCap := L.one_le_counterCap
  exact le_min (by omega) hcap

/-- Inserting another key preserves any `lookup = true` result. -/
theorem lookup_insert_of_true {L : CountBFLayout} {K : Type*} {k : ℕ}
    (hashes : Fin k → K → ℕ) (B : CountBF L) (key key' : K)
    (h : B.lookup hashes key = true) :
    (B.insert hashes key').lookup hashes key = true := by
  rw [CountBF.lookup_eq_true_iff] at h ⊢
  intro r
  exact le_trans (h r) (B.insert_mono hashes key' _)

/-- Unconditional zero false negatives for insert-only workloads: every inserted key `key ∈ xs`
is guaranteed to pass `lookup`, regardless of collisions or counter overflow. -/
theorem lookup_insertAll_of_mem {L : CountBFLayout} {K : Type*} {k : ℕ}
    (hashes : Fin k → K → ℕ) (B : CountBF L) (xs : List K) {key : K} (hmem : key ∈ xs) :
    (insertAll hashes B xs).lookup hashes key = true := by
  induction xs generalizing B with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.mem_cons] at hmem
    unfold insertAll
    rw [List.foldl_cons]
    rcases hmem with rfl | htail
    · have hself := lookup_insert_self hashes B key
      rw [CountBF.lookup_eq_true_iff] at hself ⊢
      intro r
      exact le_trans (hself r) (readCounter_le_insertAll hashes (B.insert hashes key) xs _)
    · exact ih (B.insert hashes x) htail

/-! ### Dynamic insertions, deletions, and `Cslib.DataStructure.ApproximateMembership` -/

/-- Execute one `Cslib.DataStructure.ApproximateMembership.Op` on `B`. -/
def stepFilter {L : CountBFLayout} {U k : ℕ} (hashes : Fin k → Fin U → ℕ) (B : CountBF L) :
    Cslib.DataStructure.ApproximateMembership.Op U → CountBF L
  | .insert u => B.insert hashes u
  | .delete u => B.delete hashes u
  | .query _ => B

/-- Execute a list of approximate-membership operations starting from `B`. -/
def runFilterFrom {L : CountBFLayout} {U k : ℕ} (hashes : Fin k → Fin U → ℕ) (B : CountBF L)
    (ops : List (Cslib.DataStructure.ApproximateMembership.Op U)) : CountBF L :=
  ops.foldl (stepFilter hashes) B

/-- Execute a list of approximate-membership operations starting from `CountBF.empty L`. -/
def runFilter (L : CountBFLayout) {U k : ℕ} (hashes : Fin k → Fin U → ℕ)
    (ops : List (Cslib.DataStructure.ApproximateMembership.Op U)) : CountBF L :=
  runFilterFrom hashes (CountBF.empty L) ops

/-- `stepFilter` on an insertion applies `CountBF.insert`. -/
@[simp]
theorem stepFilter_insert {L : CountBFLayout} {U k : ℕ} (hashes : Fin k → Fin U → ℕ)
    (B : CountBF L) (u : Fin U) :
    stepFilter hashes B (.insert u) = B.insert hashes u := by rfl

/-- `stepFilter` on a deletion applies `CountBF.delete`. -/
@[simp]
theorem stepFilter_delete {L : CountBFLayout} {U k : ℕ} (hashes : Fin k → Fin U → ℕ)
    (B : CountBF L) (u : Fin U) :
    stepFilter hashes B (.delete u) = B.delete hashes u := by rfl

/-- `stepFilter` on a query leaves `B` unchanged. -/
@[simp]
theorem stepFilter_query {L : CountBFLayout} {U k : ℕ} (hashes : Fin k → Fin U → ℕ)
    (B : CountBF L) (u : Fin U) :
    stepFilter hashes B (.query u) = B := by rfl

/-- `runFilterFrom` on the empty operation list leaves `B` unchanged. -/
@[simp]
theorem runFilterFrom_nil {L : CountBFLayout} {U k : ℕ} (hashes : Fin k → Fin U → ℕ)
    (B : CountBF L) :
    runFilterFrom hashes B [] = B := by rfl

/-- `runFilterFrom` on a cons executes the head operation first. -/
@[simp]
theorem runFilterFrom_cons {L : CountBFLayout} {U k : ℕ} (hashes : Fin k → Fin U → ℕ)
    (B : CountBF L) (o : Cslib.DataStructure.ApproximateMembership.Op U)
    (rest : List (Cslib.DataStructure.ApproximateMembership.Op U)) :
    runFilterFrom hashes B (o :: rest) = runFilterFrom hashes (stepFilter hashes B o) rest := by
  rfl

/-- `runFilter` starts `runFilterFrom` at `CountBF.empty L`. -/
theorem runFilter_eq_runFilterFrom (L : CountBFLayout) {U k : ℕ} (hashes : Fin k → Fin U → ℕ)
    (ops : List (Cslib.DataStructure.ApproximateMembership.Op U)) :
    runFilter L hashes ops = runFilterFrom hashes (CountBF.empty L) ops := by rfl

/-- Produce the observable transcript of `countBF` executing `ops` from state `B`. -/
def execTranscriptFrom {L : CountBFLayout} {U k : ℕ} (hashes : Fin k → Fin U → ℕ)
    (B : CountBF L) :
    List (Cslib.DataStructure.ApproximateMembership.Op U) →
      List (Cslib.DataStructure.ApproximateMembership.Label U)
  | [] => []
  | .insert u :: rest => ⟨.insert u, ()⟩ :: execTranscriptFrom hashes (B.insert hashes u) rest
  | .delete u :: rest => ⟨.delete u, ()⟩ :: execTranscriptFrom hashes (B.delete hashes u) rest
  | .query u :: rest => ⟨.query u, B.lookup hashes u⟩ :: execTranscriptFrom hashes B rest

/-- Produce the observable transcript of `countBF` starting from the empty filter. -/
def execTranscript (L : CountBFLayout) {U k : ℕ} (hashes : Fin k → Fin U → ℕ)
    (ops : List (Cslib.DataStructure.ApproximateMembership.Op U)) :
    List (Cslib.DataStructure.ApproximateMembership.Label U) :=
  execTranscriptFrom hashes (CountBF.empty L) ops

/-- Total hash-hit load placed on counter `a` by the currently active key set `S`. -/
def activeLoad (L : CountBFLayout) {U k : ℕ} (hashes : Fin k → Fin U → ℕ)
    (S : Finset (Fin U)) (a : L.Addr) : ℕ :=
  ∑ x ∈ S, CountBF.hashHits L hashes x a

/-- Active load on every counter is bounded above by `#S * k`. -/
theorem activeLoad_le_card_mul (L : CountBFLayout) {U k : ℕ} (hashes : Fin k → Fin U → ℕ)
    (S : Finset (Fin U)) (a : L.Addr) :
    activeLoad L hashes S a ≤ #S * k := by
  unfold activeLoad
  calc
    ∑ x ∈ S, CountBF.hashHits L hashes x a ≤ ∑ _x ∈ S, k :=
      Finset.sum_le_sum fun x _ ↦ CountBF.hashHits_le hashes x a
    _ = #S * k := by simp

/-- Exact counter invariant along any admissible dynamic operation sequence when
`n * k ≤ L.counterCap`: every bit-packed counter equals `activeLoad L hashes S a`. -/
theorem readCounter_runFilterFrom_eq_activeLoad {L : CountBFLayout} {U n k : ℕ}
    (hashes : Fin k → Fin U → ℕ) {B : CountBF L} {S : Finset (Fin U)}
    {ops : List (Cslib.DataStructure.ApproximateMembership.Op U)}
    (hinv : ∀ a : L.Addr, B.readCounter a = activeLoad L hashes S a)
    (hS : #S ≤ n) (hv : Cslib.DataStructure.ApproximateMembership.ValidOpSeqFrom n S ops)
    (hcap : n * k ≤ L.counterCap) :
    ∀ a : L.Addr,
      (runFilterFrom hashes B ops).readCounter a =
        activeLoad L hashes (Cslib.DataStructure.ApproximateMembership.activeSetFrom S ops) a := by
  induction ops generalizing B S with
  | nil =>
    intro a
    exact hinv a
  | cons o rest ih =>
    rcases hv with ⟨hvo, hvrest⟩
    have hS' : #(Cslib.DataStructure.ApproximateMembership.stepSet S o) ≤ n :=
      Cslib.DataStructure.ApproximateMembership.card_stepSet_le hS hvo
    have hinv' : ∀ a : L.Addr, (stepFilter hashes B o).readCounter a =
        activeLoad L hashes (Cslib.DataStructure.ApproximateMembership.stepSet S o) a := by
      intro a
      cases o with
      | insert u =>
        rcases hvo with ⟨hu, hcard⟩
        unfold stepFilter activeLoad
        rw [CountBF.readCounter_insert, hinv a,
          Cslib.DataStructure.ApproximateMembership.stepSet_insert,
          Finset.sum_insert hu]
        have hle : activeLoad L hashes (insert u S) a ≤ L.counterCap := by
          calc
            activeLoad L hashes (insert u S) a ≤ #(insert u S) * k :=
              activeLoad_le_card_mul L hashes (insert u S) a
            _ ≤ n * k := Nat.mul_le_mul_right k hS'
            _ ≤ L.counterCap := hcap
        unfold activeLoad at hle ⊢
        rw [Finset.sum_insert hu] at hle
        rw [Nat.min_eq_left (by omega), Nat.add_comm]
      | delete u =>
        have hu : u ∈ S := hvo
        unfold stepFilter activeLoad
        rw [CountBF.readCounter_delete, hinv a,
          Cslib.DataStructure.ApproximateMembership.stepSet_delete]
        unfold activeLoad
        have hsum := Finset.add_sum_erase S (fun x ↦ CountBF.hashHits L hashes x a) hu
        omega
      | query u =>
        exact hinv a
    simpa [runFilterFrom, Cslib.DataStructure.ApproximateMembership.activeSetFrom_cons] using
      ih hinv' hS' hvrest

/-- Exact counter invariant starting from the empty filter `CountBF.empty L`. -/
theorem readCounter_runFilter_eq_activeLoad (L : CountBFLayout) {U n k : ℕ}
    (hashes : Fin k → Fin U → ℕ)
    {ops : List (Cslib.DataStructure.ApproximateMembership.Op U)}
    (hv : Cslib.DataStructure.ApproximateMembership.ValidOpSeq n ops)
    (hcap : n * k ≤ L.counterCap) :
    ∀ a : L.Addr,
      (runFilter L hashes ops).readCounter a =
        activeLoad L hashes (Cslib.DataStructure.ApproximateMembership.activeSet ops) a := by
  apply readCounter_runFilterFrom_eq_activeLoad hashes (S := ∅) _ (by simp) hv hcap
  intro a
  simp [activeLoad]

/-- Under the exact active-load invariant, `lookup` returns `true` for `u` iff every hash slot
of `u` is hit by at least one hash of some currently active key `x ∈ S`. -/
theorem lookup_eq_true_iff_of_exact {L : CountBFLayout} {U k : ℕ}
    (hashes : Fin k → Fin U → ℕ) {B : CountBF L} {S : Finset (Fin U)}
    (hinv : ∀ a : L.Addr, B.readCounter a = activeLoad L hashes S a) (u : Fin U) :
    B.lookup hashes u = true ↔
      ∀ r : Fin k, ∃ x ∈ S, ∃ r' : Fin k, L.addr (hashes r' x) = L.addr (hashes r u) := by
  rw [CountBF.lookup_eq_true_iff]
  refine forall_congr' fun r ↦ ?_
  rw [hinv, Nat.one_le_iff_ne_zero]
  unfold activeLoad
  rw [ne_eq, Finset.sum_eq_zero_iff]
  push Not
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [← Nat.pos_iff_ne_zero, CountBF.hashHits_pos_iff]

/-- The transcript produced by `execTranscriptFrom` always matches the operation list. -/
theorem transcriptMatches_execTranscriptFrom {L : CountBFLayout} {U k : ℕ}
    (hashes : Fin k → Fin U → ℕ) (B : CountBF L)
    (ops : List (Cslib.DataStructure.ApproximateMembership.Op U)) :
    Cslib.DataStructure.TranscriptMatches ops (execTranscriptFrom hashes B ops) := by
  induction ops generalizing B with
  | nil => exact Cslib.DataStructure.transcriptMatches_nil_right
  | cons o rest ih =>
    cases o with
    | insert u => exact (Cslib.DataStructure.transcriptMatches_cons _ _ _ _).mpr (ih _)
    | delete u => exact (Cslib.DataStructure.transcriptMatches_cons _ _ _ _).mpr (ih _)
    | query u => exact (Cslib.DataStructure.transcriptMatches_cons _ _ _ _).mpr (ih _)

/-- The transcript produced by `execTranscript` matches `ops`. -/
theorem transcriptMatches_execTranscript (L : CountBFLayout) {U k : ℕ}
    (hashes : Fin k → Fin U → ℕ)
    (ops : List (Cslib.DataStructure.ApproximateMembership.Op U)) :
    Cslib.DataStructure.TranscriptMatches ops (execTranscript L hashes ops) :=
  transcriptMatches_execTranscriptFrom hashes (CountBF.empty L) ops

/-- At any query step `idx`, the transcript entry records the lookup result on the state after
executing the prefix `ops.take idx`. -/
theorem execTranscriptFrom_getElem_query {L : CountBFLayout} {U k : ℕ}
    (hashes : Fin k → Fin U → ℕ) (B : CountBF L)
    (ops : List (Cslib.DataStructure.ApproximateMembership.Op U)) (idx : ℕ) (u : Fin U)
    (hidx : idx < ops.length) (hop : ops[idx]? = some (.query u)) :
    (execTranscriptFrom hashes B ops)[idx]? =
      some ⟨.query u, (runFilterFrom hashes B (ops.take idx)).lookup hashes u⟩ := by
  induction ops generalizing B idx with
  | nil => cases hidx
  | cons o rest ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hop
      subst hop
      simp [execTranscriptFrom, runFilterFrom]
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hop
      have hidx' : idx' < rest.length := by simpa using hidx
      cases o with
      | insert v =>
        simpa [execTranscriptFrom, runFilterFrom, stepFilter] using
          ih (B.insert hashes v) idx' hidx' hop
      | delete v =>
        simpa [execTranscriptFrom, runFilterFrom, stepFilter] using
          ih (B.delete hashes v) idx' hidx' hop
      | query v =>
        simpa [execTranscriptFrom, runFilterFrom, stepFilter] using
          ih B idx' hidx' hop

/-- Pathwise zero false negatives under dynamic insertions and deletions (`main.tex:186`):
whenever `ValidOpSeq n ops` and `n * k ≤ L.counterCap`, `execTranscript` satisfies
`Cslib.DataStructure.ApproximateMembership.NoFalseNegatives`. -/
theorem noFalseNegatives_execTranscript (L : CountBFLayout) {U n k : ℕ}
    (hashes : Fin k → Fin U → ℕ)
    {ops : List (Cslib.DataStructure.ApproximateMembership.Op U)}
    (hv : Cslib.DataStructure.ApproximateMembership.ValidOpSeq n ops)
    (hcap : n * k ≤ L.counterCap) :
    Cslib.DataStructure.ApproximateMembership.NoFalseNegatives ops
      (execTranscript L hashes ops) := by
  intro idx hidx u hop hu
  unfold execTranscript
  rw [execTranscriptFrom_getElem_query hashes (CountBF.empty L) ops idx u hidx hop]
  congr 2
  have hv_take : Cslib.DataStructure.ApproximateMembership.ValidOpSeq n (ops.take idx) :=
    Cslib.DataStructure.ApproximateMembership.validOpSeqFrom_take hv idx
  have hinv := readCounter_runFilter_eq_activeLoad L hashes hv_take hcap
  unfold runFilter at hinv
  rw [lookup_eq_true_iff_of_exact hashes hinv]
  intro r
  exact ⟨u, hu, r, rfl⟩

/-! ### Probabilistic `ApproximateMembership.spec` satisfaction via CRT bijectivity -/

/-- `L.totalCounters = x * y * η` is strictly positive for every `CountBFLayout`. -/
theorem totalCounters_pos (L : CountBFLayout) : 0 < L.totalCounters :=
  Nat.mul_pos (Nat.mul_pos L.dimX_pos L.dimY_pos) L.eta_pos

/-- Randomized `countBF` transcript distribution over `k` independent uniform hash functions
into `Fin (x * y * η)`. -/
noncomputable def randomCountBF (L : CountBFLayout) (U k : ℕ)
    (ops : List (Cslib.DataStructure.ApproximateMembership.Op U)) :
    PMF (List (Cslib.DataStructure.ApproximateMembership.Label U)) :=
  have : Nonempty (Fin L.totalCounters) := ⟨⟨0, totalCounters_pos L⟩⟩
  (Cslib.Probability.PMF.uniformOfFintype (Fin k → Fin U → Fin L.totalCounters)).map
    fun h ↦ execTranscript L (fun r u ↦ (h r u).val) ops

/-- Counting lemma: among all hash banks `h : Fin k → Fin U → Fin m`, at most
`(k * #S) ^ k * m ^ (k * (U - 1))` banks cause an absent key `u ∉ S` to collide on all `k`
hashes with `{ h r' x | r' : Fin k, x ∈ S }`. -/
private theorem card_falsePositive_le {U k m : ℕ} (S : Finset (Fin U)) {u : Fin U}
    (hu : u ∉ S) :
    (Finset.univ.filter fun h : Fin k → Fin U → Fin m ↦
      ∀ r : Fin k, ∃ x ∈ S, ∃ r' : Fin k, h r' x = h r u).card * m ^ k ≤
      (k * #S) ^ k * Fintype.card (Fin k → Fin U → Fin m) := by
  classical
  let e : (Fin k → Fin U → Fin m) ≃
      (Fin k → Fin m) × (Fin k → { x : Fin U // x ≠ u } → Fin m) :=
    { toFun := fun h ↦ (fun r ↦ h r u, fun r x ↦ h r x.val)
      invFun := fun p r x ↦ if hx : x = u then p.1 r else p.2 r ⟨x, hx⟩
      left_inv := fun h ↦ by
        funext r x
        by_cases hx : x = u
        · subst hx; simp
        · simp [hx]
      right_inv := fun ⟨f, g⟩ ↦ by
        refine Prod.ext ?_ ?_
        · funext r; simp
        · funext r x; simp [x.property] }
  let occ (g : Fin k → { x : Fin U // x ≠ u } → Fin m) : Finset (Fin m) :=
    (Finset.univ.product S.attach).image fun p ↦
      g p.1 ⟨p.2.val, fun heq ↦ hu (heq ▸ p.2.property)⟩
  have hocc_card : ∀ g, #(occ g) ≤ k * #S := by
    intro g
    calc
      #(occ g) ≤ #(Finset.univ.product S.attach : Finset (Fin k × { x // x ∈ S })) :=
        Finset.card_image_le
      _ = k * #S := by simp
  have hev_iff : ∀ h : Fin k → Fin U → Fin m,
      (∀ r : Fin k, ∃ x ∈ S, ∃ r' : Fin k, h r' x = h r u) ↔
        ∀ r : Fin k, (e h).1 r ∈ occ (e h).2 := by
    intro h
    refine forall_congr' fun r ↦ ?_
    constructor
    · rintro ⟨x, hx, r', hEq⟩
      unfold occ
      refine Finset.mem_image.mpr ⟨(r', ⟨x, hx⟩), ?_, ?_⟩
      · simp
      · simpa [e] using hEq
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨⟨r', ⟨x, hx⟩⟩, _, hEq⟩
      exact ⟨x, hx, r', by simpa [e] using hEq⟩
  let A : Finset ((Fin k → Fin m) × (Fin k → { x : Fin U // x ≠ u } → Fin m)) :=
    Finset.univ.filter fun p ↦ ∀ r : Fin k, p.1 r ∈ occ p.2
  have hcard_eq :
      (Finset.univ.filter fun h : Fin k → Fin U → Fin m ↦
        ∀ r : Fin k, ∃ x ∈ S, ∃ r' : Fin k, h r' x = h r u).card = #A := by
    refine Finset.card_bij (fun h _ ↦ e h) ?_ ?_ ?_
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hev_iff h).mp hh
    · intro h₁ _ h₂ _ heq
      exact e.injective heq
    · intro p hp
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hev_iff, e.apply_symm_apply]
      exact hp
  have hA_le : #A ≤ (k * #S) ^ k * Fintype.card (Fin k → { x : Fin U // x ≠ u } → Fin m) := by
    let fiber (g : Fin k → { x : Fin U // x ≠ u } → Fin m) : Finset (Fin k → Fin m) :=
      Finset.univ.filter fun f ↦ ∀ r : Fin k, f r ∈ occ g
    have hA_eq_sum : #A = ∑ g, #(fiber g) := by
      let emb (g : Fin k → { x : Fin U // x ≠ u } → Fin m) :
          (Fin k → Fin m) ↪ (Fin k → Fin m) × (Fin k → { x : Fin U // x ≠ u } → Fin m) :=
        ⟨fun f ↦ (f, g), fun _ _ h ↦ congrArg Prod.fst h⟩
      have hA_bUnion : A = Finset.univ.biUnion fun g ↦ (fiber g).map (emb g) := by
        ext ⟨f, g⟩
        simp only [A, fiber, emb, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion, Finset.mem_map]
        constructor
        · intro h
          exact ⟨g, f, h, rfl⟩
        · rintro ⟨g', f', h, hEq⟩
          have hf : f' = f := congrArg Prod.fst hEq
          have hg : g' = g := congrArg Prod.snd hEq
          subst hf; subst hg
          exact h
      rw [hA_bUnion, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [Finset.card_map]
      · intro g₁ _ g₂ _ hne
        change Disjoint ((fiber g₁).map (emb g₁)) ((fiber g₂).map (emb g₂))
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp hp₂ with ⟨_, _, hEq⟩
        exact hne (congrArg Prod.snd hEq).symm
    rw [hA_eq_sum]
    have hfiber_le : ∀ g, #(fiber g) ≤ (k * #S) ^ k := by
      intro g
      let ef : { f : Fin k → Fin m // ∀ r : Fin k, f r ∈ occ g } ≃ (Fin k → occ g) :=
        { toFun := fun ⟨f, hf⟩ r ↦ ⟨f r, hf r⟩
          invFun := fun f ↦ ⟨fun r ↦ (f r).val, fun r ↦ (f r).property⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hcard_f : #(fiber g) = (#(occ g)) ^ k := by
        unfold fiber
        rw [← Fintype.card_subtype, Fintype.card_congr ef]
        simp
      rw [hcard_f]
      exact Nat.pow_le_pow_left (hocc_card g) k
    calc
      ∑ g, #(fiber g) ≤ ∑ _g : Fin k → { x : Fin U // x ≠ u } → Fin m, (k * #S) ^ k :=
        Finset.sum_le_sum fun g _ ↦ hfiber_le g
      _ = (k * #S) ^ k * Fintype.card (Fin k → { x : Fin U // x ≠ u } → Fin m) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]
  have htot :
      Fintype.card (Fin k → Fin U → Fin m) =
        m ^ k * Fintype.card (Fin k → { x : Fin U // x ≠ u } → Fin m) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
    simp
  rw [hcard_eq, htot]
  calc
    #A * m ^ k ≤ ((k * #S) ^ k * Fintype.card (Fin k → { x : Fin U // x ≠ u } → Fin m)) * m ^ k :=
      Nat.mul_le_mul_right _ hA_le
    _ = (k * #S) ^ k * (m ^ k * Fintype.card (Fin k → { x : Fin U // x ≠ u } → Fin m)) := by ring

/-- End-to-end `Cslib.DataStructure.ApproximateMembership.spec` satisfaction theorem for
`countBF`: when `x, y` are coprime to `η` (so 3D CRT addressing is bijective) and
`n * k ≤ L.counterCap` (no counter overflow), randomized `countBF` achieves pathwise zero false
negatives and per-query false-positive probability at most `((k * n) / (x * y * η)) ^ k`. -/
theorem randomCountBF_satisfies_spec (L : CountBFLayout) {U n k : ℕ}
    (hcop : Nat.Coprime L.dimX L.eta ∧ Nat.Coprime L.dimY L.eta)
    (hcap : n * k ≤ L.counterCap)
    {ops : List (Cslib.DataStructure.ApproximateMembership.Op U)}
    (hv : Cslib.DataStructure.ApproximateMembership.ValidOpSeq n ops) :
    (Cslib.DataStructure.ApproximateMembership.spec U n
      (((k * n : ℝ≥0∞) / (L.totalCounters : ℝ≥0∞)) ^ k)).Contract ops
      (randomCountBF L U k ops) := by
  classical
  have : Nonempty (Fin L.totalCounters) := ⟨⟨0, totalCounters_pos L⟩⟩
  have hinj : Function.Injective (addr3D L) := ((addr3D_bijective_iff L).mpr hcop).1
  refine ⟨?_, ?_⟩
  · intro tr htr
    unfold randomCountBF at htr
    rw [PMF.mem_support_map_iff] at htr
    rcases htr with ⟨h, _, rfl⟩
    exact ⟨transcriptMatches_execTranscript L _ ops,
           noFalseNegatives_execTranscript L _ hv hcap⟩
  · intro idx hidx u hop hu
    unfold randomCountBF
    rw [PMF.toOuterMeasure_map_apply]
    let S := Cslib.DataStructure.ApproximateMembership.activeSetBefore ops idx
    have hv_take : Cslib.DataStructure.ApproximateMembership.ValidOpSeq n (ops.take idx) :=
      Cslib.DataStructure.ApproximateMembership.validOpSeqFrom_take hv idx
    have hS_le : #S ≤ n :=
      Cslib.DataStructure.ApproximateMembership.card_activeSetBefore_le hv idx
    have hpre :
        (fun h : Fin k → Fin U → Fin L.totalCounters ↦
          execTranscript L (fun r x ↦ (h r x).val) ops) ⁻¹'
          { tr | Cslib.DataStructure.ApproximateMembership.FalsePositiveAt tr idx u } =
        { h : Fin k → Fin U → Fin L.totalCounters |
          ∀ r : Fin k, ∃ x ∈ S, ∃ r' : Fin k, h r' x = h r u } := by
      ext h
      simp only [Set.mem_preimage, Set.mem_ofPred_eq,
        Cslib.DataStructure.ApproximateMembership.FalsePositiveAt, execTranscript]
      rw [execTranscriptFrom_getElem_query _ (CountBF.empty L) ops idx u hidx hop]
      have hinv := readCounter_runFilter_eq_activeLoad L (fun r x ↦ (h r x).val) hv_take hcap
      unfold runFilter at hinv
      have hiff := lookup_eq_true_iff_of_exact (L := L) (fun r x ↦ (h r x).val) hinv u
      constructor
      · intro heq
        have htrue : (runFilterFrom (L := L) (fun r x ↦ (h r x).val) (CountBF.empty L)
            (ops.take idx)).lookup (fun r x ↦ (h r x).val) u = true := by
          have h1 := Option.some.inj heq
          exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2
        intro r
        rcases hiff.mp htrue r with ⟨x, hx, r', haddr⟩
        have haddr' : addr3D L (h r' x) = addr3D L (h r u) := by
          simpa [addr3D_apply] using haddr
        exact ⟨x, hx, r', hinj haddr'⟩
      · intro hcol
        have htrue : (runFilterFrom (L := L) (fun r x ↦ (h r x).val) (CountBF.empty L)
            (ops.take idx)).lookup (fun r x ↦ (h r x).val) u = true := by
          rw [hiff]
          intro r
          rcases hcol r with ⟨x, hx, r', hEq⟩
          exact ⟨x, hx, r', by simpa [addr3D_apply] using congrArg (addr3D L) hEq⟩
        simp only [htrue]
    rw [hpre, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
    simp only [Set.mem_ofPred_eq]
    have hcount := card_falsePositive_le (U := U) (k := k) (m := L.totalCounters) S hu
    have hkn : (k * #S) ^ k ≤ (k * n) ^ k :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left k hS_le) k
    have hcount' :
        (Finset.univ.filter fun h : Fin k → Fin U → Fin L.totalCounters ↦
          ∀ r : Fin k, ∃ x ∈ S, ∃ r' : Fin k, h r' x = h r u).card * L.totalCounters ^ k ≤
          (k * n) ^ k * Fintype.card (Fin k → Fin U → Fin L.totalCounters) :=
      hcount.trans (Nat.mul_le_mul_right _ hkn)
    have htot_ne0 : (Fintype.card (Fin k → Fin U → Fin L.totalCounters) : ℝ≥0∞) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
    have htot_ne_top : (Fintype.card (Fin k → Fin U → Fin L.totalCounters) : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.natCast_ne_top _
    have hm_ne0 : ((L.totalCounters : ℝ≥0∞) ^ k) ≠ 0 := by
      exact pow_ne_zero k (Nat.cast_ne_zero.mpr (ne_of_gt (totalCounters_pos L)))
    have hm_ne_top : ((L.totalCounters : ℝ≥0∞) ^ k) ≠ ⊤ :=
      ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
    have hcast :
        (((Finset.univ.filter fun h : Fin k → Fin U → Fin L.totalCounters ↦
            ∀ r : Fin k, ∃ x ∈ S, ∃ r' : Fin k, h r' x = h r u).card : ℝ≥0∞) *
          (L.totalCounters : ℝ≥0∞) ^ k) ≤
        ((k * n : ℝ≥0∞) ^ k) * (Fintype.card (Fin k → Fin U → Fin L.totalCounters) : ℝ≥0∞) := by
      exact_mod_cast hcount'
    have hdiv_pow :
        ((k * n : ℝ≥0∞) / (L.totalCounters : ℝ≥0∞)) ^ k =
          (k * n : ℝ≥0∞) ^ k / (L.totalCounters : ℝ≥0∞) ^ k := by
      rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv]
    rw [hdiv_pow]
    have hdiv1 :
        ((Finset.univ.filter fun h : Fin k → Fin U → Fin L.totalCounters ↦
            ∀ r : Fin k, ∃ x ∈ S, ∃ r' : Fin k, h r' x = h r u).card : ℝ≥0∞) *
          (Fintype.card (Fin k → Fin U → Fin L.totalCounters) : ℝ≥0∞)⁻¹ =
        ((Finset.univ.filter fun h : Fin k → Fin U → Fin L.totalCounters ↦
            ∀ r : Fin k, ∃ x ∈ S, ∃ r' : Fin k, h r' x = h r u).card : ℝ≥0∞) /
          (Fintype.card (Fin k → Fin U → Fin L.totalCounters) : ℝ≥0∞) :=
      rfl
    rw [hdiv1, ENNReal.div_le_iff htot_ne0 htot_ne_top]
    calc
      ((Finset.univ.filter fun h : Fin k → Fin U → Fin L.totalCounters ↦
          ∀ r : Fin k, ∃ x ∈ S, ∃ r' : Fin k, h r' x = h r u).card : ℝ≥0∞) ≤
        (((k * n : ℝ≥0∞) ^ k) * (Fintype.card (Fin k → Fin U → Fin L.totalCounters) : ℝ≥0∞)) /
          ((L.totalCounters : ℝ≥0∞) ^ k) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hm_ne0) (Or.inl hm_ne_top)).mpr hcast
      _ = (k * n : ℝ≥0∞) ^ k / (L.totalCounters : ℝ≥0∞) ^ k *
          (Fintype.card (Fin k → Fin U → Fin L.totalCounters) : ℝ≥0∞) := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
        ring

/-! ### Frequency count / Count-Min Sketch mode (Section 4.2, Eq. `(1)`, `main.tex:1033-1038`) -/

/-- Cumulative hash hits placed on counter `a` by a stream `s : List K`. -/
def streamLoad (L : CountBFLayout) {K : Type*} {k : ℕ} (hashes : Fin k → K → ℕ)
    (s : List K) (a : L.Addr) : ℕ :=
  (s.map fun x ↦ CountBF.hashHits L hashes x a).sum

/-- Exact counter invariant for stream insertion when no counter overflows. -/
theorem readCounter_insertAll_eq_streamLoad {L : CountBFLayout} {K : Type*} {k : ℕ}
    (hashes : Fin k → K → ℕ) (B : CountBF L) (s : List K) (a : L.Addr)
    (hno : B.readCounter a + streamLoad L hashes s a ≤ L.counterCap) :
    (insertAll hashes B s).readCounter a = B.readCounter a + streamLoad L hashes s a := by
  unfold insertAll streamLoad at *
  induction s generalizing B with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at hno ⊢
    rw [List.foldl_cons]
    have hstep : (B.insert hashes x).readCounter a =
        B.readCounter a + CountBF.hashHits L hashes x a := by
      rw [CountBF.readCounter_insert]
      exact Nat.min_eq_left (by omega)
    rw [ih (B.insert hashes x) (by omega), hstep, Nat.add_assoc]

/-- Stream load on any counter is bounded by `s.length * k`. -/
theorem streamLoad_le_length_mul (L : CountBFLayout) {K : Type*} {k : ℕ}
    (hashes : Fin k → K → ℕ) (s : List K) (a : L.Addr) :
    streamLoad L hashes s a ≤ s.length * k := by
  unfold streamLoad
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx := CountBF.hashHits_le (L := L) hashes x a
    omega

/-- Unit-weight `Cslib.DataStructure.CountMin.frequency` equals `List.count`. -/
theorem countMin_frequency_unit_eq_count {K : Type*} [DecidableEq K] (s : List K) (key : K) :
    Cslib.DataStructure.CountMin.frequency (s.map fun x ↦ (x, 1)) key = s.count key := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, Cslib.DataStructure.CountMin.frequency_cons, ih]
    by_cases hx : x = key
    · subst hx
      rw [List.count_cons_self]
      simp [Nat.add_comm]
    · rw [List.count_cons_of_ne hx]
      simp [hx]

/-- Equation `(1)` (`main.tex:1035-1037`) no-underestimation guarantee: in the no-overflow regime,
`countBF`'s frequency estimate `min_{i=1..k} C_i` is at least the true stream frequency
`Cslib.DataStructure.CountMin.frequency`. -/
theorem countMin_frequency_le_frequencyCount {L : CountBFLayout} {K : Type*} [DecidableEq K]
    {k : ℕ} [NeZero k] (hashes : Fin k → K → ℕ) (s : List K) (key : K)
    (hno : ∀ a : L.Addr, streamLoad L hashes s a ≤ L.counterCap) :
    Cslib.DataStructure.CountMin.frequency (s.map fun x ↦ (x, 1)) key ≤
      (insertAll hashes (CountBF.empty L) s).frequencyCount hashes key := by
  rw [CountBF.le_frequencyCount_iff]
  intro r
  have hcnt := readCounter_insertAll_eq_streamLoad hashes (CountBF.empty L) s
    (L.addr (hashes r key)) (by simpa using hno _)
  rw [hcnt, CountBF.readCounter_empty, Nat.zero_add, countMin_frequency_unit_eq_count]
  clear hcnt hno
  unfold streamLoad
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases hx : x = key
    · subst hx
      rw [List.count_cons_self]
      have hhit := CountBF.one_le_hashHits_of_eq (L := L) hashes x r
      omega
    · rw [List.count_cons_of_ne hx]
      omega

/-- Exact frequency recovery under Equation `(1)` (`main.tex:1035-1037`): if at least one hash
index `r` maps `key` to an isolated counter (no other item in `s` collides there, and `key`'s
other hashes do not collide with `r`), then `frequencyCount` recovers the exact true frequency. -/
theorem frequencyCount_eq_countMin_frequency_of_isolated {L : CountBFLayout} {K : Type*}
    [DecidableEq K] {k : ℕ} [NeZero k] (hashes : Fin k → K → ℕ) (s : List K) (key : K)
    (hno : ∀ a : L.Addr, streamLoad L hashes s a ≤ L.counterCap)
    (r : Fin k)
    (hself : CountBF.hashHits L hashes key (L.addr (hashes r key)) = 1)
    (hother : ∀ x ∈ s, x ≠ key → CountBF.hashHits L hashes x (L.addr (hashes r key)) = 0) :
    (insertAll hashes (CountBF.empty L) s).frequencyCount hashes key =
      Cslib.DataStructure.CountMin.frequency (s.map fun x ↦ (x, 1)) key := by
  apply le_antisymm _ (countMin_frequency_le_frequencyCount hashes s key hno)
  refine le_trans (CountBF.frequencyCount_le_readCounter hashes _ key r) ?_
  have hcnt := readCounter_insertAll_eq_streamLoad hashes (CountBF.empty L) s
    (L.addr (hashes r key)) (by simpa using hno _)
  rw [hcnt, CountBF.readCounter_empty, Nat.zero_add, countMin_frequency_unit_eq_count]
  clear hcnt hno
  unfold streamLoad
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have ih' := ih (fun y hy hne ↦ hother y (List.mem_cons_of_mem x hy) hne)
    by_cases hx : x = key
    · subst hx
      rw [List.count_cons_self, hself]
      omega
    · rw [List.count_cons_of_ne hx, hother x List.mem_cons_self hx]
      omega

/-! ### Compositional `O(k)` operation complexity (`main.tex:1052`) via `Cslib.DataStructure` -/

/-- Primitive single-counter operations corresponding to Algorithms 2, 4, and 6. -/
inductive SingleCounterOp : Type where
  /-- Algorithm 2: increment counter addressed by hash `h`. -/
  | increment (h : ℕ) : SingleCounterOp
  /-- Algorithm 4: test whether counter addressed by hash `h` is at least `1`. -/
  | test (h : ℕ) : SingleCounterOp
  /-- Repaired Algorithm 6: decrement counter addressed by hash `h`. -/
  | decrement (h : ℕ) : SingleCounterOp
  deriving DecidableEq, Repr

/-- Return type of each single-counter operation. -/
@[expose] def SingleCounterResult : SingleCounterOp → Type
  | .increment _ => PUnit
  | .test _ => Bool
  | .decrement _ => PUnit

/-- Deterministic step function for the lower single-counter interface. -/
@[expose] def singleCounterStep (L : CountBFLayout) (B : CountBF L) :
    (o : SingleCounterOp) → CountBF L × SingleCounterResult o
  | .increment h => (B.increment h, ())
  | .test h => (B, B.test h)
  | .decrement h => (B.decrement h, ())

/-- Lower `Cslib.DataStructure.StateTransitionSpec` exposing single-counter cell operations. -/
abbrev singleCounterSpec (L : CountBFLayout) :
    Cslib.DataStructure.StateTransitionSpec :=
  Cslib.DataStructure.StateTransitionSpec.ofFn (singleCounterStep L)

/-- High-level `countBF` operations corresponding to Algorithms 1, 3, and 5. -/
inductive CountBFOp (K : Type) : Type where
  /-- Algorithm 1: insert key `key`. -/
  | insert (key : K) : CountBFOp K
  /-- Algorithm 3: membership lookup for `key`. -/
  | lookup (key : K) : CountBFOp K
  /-- Algorithm 5: delete key `key`. -/
  | delete (key : K) : CountBFOp K
  deriving DecidableEq, Repr

/-- Return type of each high-level `countBF` operation. -/
@[expose] def CountBFResult {K : Type} : CountBFOp K → Type
  | .insert _ => PUnit
  | .lookup _ => Bool
  | .delete _ => PUnit

/-- Deterministic step function for the upper `countBF` interface. -/
@[expose] def countBFStep (L : CountBFLayout) {K : Type} {k : ℕ}
    (hashes : Fin k → K → ℕ) (B : CountBF L) :
    (o : CountBFOp K) → CountBF L × CountBFResult o
  | .insert key => (B.insert hashes key, ())
  | .lookup key => (B, B.lookup hashes key)
  | .delete key => (B.delete hashes key, ())

/-- Upper `Cslib.DataStructure.StateTransitionSpec` for `countBF`. -/
abbrev countBFSpec (L : CountBFLayout) {K : Type} {k : ℕ}
    (hashes : Fin k → K → ℕ) : Cslib.DataStructure.StateTransitionSpec :=
  Cslib.DataStructure.StateTransitionSpec.ofFn (countBFStep L hashes)

/-- Loop client implementing Algorithm 1 (`Insertion`) over `singleCounterSpec L`. -/
private def insertLoopClient (L : CountBFLayout) {K : Type} {k : ℕ}
    (hashes : Fin k → K → ℕ) (key : K) :
    List (Fin k) → (singleCounterSpec L).Client PUnit
  | [] => .pure ()
  | r :: rs => .liftBind (.increment (hashes r key)) fun _ ↦ insertLoopClient L hashes key rs

/-- Loop client implementing Algorithm 3 (`Lookup`) over `singleCounterSpec L`. -/
private def lookupLoopClient (L : CountBFLayout) {K : Type} {k : ℕ}
    (hashes : Fin k → K → ℕ) (key : K) :
    List (Fin k) → Bool → (singleCounterSpec L).Client Bool
  | [], flag => .pure flag
  | r :: rs, flag =>
    .liftBind (.test (hashes r key)) fun b ↦ lookupLoopClient L hashes key rs (flag && b)

/-- Loop client implementing Algorithm 5 (`Delete`) over `singleCounterSpec L`. -/
private def deleteLoopClient (L : CountBFLayout) {K : Type} {k : ℕ}
    (hashes : Fin k → K → ℕ) (key : K) :
    List (Fin k) → (singleCounterSpec L).Client PUnit
  | [] => .pure ()
  | r :: rs => .liftBind (.decrement (hashes r key)) fun _ ↦ deleteLoopClient L hashes key rs

/-- Method bodies realizing Algorithms 1, 3, and 5 via `k` calls to Algorithms 2, 4, and 6. -/
def countBFMethods (L : CountBFLayout) {K : Type} {k : ℕ} (hashes : Fin k → K → ℕ) :
    Cslib.DataStructure.Methods (countBFSpec L hashes) (singleCounterSpec L)
  | .insert key => insertLoopClient L hashes key (List.finRange k)
  | .lookup key => lookupLoopClient L hashes key (List.finRange k) true
  | .delete key => deleteLoopClient L hashes key (List.finRange k)

private theorem insertLoopClient_run (L : CountBFLayout) {K : Type} {k : ℕ}
    (hashes : Fin k → K → ℕ) (key : K) (rs : List (Fin k)) (B : CountBF L) :
    (singleCounterSpec L).clientState B (insertLoopClient L hashes key rs) =
      rs.foldl (fun acc r ↦ acc.increment (hashes r key)) B ∧
    ((singleCounterSpec L).clientHistory B (insertLoopClient L hashes key rs)).length =
      rs.length := by
  induction rs generalizing B with
  | nil => exact ⟨rfl, rfl⟩
  | cons r rs ih =>
    have hstep := ih (B.increment (hashes r key))
    exact ⟨hstep.1, congrArg (· + 1) hstep.2⟩

private theorem lookupLoopClient_run (L : CountBFLayout) {K : Type} {k : ℕ}
    (hashes : Fin k → K → ℕ) (key : K) (rs : List (Fin k)) (flag : Bool) (B : CountBF L) :
    (singleCounterSpec L).clientResult B (lookupLoopClient L hashes key rs flag) =
      rs.foldl (fun acc r ↦ acc && B.test (hashes r key)) flag ∧
    (singleCounterSpec L).clientState B (lookupLoopClient L hashes key rs flag) = B ∧
    ((singleCounterSpec L).clientHistory B (lookupLoopClient L hashes key rs flag)).length =
      rs.length := by
  induction rs generalizing flag with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons r rs ih =>
    have hstep := ih (flag && B.test (hashes r key))
    exact ⟨hstep.1, hstep.2.1, congrArg (· + 1) hstep.2.2⟩

private theorem deleteLoopClient_run (L : CountBFLayout) {K : Type} {k : ℕ}
    (hashes : Fin k → K → ℕ) (key : K) (rs : List (Fin k)) (B : CountBF L) :
    (singleCounterSpec L).clientState B (deleteLoopClient L hashes key rs) =
      rs.foldl (fun acc r ↦ acc.decrement (hashes r key)) B ∧
    ((singleCounterSpec L).clientHistory B (deleteLoopClient L hashes key rs)).length =
      rs.length := by
  induction rs generalizing B with
  | nil => exact ⟨rfl, rfl⟩
  | cons r rs ih =>
    have hstep := ih (B.decrement (hashes r key))
    exact ⟨hstep.1, congrArg (· + 1) hstep.2⟩

/-- Every `countBF` operation (`insert`, `lookup`, `delete`) issues exactly `k` single-counter
primitive calls. -/
theorem countBFMethods_history_length (L : CountBFLayout) {K : Type} {k : ℕ}
    (hashes : Fin k → K → ℕ) (B : CountBF L) (o : CountBFOp K) :
    ((singleCounterSpec L).clientHistory B (countBFMethods L hashes o)).length = k := by
  cases o with
  | insert key =>
    unfold countBFMethods
    exact (insertLoopClient_run L hashes key (List.finRange k) B).2.trans List.length_finRange
  | lookup key =>
    unfold countBFMethods
    exact (lookupLoopClient_run L hashes key (List.finRange k) true B).2.2.trans
      List.length_finRange
  | delete key =>
    unfold countBFMethods
    exact (deleteLoopClient_run L hashes key (List.finRange k) B).2.trans List.length_finRange

/-- Compositional semantic `Cslib.DataStructure.Module` verifying Algorithms 1, 3, and 5 over
the single-counter primitives of Algorithms 2, 4, and 6. -/
def countBFModule (L : CountBFLayout) {K : Type} {k : ℕ} (hashes : Fin k → K → ℕ) :
    Cslib.DataStructure.Module (countBFSpec L hashes) (singleCounterSpec L) :=
  Cslib.DataStructure.Module.ofFn (countBFMethods L hashes) Eq
    (fun _ _ _ ↦ by
      have : ∀ (s : CountBF L) (os : List SingleCounterOp),
          (singleCounterSpec L).ValidHistory s os := by
        intro s os
        induction os generalizing s with
        | nil => trivial
        | cons o os ih => exact ⟨trivial, ih _⟩
      exact this _ _)
    (fun {s _} o hr _ ↦ by
      subst hr
      cases o with
      | insert key =>
        refine ⟨rfl, ?_⟩
        change _ = (singleCounterSpec L).clientState s (insertLoopClient L hashes key _)
        rw [(insertLoopClient_run L hashes key (List.finRange k) s).1]
        exact CountBF.insert_eq_foldl_increment hashes s key
      | lookup key =>
        have h := lookupLoopClient_run L hashes key (List.finRange k) true s
        refine ⟨?_, h.2.1.symm⟩
        change (singleCounterSpec L).clientResult s (lookupLoopClient L hashes key _ true) = _
        rw [h.1]
        exact (CountBF.lookup_eq_foldl_test hashes s key).symm
      | delete key =>
        refine ⟨rfl, ?_⟩
        change _ = (singleCounterSpec L).clientState s (deleteLoopClient L hashes key _)
        rw [(deleteLoopClient_run L hashes key (List.finRange k) s).1]
        exact CountBF.delete_eq_foldl_decrement hashes s key)

/-- Formal `O(k)` per-operation time complexity (`main.tex:1052`): given any backend
implementation `R` of `singleCounterSpec L` whose single-counter operations cost at most `c₀`,
the realized `countBF` implementation has worst-case cost at most `k * c₀` per `insert`,
`lookup`, or `delete`. -/
theorem countBFModule_bound (L : CountBFLayout) {K : Type} {k c₀ : ℕ}
    (hashes : Fin k → K → ℕ) {C τ : Type}
    {exec : Cslib.DataStructure.Execution (singleCounterSpec L) C τ}
    (R : Cslib.DataStructure.StateTransitionImpl (singleCounterSpec L) exec)
    {weight : τ → ℕ}
    (hR : Cslib.DataStructure.Bound R weight (fun _ _ ↦ c₀)) :
    Cslib.DataStructure.Bound ((countBFModule L hashes).realize R)
      (Cslib.DataStructure.total weight) (fun _ _ ↦ k * c₀) := by
  refine (countBFModule L hashes).bound R hR (fun _ _ ↦ k * c₀) ?_
  intro s e o _ _
  rw [Cslib.DataStructure.StateTransitionSpec.totalCost_const]
  exact Nat.mul_le_mul_right c₀ (le_of_eq (countBFMethods_history_length L hashes e o))

/-- Total `O(T * k)` client cost bound: any adaptive client performing `T` `countBF` operations
over an `O(1)`-per-cell backend executes with total cost at most `T * (k * c₀)`. -/
theorem countBFModule_client_cost_le (L : CountBFLayout) {K α : Type} {k c₀ : ℕ}
    (hashes : Fin k → K → ℕ) {C τ : Type}
    {exec : Cslib.DataStructure.Execution (singleCounterSpec L) C τ}
    (R : Cslib.DataStructure.StateTransitionImpl (singleCounterSpec L) exec)
    {weight : τ → ℕ}
    (hR : Cslib.DataStructure.Bound R weight (fun _ _ ↦ c₀))
    {p : (countBFSpec L hashes).Client α} {B : CountBF L} {c c' : C} {a : α}
    {traces : List (List τ)}
    (hr : ((countBFModule L hashes).realize R).rep B c)
    (he : Cslib.DataStructure.Executes
      (fun x o res y ts ↦
        Cslib.DataStructure.Executes exec ((countBFModule L hashes).methods o) x res y ts)
      p c a c' traces) :
    Cslib.DataStructure.total (Cslib.DataStructure.total weight) traces ≤
      ((countBFSpec L hashes).clientHistory B p).length * (k * c₀) := by
  have hv : (countBFSpec L hashes).ValidHistory B ((countBFSpec L hashes).clientHistory B p) := by
    have : ∀ (s : CountBF L) (os : List (CountBFOp K)),
        (countBFSpec L hashes).ValidHistory s os := by
      intro s os
      induction os generalizing s with
      | nil => trivial
      | cons o os ih => exact ⟨trivial, ih _⟩
    exact this _ _
  exact Cslib.DataStructure.Bound.client_const (countBFModule_bound L hashes R hR) hr hv he

end Papers.arxiv_2106_04364
