module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Albers, G. Wessel van der Heijden,
   "Scheduling to Maximize Weighted Throughput with an Active-Time Budget", arXiv:2608.29418,
   https://arxiv.org/abs/2608.29418. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29418.LaminarCorrect
import Mathlib.Tactic.Linarith

/-!
# Section 4: Table-Capped Laminar DP & Cap-Equivalence (Theorem 4)

Defines the table-capped Section 4 laminar dynamic program (`boundedAllocListsCapped`,
`mergeProfileTableCapped`, `combineProfileTablesCapped`, `stepLaminarJobCapped`,
`processLaminarNodeCapped`, `laminarNodeTablesCapped`, `laminarRootTableCapped`,
`laminarDPCapped`), proves uniform entry-size/value bounds for polynomial-time encoding analysis,
and proves exact agreement `laminarDPCapped_eq_of_ge` with `laminarDP` above the stars-and-bars
profile cap.

## Main definitions

* `boundedAllocPartialsCapped`, `boundedAllocListsCapped`: capped allocation-vector enumeration.
* `mergeProfileTableCapped`, `combineProfileTablesCapped`, `stepLaminarJobCapped`,
  `processLaminarNodeCapped`, `laminarNodeTablesCapped`, `laminarRootTableCapped`,
  `laminarDPCapped`: capped bottom-up laminar DP.

## Main results

* `boundedAllocListsCapped_eq_of_le`, `boundedAllocListsCapped_bounds`: exactness and entry bounds.
* `mergeProfileTableCapped_spec`, `mergeProfileTableCapped_eq_of_le`: length/subset and exactness.
* `processLaminarNodeCapped_bounds`: uniform length, profile, and value bounds on all inputs.
* `laminarDPCapped_eq_of_ge`: exact agreement with `laminarDP` above the stars-and-bars cap.
-/

public section

namespace Papers.arxiv_2608_29418

open Finset
open scoped List

/-! ### Capped allocation-vector enumeration -/

/-- Partial allocation vectors `(a, a.sum)` with `a[i] ≤ caps[i]` and `a.sum ≤ target`, capped to
length `cap` at each step. -/
def boundedAllocPartialsCapped (cap target : ℕ) (caps : List ℕ) : List (List ℕ × ℕ) :=
  caps.reverse.foldl (fun acc c ↦
    ((List.range (min c target + 1)).flatMap fun a ↦
      (acc.filter fun p ↦ decide (p.2 + a ≤ target)).map fun p ↦
        (a :: p.1, p.2 + a)).take cap)
    ([([], 0)].take cap)

/-- Equation lemma for `boundedAllocPartialsCapped`. -/
theorem boundedAllocPartialsCapped_eq (cap target : ℕ) (caps : List ℕ) :
    boundedAllocPartialsCapped cap target caps =
      caps.reverse.foldl (fun acc c ↦
        ((List.range (min c target + 1)).flatMap fun a ↦
          (acc.filter fun p ↦ decide (p.2 + a ≤ target)).map fun p ↦
            (a :: p.1, p.2 + a)).take cap)
        ([([], 0)].take cap) := by
  unfold boundedAllocPartialsCapped; rfl

/-- Capped enumeration of allocation vectors `a` with `a[i] ≤ caps[i]` and `a.sum = target`. -/
def boundedAllocListsCapped (cap : ℕ) (caps : List ℕ) (target : ℕ) : List (List ℕ) :=
  ((boundedAllocPartialsCapped cap target caps).filter fun p ↦ decide (p.2 = target)).map Prod.fst

/-- Equation lemma for `boundedAllocListsCapped`. -/
theorem boundedAllocListsCapped_eq (cap : ℕ) (caps : List ℕ) (target : ℕ) :
    boundedAllocListsCapped cap caps target =
      ((boundedAllocPartialsCapped cap target caps).filter fun p ↦
        decide (p.2 = target)).map Prod.fst := by
  unfold boundedAllocListsCapped; rfl

/-- Every vector `a ∈ boundedAllocListsCapped cap caps target` has length `caps.length` and
componentwise `a.getD i 0 ≤ caps.getD i 0`. -/
theorem boundedAllocListsCapped_bounds {cap target : ℕ} {caps : List ℕ} {a : List ℕ}
    (ha : a ∈ boundedAllocListsCapped cap caps target) :
    a.length = caps.length ∧ ∀ i < caps.length, a.getD i 0 ≤ caps.getD i 0 := by
  have hpart : ∀ (cs : List ℕ) (p : List ℕ × ℕ), p ∈ boundedAllocPartialsCapped cap target cs →
      p.1.length = cs.length ∧ ∀ i < cs.length, p.1.getD i 0 ≤ cs.getD i 0 := by
    intro cs
    induction cs with
    | nil =>
      intro p hp
      unfold boundedAllocPartialsCapped at hp
      simp only [List.reverse_nil, List.foldl_nil] at hp
      have hm := List.mem_of_mem_take hp
      rw [List.mem_singleton] at hm; subst hm
      exact ⟨rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    | cons c cs ih =>
      intro p hp
      unfold boundedAllocPartialsCapped at hp
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil] at hp
      have hm := List.mem_of_mem_take hp
      obtain ⟨x, hx, hmap⟩ := List.mem_flatMap.mp hm
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmap
      obtain ⟨hq_mem, _⟩ := List.mem_filter.mp hq
      obtain ⟨hq_len, hq_le⟩ := ih q hq_mem
      have hx_le : x ≤ c := (Nat.lt_succ_iff.mp (List.mem_range.mp hx)).trans (Nat.min_le_left _ _)
      refine ⟨by simp [hq_len], fun i hi ↦ ?_⟩
      cases i with
      | zero => simpa using hx_le
      | succ i' => simpa using hq_le i' (by simpa using hi)
  rw [boundedAllocListsCapped_eq] at ha
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  exact hpart caps p (List.mem_filter.mp hp).1

/-- Uncapped partial allocation vectors used purely for the cap-equivalence proof. -/
private def boundedAllocPartials (target : ℕ) (caps : List ℕ) : List (List ℕ × ℕ) :=
  caps.reverse.foldl (fun acc c ↦
    (List.range (min c target + 1)).flatMap fun a ↦
      (acc.filter fun p ↦ decide (p.2 + a ≤ target)).map fun p ↦ (a :: p.1, p.2 + a))
    [([], 0)]

private lemma boundedAllocPartials_nil (target : ℕ) :
    boundedAllocPartials target [] = [([], 0)] := rfl

private lemma boundedAllocPartials_cons (target c : ℕ) (cs : List ℕ) :
    boundedAllocPartials target (c :: cs) =
      (List.range (min c target + 1)).flatMap fun a ↦
        ((boundedAllocPartials target cs).filter fun p ↦ decide (p.2 + a ≤ target)).map fun p ↦
          (a :: p.1, p.2 + a) := by
  unfold boundedAllocPartials
  simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]

private lemma length_boundedAllocPartials_le (target : ℕ) (caps : List ℕ) :
    (boundedAllocPartials target caps).length ≤ (target + 1) ^ caps.length := by
  induction caps with
  | nil => simp [boundedAllocPartials_nil]
  | cons c cs ih =>
    rw [boundedAllocPartials_cons, List.length_flatMap, List.length_cons, pow_succ']
    have hle : ((List.range (min c target + 1)).map fun a ↦
        (((boundedAllocPartials target cs).filter fun p ↦
          decide (p.2 + a ≤ target)).map fun p ↦ (a :: p.1, p.2 + a)).length).sum ≤
        ((List.range (min c target + 1)).map fun _ ↦ (target + 1) ^ cs.length).sum := by
      refine List.sum_le_sum fun a _ ↦ ?_
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans ih
    have hconst : ((List.range (min c target + 1)).map fun _ ↦ (target + 1) ^ cs.length).sum =
        (min c target + 1) * (target + 1) ^ cs.length := by
      rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
    exact (hle.trans_eq hconst).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.min_le_right c target) 1))

private lemma boundedAllocPartialsCapped_eq_uncapped {cap target : ℕ} {caps : List ℕ}
    (hcap1 : 1 ≤ cap) (hcap : (target + 1) ^ caps.length ≤ cap) :
    boundedAllocPartialsCapped cap target caps = boundedAllocPartials target caps := by
  induction caps with
  | nil =>
    unfold boundedAllocPartialsCapped boundedAllocPartials
    simp only [List.reverse_nil, List.foldl_nil]
    exact List.take_of_length_le hcap1
  | cons c cs ih =>
    have hcs_le : (target + 1) ^ cs.length ≤ cap :=
      (Nat.pow_le_pow_right (Nat.succ_pos target) (by simp)).trans hcap
    unfold boundedAllocPartialsCapped
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change ((List.range (min c target + 1)).flatMap fun a ↦
      ((boundedAllocPartialsCapped cap target cs).filter fun p ↦
        decide (p.2 + a ≤ target)).map fun p ↦ (a :: p.1, p.2 + a)).take cap =
      boundedAllocPartials target (c :: cs)
    rw [ih hcs_le, ← boundedAllocPartials_cons]
    exact List.take_of_length_le ((length_boundedAllocPartials_le target (c :: cs)).trans hcap)

private lemma filter_boundedAllocPartials_eq (target : ℕ) (caps : List ℕ) :
    ∀ t ≤ target,
      ((boundedAllocPartials target caps).filter fun p ↦ decide (p.2 = t)).map Prod.fst =
        boundedAllocLists caps t := by
  induction caps with
  | nil =>
    intro t _
    rw [boundedAllocPartials_nil, boundedAllocLists_nil]
    by_cases ht : t = 0
    · subst ht; simp
    · have hne : (0 : ℕ) ≠ t := Ne.symm ht
      simp [ht, hne]
  | cons c cs ih =>
    intro t ht
    rw [boundedAllocPartials_cons, boundedAllocLists_cons]
    rw [List.filter_flatMap, List.map_flatMap]
    have hsplit : List.range (min c target + 1) =
        List.range (min c t + 1) ++
          (List.range (min c target - min c t)).map fun k ↦ min c t + 1 + k := by
      have heq : min c target + 1 = (min c t + 1) + (min c target - min c t) := by omega
      rw [heq, List.range_add]
    rw [hsplit, List.flatMap_append]
    have htail_nil : ((List.range (min c target - min c t)).map fun k ↦ min c t + 1 + k).flatMap
        (fun a ↦ (((boundedAllocPartials target cs).filter fun p ↦
          decide (p.2 + a ≤ target)).map fun p ↦ (a :: p.1, p.2 + a)).filter
            (fun p ↦ decide (p.2 = t)) |>.map Prod.fst) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro a ha
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
      have hklt := List.mem_range.mp hk
      have hgt : t < min c t + 1 + k := by omega
      rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro q hq
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
      simp only [decide_eq_true_eq]
      omega
    rw [htail_nil, List.append_nil]
    refine List.flatMap_congr fun a ha ↦ ?_
    have halt : a ≤ min c t := Nat.lt_succ_iff.mp (List.mem_range.mp ha)
    have hle_t : a ≤ t := halt.trans (Nat.min_le_right _ _)
    rw [List.filter_map, List.map_map, List.filter_filter]
    have hfilt_eq : (boundedAllocPartials target cs).filter (fun p ↦
        (decide (p.2 + a = t) && decide (p.2 + a ≤ target))) =
        (boundedAllocPartials target cs).filter (fun p ↦ decide (p.2 = t - a)) := by
      refine List.filter_congr fun p _ ↦ ?_
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    dsimp only [Function.comp_def]
    rw [hfilt_eq, ← ih (t - a) (by omega), List.map_map]
    rfl

/-- When `1 ≤ cap` and `(target + 1) ^ caps.length ≤ cap`, `boundedAllocListsCapped` agrees
identically with `boundedAllocLists`. -/
theorem boundedAllocListsCapped_eq_of_le {cap target : ℕ} {caps : List ℕ}
    (hcap1 : 1 ≤ cap) (hcap : (target + 1) ^ caps.length ≤ cap) :
    boundedAllocListsCapped cap caps target = boundedAllocLists caps target := by
  rw [boundedAllocListsCapped_eq, boundedAllocPartialsCapped_eq_uncapped hcap1 hcap]
  exact filter_boundedAllocPartials_eq target caps target le_rfl

/-! ### Capped profile tables, node transitions, and overall laminar DP -/

/-- Capped deduplication/max-merge for profile tables. -/
def mergeProfileTableCapped (cap : ℕ) (l : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  l.foldl (fun acc e ↦ (mergeProfileEntry acc e).take cap) []

/-- Equation lemma for `mergeProfileTableCapped`. -/
theorem mergeProfileTableCapped_eq (cap : ℕ) (l : List (List ℕ × ℕ)) :
    mergeProfileTableCapped cap l =
      l.foldl (fun acc e ↦ (mergeProfileEntry acc e).take cap) [] := by
  unfold mergeProfileTableCapped; rfl

/-- Length and subset invariant for `mergeProfileTableCapped`. -/
theorem mergeProfileTableCapped_spec (cap : ℕ) (l : List (List ℕ × ℕ)) :
    (mergeProfileTableCapped cap l).length ≤ cap ∧
    ∀ e ∈ mergeProfileTableCapped cap l, e ∈ l := by
  have haux : ∀ (xs acc : List (List ℕ × ℕ)), acc.length ≤ cap →
      (xs.foldl (fun a e ↦ (mergeProfileEntry a e).take cap) acc).length ≤ cap ∧
      ∀ e ∈ xs.foldl (fun a e ↦ (mergeProfileEntry a e).take cap) acc, e ∈ acc ∨ e ∈ xs := by
    intro xs
    induction xs with
    | nil => intro acc hlen; exact ⟨hlen, fun _ h ↦ Or.inl h⟩
    | cons x rest ih =>
      intro acc _
      obtain ⟨h1, h2⟩ := ih ((mergeProfileEntry acc x).take cap) (List.length_take_le _ _)
      refine ⟨h1, fun e he ↦ ?_⟩
      rcases h2 e he with hm | hr
      · rcases mergeProfileEntry_mem_subset acc x (List.mem_of_mem_take hm) with ha | rfl
        · exact Or.inl ha
        · exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ hr)
  obtain ⟨h1, h2⟩ := haux l [] (Nat.zero_le _)
  exact ⟨h1, fun e he ↦ (h2 e he).resolve_left (by simp)⟩

/-- When the uncapped merged table has length `≤ cap`, `mergeProfileTableCapped` agrees with
`mergeProfileTable`. -/
theorem mergeProfileTableCapped_eq_of_le {cap : ℕ} {l : List (List ℕ × ℕ)}
    (hlen : (mergeProfileTable l).length ≤ cap) :
    mergeProfileTableCapped cap l = mergeProfileTable l := by
  have hmono : ∀ (xs acc : List (List ℕ × ℕ)),
      acc.length ≤ (xs.foldl mergeProfileEntry acc).length := by
    intro xs
    induction xs with
    | nil => intro acc; exact le_rfl
    | cons x rest ih =>
      intro acc
      exact (mergeProfileEntry_length_ge acc x).trans (ih _)
  have haux : ∀ (xs acc : List (List ℕ × ℕ)),
      (xs.foldl mergeProfileEntry acc).length ≤ cap →
      xs.foldl (fun a e ↦ (mergeProfileEntry a e).take cap) acc =
        xs.foldl mergeProfileEntry acc := by
    intro xs
    induction xs with
    | nil => intro acc _; rfl
    | cons x rest ih =>
      intro acc hle
      simp only [List.foldl_cons]
      have hstep_le : (mergeProfileEntry acc x).length ≤ cap :=
        (hmono rest (mergeProfileEntry acc x)).trans hle
      rw [List.take_of_length_le hstep_le]
      exact ih (mergeProfileEntry acc x) hle
  rw [mergeProfileTableCapped_eq, mergeProfileTable_eq]
  exact haux l [] (by rwa [← mergeProfileTable_eq])

/-- Capped subtree table combination. -/
def combineProfileTablesCapped (K cap : ℕ) (t₁ t₂ : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  mergeProfileTableCapped cap (t₁.flatMap fun e₁ ↦
    (t₂.filter fun e₂ ↦ decide (e₁.1.sum + e₂.1.sum ≤ K)).map fun e₂ ↦
      (addProfiles e₁.1 e₂.1, e₁.2 + e₂.2))

/-- Equation lemma for `combineProfileTablesCapped`. -/
theorem combineProfileTablesCapped_eq (K cap : ℕ) (t₁ t₂ : List (List ℕ × ℕ)) :
    combineProfileTablesCapped K cap t₁ t₂ =
      mergeProfileTableCapped cap (t₁.flatMap fun e₁ ↦
        (t₂.filter fun e₂ ↦ decide (e₁.1.sum + e₂.1.sum ≤ K)).map fun e₂ ↦
          (addProfiles e₁.1 e₂.1, e₁.2 + e₂.2)) := by
  unfold combineProfileTablesCapped; rfl

/-- Capped single-job DP transition (`min cap j.processingTime` stays unary). -/
def stepLaminarJobCapped (cap : ℕ) (j : Job) (tbl : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  let accept := tbl.flatMap fun e ↦
    (boundedAllocListsCapped cap e.1.tail (min cap j.processingTime)).map fun a ↦
      (applyAlloc e.1 a, e.2 + j.weight)
  mergeProfileTableCapped cap (tbl ++ accept)

/-- Equation lemma for `stepLaminarJobCapped`. -/
theorem stepLaminarJobCapped_eq (cap : ℕ) (j : Job) (tbl : List (List ℕ × ℕ)) :
    stepLaminarJobCapped cap j tbl =
      mergeProfileTableCapped cap (tbl ++ tbl.flatMap fun e ↦
        (boundedAllocListsCapped cap e.1.tail (min cap j.processingTime)).map fun a ↦
          (applyAlloc e.1 a, e.2 + j.weight)) := by
  unfold stepLaminarJobCapped; rfl

/-- Capped node DP computation for node `u`. -/
def processLaminarNodeCapped (jobs : List Job) (W : List (ℤ × ℤ)) (K m cap : ℕ)
    (tables : List (List (List ℕ × ℕ))) (u : ℕ) : List (List ℕ × ℕ) :=
  let initTbl :=
    ((List.range (min K (privateCap W u) + 1)).map fun a ↦ (emptySlotProfile m a, 0)).take cap
  let combined := (childrenOf W u).foldl
    (fun acc v ↦ combineProfileTablesCapped K cap acc (tables.getD v [])) initTbl
  let nodeJobs := jobs.filter fun j ↦
    decide (j.processingTime ≤ K) && decide ((j.release, j.deadline) = W.getD u (0, 0))
  nodeJobs.foldl (fun acc j ↦ stepLaminarJobCapped cap j acc) combined

/-- Equation lemma for `processLaminarNodeCapped`. -/
theorem processLaminarNodeCapped_eq (jobs : List Job) (W : List (ℤ × ℤ)) (K m cap : ℕ)
    (tables : List (List (List ℕ × ℕ))) (u : ℕ) :
    processLaminarNodeCapped jobs W K m cap tables u =
      let initTbl :=
        ((List.range (min K (privateCap W u) + 1)).map fun a ↦ (emptySlotProfile m a, 0)).take cap
      let combined := (childrenOf W u).foldl
        (fun acc v ↦ combineProfileTablesCapped K cap acc (tables.getD v [])) initTbl
      let nodeJobs := jobs.filter fun j ↦
        decide (j.processingTime ≤ K) && decide ((j.release, j.deadline) = W.getD u (0, 0))
      nodeJobs.foldl (fun acc j ↦ stepLaminarJobCapped cap j acc) combined := by
  unfold processLaminarNodeCapped; rfl

/-- Capped bottom-up list of node DP tables. -/
def laminarNodeTablesCapped (jobs : List Job) (W : List (ℤ × ℤ)) (K m cap : ℕ) :
    List (List (List ℕ × ℕ)) :=
  (List.range W.length).foldl
    (fun tables u ↦ tables ++ [processLaminarNodeCapped jobs W K m cap tables u]) []

/-- Equation lemma for `laminarNodeTablesCapped`. -/
theorem laminarNodeTablesCapped_eq (jobs : List Job) (W : List (ℤ × ℤ)) (K m cap : ℕ) :
    laminarNodeTablesCapped jobs W K m cap =
      (List.range W.length).foldl
        (fun tables u ↦ tables ++ [processLaminarNodeCapped jobs W K m cap tables u]) [] := by
  unfold laminarNodeTablesCapped; rfl

/-- Capped dummy-root DP table. -/
def laminarRootTableCapped (jobs : List Job) (W : List (ℤ × ℤ)) (K m cap : ℕ) :
    List (List ℕ × ℕ) :=
  let tables := laminarNodeTablesCapped jobs W K m cap
  (rootsOf W).foldl (fun acc v ↦ combineProfileTablesCapped K cap acc (tables.getD v []))
    ([(emptySlotProfile m 0, 0)].take cap)

/-- Equation lemma for `laminarRootTableCapped`. -/
theorem laminarRootTableCapped_eq (jobs : List Job) (W : List (ℤ × ℤ)) (K m cap : ℕ) :
    laminarRootTableCapped jobs W K m cap =
      (rootsOf W).foldl
        (fun acc v ↦ combineProfileTablesCapped K cap acc
          ((laminarNodeTablesCapped jobs W K m cap).getD v []))
        ([(emptySlotProfile m 0, 0)].take cap) := by
  unfold laminarRootTableCapped; rfl

/-- Table-capped Section 4 DP evaluator on `(x, cap)` with full-binary `x` and unary `cap`. -/
def laminarDPCapped (x : DecisionInstance) (cap : ℕ) : ℕ :=
  let m' := min x.inst.capacity x.inst.jobs.length
  let K' := min cap x.inst.budget
  if m' = 0 || K' = 0 then 0
  else
    let W := sortedWindows x.inst.jobs
    (laminarRootTableCapped x.inst.jobs W K' m' cap).foldl (fun best p ↦ max best p.2) 0

/-- Equation lemma for `laminarDPCapped`. -/
theorem laminarDPCapped_eq (x : DecisionInstance) (cap : ℕ) :
    laminarDPCapped x cap =
      let m' := min x.inst.capacity x.inst.jobs.length
      let K' := min cap x.inst.budget
      if m' = 0 || K' = 0 then 0
      else
        let W := sortedWindows x.inst.jobs
        (laminarRootTableCapped x.inst.jobs W K' m' cap).foldl (fun best p ↦ max best p.2) 0 := by
  unfold laminarDPCapped; rfl

/-! ### Uniform entry-size and value bounds for all inputs -/

/-- `combineProfileTablesCapped` preserves profile shape `(m + 1, sum ≤ K)` and adds value
bounds. -/
theorem combineProfileTablesCapped_bounds {K m cap B₁ B₂ : ℕ} {t₁ t₂ : List (List ℕ × ℕ)}
    (ht₁ : ∀ e ∈ t₁, e.1.length = m + 1 ∧ e.1.sum ≤ K ∧ e.2 ≤ B₁)
    (ht₂ : ∀ e ∈ t₂, e.1.length = m + 1 ∧ e.1.sum ≤ K ∧ e.2 ≤ B₂) :
    (combineProfileTablesCapped K cap t₁ t₂).length ≤ cap ∧
    ∀ e ∈ combineProfileTablesCapped K cap t₁ t₂,
      e.1.length = m + 1 ∧ e.1.sum ≤ K ∧ e.2 ≤ B₁ + B₂ := by
  rw [combineProfileTablesCapped_eq]
  refine ⟨(mergeProfileTableCapped_spec cap _).1, fun e he ↦ ?_⟩
  have hraw := (mergeProfileTableCapped_spec cap _).2 e he
  obtain ⟨e₁, he₁, hflat⟩ := List.mem_flatMap.mp hraw
  obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hflat
  obtain ⟨he₂m, hsumK⟩ := List.mem_filter.mp he₂
  have h1 := ht₁ e₁ he₁
  have h2 := ht₂ e₂ he₂m
  have hadd := addProfiles_spec (h1.1.trans h2.1.symm)
  exact ⟨hadd.1.trans h1.1, by rw [hadd.2.1]; exact of_decide_eq_true hsumK, by omega⟩

/-- `stepLaminarJobCapped` preserves profile shape `(m + 1, sum ≤ K)` and increases values by at
most `j.weight`. -/
theorem stepLaminarJobCapped_bounds {K m cap B : ℕ} {j : Job} {tbl : List (List ℕ × ℕ)}
    (htbl : ∀ e ∈ tbl, e.1.length = m + 1 ∧ e.1.sum ≤ K ∧ e.2 ≤ B) :
    (stepLaminarJobCapped cap j tbl).length ≤ cap ∧
    ∀ e ∈ stepLaminarJobCapped cap j tbl,
      e.1.length = m + 1 ∧ e.1.sum ≤ K ∧ e.2 ≤ B + j.weight := by
  rw [stepLaminarJobCapped_eq]
  refine ⟨(mergeProfileTableCapped_spec cap _).1, fun e he ↦ ?_⟩
  have hraw := (mergeProfileTableCapped_spec cap _).2 e he
  rcases List.mem_append.mp hraw with hrej | hacc
  · obtain ⟨h1, h2, h3⟩ := htbl e hrej
    exact ⟨h1, h2, by omega⟩
  · obtain ⟨q, hq, hflat⟩ := List.mem_flatMap.mp hacc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hflat
    obtain ⟨hql, hqs, hqv⟩ := htbl q hq
    obtain ⟨hal, hale⟩ := boundedAllocListsCapped_bounds ha
    have htl : q.1.tail.length = m := by simp [hql]
    have hal' : a.length = m := hal.trans htl
    have hle_getD : ∀ c < m, a.getD c 0 ≤ q.1.getD (c + 1) 0 := by
      intro c hc
      have h1 := hale c (by omega)
      have htail_getD : q.1.tail.getD c 0 = q.1.getD (c + 1) 0 := by
        cases hq1 : q.1 with
        | nil => rw [hq1] at hql; simp at hql
        | cons _ _ => simp
      rwa [htail_getD] at h1
    have happ := applyAlloc_spec hql hal' hle_getD
    exact ⟨happ.1, by rw [happ.2.1]; exact hqs, by omega⟩

/-- `processLaminarNodeCapped` yields length `≤ cap`, profile length `m + 1`, sum `≤ K`, and value
at most `u * B + (jobs.map Job.weight).sum` when all previous tables have values `≤ B`. -/
theorem processLaminarNodeCapped_bounds {jobs : List Job} {W : List (ℤ × ℤ)} {K m cap B u : ℕ}
    {tables : List (List (List ℕ × ℕ))}
    (htables : ∀ t ∈ tables, ∀ e ∈ t, e.1.length = m + 1 ∧ e.1.sum ≤ K ∧ e.2 ≤ B) :
    (processLaminarNodeCapped jobs W K m cap tables u).length ≤ cap ∧
    ∀ e ∈ processLaminarNodeCapped jobs W K m cap tables u,
      e.1.length = m + 1 ∧ e.1.sum ≤ K ∧
      e.2 ≤ u * B + jobs.length * (jobs.map Job.weight).sum := by
  rw [processLaminarNodeCapped_eq]
  dsimp only
  set initTbl :=
    ((List.range (min K (privateCap W u) + 1)).map fun a ↦ (emptySlotProfile m a, 0)).take cap
  have hinit : initTbl.length ≤ cap ∧
      ∀ e ∈ initTbl, e.1.length = m + 1 ∧ e.1.sum ≤ K ∧ e.2 ≤ 0 := by
    refine ⟨List.length_take_le _ _, fun e he ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take he)
    have hale := Nat.lt_succ_iff.mp (List.mem_range.mp ha)
    have hsp := emptySlotProfile_spec m a
    exact ⟨hsp.1, hsp.2.1.symm ▸ hale.trans (Nat.min_le_left _ _), le_rfl⟩
  have hget : ∀ v, ∀ e ∈ tables.getD v [], e.1.length = m + 1 ∧ e.1.sum ≤ K ∧ e.2 ≤ B := by
    intro v e he
    rw [List.getD_eq_getElem?_getD] at he
    cases hq : tables[v]? with
    | none => rw [hq] at he; simp at he
    | some t => rw [hq, Option.getD_some] at he; exact htables t (List.mem_of_getElem? hq) e he
  have hch_fold : ∀ (vs : List ℕ) (acc : List (List ℕ × ℕ)) (B0 : ℕ),
      acc.length ≤ cap →
      (∀ e ∈ acc, e.1.length = m + 1 ∧ e.1.sum ≤ K ∧ e.2 ≤ B0) →
      (vs.foldl (fun a v ↦ combineProfileTablesCapped K cap a (tables.getD v [])) acc).length ≤
        cap ∧
      ∀ e ∈ vs.foldl (fun a v ↦ combineProfileTablesCapped K cap a (tables.getD v [])) acc,
        e.1.length = m + 1 ∧ e.1.sum ≤ K ∧ e.2 ≤ B0 + vs.length * B := by
    intro vs
    induction vs with
    | nil =>
      intro acc B0 hl ha
      simp only [List.foldl_nil, List.length_nil, Nat.zero_mul, Nat.add_zero]
      exact ⟨hl, ha⟩
    | cons v rest ih =>
      intro acc B0 _ ha
      simp only [List.foldl_cons, List.length_cons]
      obtain ⟨h1, h2⟩ := combineProfileTablesCapped_bounds (K := K) (cap := cap) ha (hget v)
      obtain ⟨h3, h4⟩ := ih _ (B0 + B) h1 h2
      refine ⟨h3, fun e he ↦ ?_⟩
      obtain ⟨el, es, ev⟩ := h4 e he
      refine ⟨el, es, ?_⟩
      have : B0 + B + rest.length * B = B0 + (rest.length + 1) * B := by ring
      omega
  obtain ⟨hc1, hc2⟩ := hch_fold (childrenOf W u) initTbl 0 hinit.1 hinit.2
  have hch_len : (childrenOf W u).length ≤ u := by
    rw [childrenOf_eq]
    exact (List.length_filter_le _ _).trans (by simp)
  have hc2' : ∀ e ∈ (childrenOf W u).foldl
      (fun a v ↦ combineProfileTablesCapped K cap a (tables.getD v [])) initTbl,
      e.1.length = m + 1 ∧ e.1.sum ≤ K ∧ e.2 ≤ u * B := by
    intro e he
    obtain ⟨el, es, ev⟩ := hc2 e he
    exact ⟨el, es, ev.trans (by rw [Nat.zero_add]; exact Nat.mul_le_mul_right B hch_len)⟩
  set sumW := (jobs.map Job.weight).sum
  have hj_fold : ∀ (js : List Job) (acc : List (List ℕ × ℕ)) (B0 : ℕ),
      (∀ j ∈ js, j.weight ≤ sumW) →
      acc.length ≤ cap →
      (∀ e ∈ acc, e.1.length = m + 1 ∧ e.1.sum ≤ K ∧ e.2 ≤ B0) →
      (js.foldl (fun a j ↦ stepLaminarJobCapped cap j a) acc).length ≤ cap ∧
      ∀ e ∈ js.foldl (fun a j ↦ stepLaminarJobCapped cap j a) acc,
        e.1.length = m + 1 ∧ e.1.sum ≤ K ∧ e.2 ≤ B0 + js.length * sumW := by
    intro js
    induction js with
    | nil =>
      intro acc B0 _ hl ha
      simp only [List.foldl_nil, List.length_nil, Nat.zero_mul, Nat.add_zero]
      exact ⟨hl, ha⟩
    | cons j rest ih =>
      intro acc B0 hjs _ ha
      simp only [List.foldl_cons, List.length_cons]
      obtain ⟨h1, h2⟩ := stepLaminarJobCapped_bounds (cap := cap) (j := j) ha
      have hw : j.weight ≤ sumW := hjs j List.mem_cons_self
      have h2' : ∀ e ∈ stepLaminarJobCapped cap j acc,
          e.1.length = m + 1 ∧ e.1.sum ≤ K ∧ e.2 ≤ B0 + sumW := by
        intro e he; obtain ⟨el, es, ev⟩ := h2 e he; exact ⟨el, es, by omega⟩
      obtain ⟨h3, h4⟩ := ih _ (B0 + sumW) (fun j' hj' ↦ hjs j' (List.mem_cons_of_mem _ hj')) h1 h2'
      refine ⟨h3, fun e he ↦ ?_⟩
      obtain ⟨el, es, ev⟩ := h4 e he
      refine ⟨el, es, ?_⟩
      have : B0 + sumW + rest.length * sumW = B0 + (rest.length + 1) * sumW := by ring
      omega
  have hfilt_le : (jobs.filter fun j ↦ decide (j.processingTime ≤ K) &&
      decide ((j.release, j.deadline) = W.getD u (0, 0))).length ≤ jobs.length :=
    List.length_filter_le _ _
  have hfilt_w : ∀ j ∈ jobs.filter (fun j ↦ decide (j.processingTime ≤ K) &&
      decide ((j.release, j.deadline) = W.getD u (0, 0))), j.weight ≤ sumW := fun j hj ↦
    List.le_sum_of_mem (List.mem_map.mpr ⟨j, (List.mem_filter.mp hj).1, rfl⟩)
  obtain ⟨hf1, hf2⟩ := hj_fold _ _ (u * B) hfilt_w hc1 hc2'
  refine ⟨hf1, fun e he ↦ ?_⟩
  obtain ⟨el, es, ev⟩ := hf2 e he
  exact ⟨el, es, ev.trans (Nat.add_le_add_left (Nat.mul_le_mul_right sumW hfilt_le) _)⟩

/-! ### Exact cap-equivalence with `laminarDP` -/

private lemma combineProfileTables_valid_and_eq {K m cap : ℕ} {t₁ t₂ : List (List ℕ × ℕ)}
    (hchoose : Nat.choose (K + m + 1) (m + 1) ≤ cap)
    (ht₁ : ∀ e ∈ t₁, e.1.length = m + 1 ∧ e.1.sum ≤ K)
    (ht₂ : ∀ e ∈ t₂, e.1.length = m + 1 ∧ e.1.sum ≤ K) :
    combineProfileTablesCapped K cap t₁ t₂ = combineProfileTables K t₁ t₂ ∧
    ∀ e ∈ combineProfileTables K t₁ t₂, e.1.length = m + 1 ∧ e.1.sum ≤ K := by
  set raw := t₁.flatMap fun e₁ ↦
    (t₂.filter fun e₂ ↦ decide (e₁.1.sum + e₂.1.sum ≤ K)).map fun e₂ ↦
      (addProfiles e₁.1 e₂.1, e₁.2 + e₂.2)
  have hvalid : ∀ e ∈ mergeProfileTable raw, e.1.length = m + 1 ∧ e.1.sum ≤ K := by
    intro e he
    have hmem := mergeProfileTable_subset he
    obtain ⟨e₁, he₁, hflat⟩ := List.mem_flatMap.mp hmem
    obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hflat
    obtain ⟨he₂m, hsumK⟩ := List.mem_filter.mp he₂
    have h1 := ht₁ e₁ he₁
    have h2 := ht₂ e₂ he₂m
    have hadd := addProfiles_spec (h1.1.trans h2.1.symm)
    exact ⟨hadd.1.trans h1.1, by rw [hadd.2.1]; exact of_decide_eq_true hsumK⟩
  have hlen : (mergeProfileTable raw).length ≤ cap :=
    (length_le_choose_of_capProfiles (mergeProfileTable_nodup raw) hvalid).trans hchoose
  refine ⟨?_, ?_⟩
  · rw [combineProfileTablesCapped_eq, combineProfileTables_eq]
    exact mergeProfileTableCapped_eq_of_le hlen
  · rw [combineProfileTables_eq]; exact hvalid

private lemma stepLaminarJob_valid_and_eq {K m cap : ℕ} {j : Job} {tbl : List (List ℕ × ℕ)}
    (hcap1 : 1 ≤ cap) (hKcap : K ≤ cap)
    (hchoose : Nat.choose (K + m + 1) (m + 1) ≤ cap)
    (hpow : (K + 1) ^ m ≤ cap) (hjK : j.processingTime ≤ K)
    (htbl : ∀ e ∈ tbl, e.1.length = m + 1 ∧ e.1.sum ≤ K) :
    stepLaminarJobCapped cap j tbl = stepLaminarJob j tbl ∧
    ∀ e ∈ stepLaminarJob j tbl, e.1.length = m + 1 ∧ e.1.sum ≤ K := by
  have hmin : min cap j.processingTime = j.processingTime := Nat.min_eq_right (hjK.trans hKcap)
  have hflatEq : (tbl.flatMap fun e ↦
      (boundedAllocListsCapped cap e.1.tail (min cap j.processingTime)).map fun a ↦
        (applyAlloc e.1 a, e.2 + j.weight)) =
      (tbl.flatMap fun e ↦
        (boundedAllocLists e.1.tail j.processingTime).map fun a ↦
          (applyAlloc e.1 a, e.2 + j.weight)) := by
    refine List.flatMap_congr fun e he ↦ ?_
    have htl : e.1.tail.length = m := by simp [(htbl e he).1]
    have hpow_j : (j.processingTime + 1) ^ e.1.tail.length ≤ cap := by
      rw [htl]
      exact (Nat.pow_le_pow_left (Nat.add_le_add_right hjK 1) m).trans hpow
    rw [hmin, boundedAllocListsCapped_eq_of_le hcap1 hpow_j]
  set raw := tbl ++ tbl.flatMap fun e ↦
    (boundedAllocLists e.1.tail j.processingTime).map fun a ↦ (applyAlloc e.1 a, e.2 + j.weight)
  have hvalid : ∀ e ∈ mergeProfileTable raw, e.1.length = m + 1 ∧ e.1.sum ≤ K := by
    intro e he
    rcases List.mem_append.mp (mergeProfileTable_subset he) with hrej | hacc
    · exact htbl e hrej
    · obtain ⟨q, hq, hmap⟩ := List.mem_flatMap.mp hacc
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hmap
      have hqv := htbl q hq
      obtain ⟨halen, hale, _⟩ := (mem_boundedAllocLists_iff q.1.tail j.processingTime a).mp ha
      have htl : q.1.tail.length = m := by simp [hqv.1]
      have hal : a.length = m := halen.trans htl
      have hle_getD : ∀ c < m, a.getD c 0 ≤ q.1.getD (c + 1) 0 := by
        intro c hc
        have h1 := hale c (by omega) (by omega)
        have h1' : a.getD c 0 ≤ q.1.tail.getD c 0 := by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show c < a.length by omega),
            List.getElem?_eq_getElem (show c < q.1.tail.length by omega)] using h1
        have htail_getD : q.1.tail.getD c 0 = q.1.getD (c + 1) 0 := by
          cases hq1 : q.1 with
          | nil => rw [hq1] at hqv; simp at hqv
          | cons _ _ => simp
        rwa [htail_getD] at h1'
      have happ := applyAlloc_spec hqv.1 hal hle_getD
      exact ⟨happ.1, by rw [happ.2.1]; exact hqv.2⟩
  have hlen : (mergeProfileTable raw).length ≤ cap :=
    (length_le_choose_of_capProfiles (mergeProfileTable_nodup raw) hvalid).trans hchoose
  refine ⟨?_, ?_⟩
  · rw [stepLaminarJobCapped_eq, hflatEq, stepLaminarJob_eq]
    exact mergeProfileTableCapped_eq_of_le hlen
  · rw [stepLaminarJob_eq]; exact hvalid

/-- **Exact cap-equivalence**: whenever `cap` dominates `K + 1`, the stars-and-bars bound
`C(K + m' + 1, m' + 1)`, and `(K + 1) ^ m'`, `laminarDPCapped x cap` equals `laminarDP`. -/
theorem laminarDPCapped_eq_of_ge (x : DecisionInstance) (cap : ℕ)
    (hK1 : x.inst.budget + 1 ≤ cap)
    (hchoose : Nat.choose (x.inst.budget + min x.inst.capacity x.inst.jobs.length + 1)
      (min x.inst.capacity x.inst.jobs.length + 1) ≤ cap)
    (hpow : (x.inst.budget + 1) ^ min x.inst.capacity x.inst.jobs.length ≤ cap) :
    laminarDPCapped x cap = laminarDP x.inst.jobs x.inst.budget x.inst.capacity := by
  set jobs := x.inst.jobs
  set K := x.inst.budget
  set m := x.inst.capacity
  set m' := min m jobs.length
  have hcap1 : 1 ≤ cap := by omega
  have hKcap : K ≤ cap := by omega
  have hK' : min cap K = K := Nat.min_eq_right hKcap
  rw [laminarDPCapped_eq]
  dsimp only
  rw [hK']
  by_cases htriv : m' = 0 ∨ K = 0
  · split_ifs with hcond
    · exact (laminarDP_eq_zero_of_zero jobs K m htriv).symm
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
      change ¬(m' = 0 ∨ K = 0) at hcond
      exact absurd htriv hcond
  · push Not at htriv
    have hmpos : 0 < m' := Nat.pos_of_ne_zero htriv.1
    have hKpos : 0 < K := Nat.pos_of_ne_zero htriv.2
    split_ifs with hcond
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
      change m' = 0 ∨ K = 0 at hcond
      omega
    rw [laminarDP_eq_of_pos jobs K m hmpos hKpos]
    set W := sortedWindows jobs
    have hnodes : ∀ k ≤ W.length,
        (List.range k).foldl
          (fun tables u ↦ tables ++ [processLaminarNodeCapped jobs W K m' cap tables u]) [] =
          laminarNodeTablesPrefix jobs W K m' k ∧
        ∀ t ∈ laminarNodeTablesPrefix jobs W K m' k,
          ∀ e ∈ t, e.1.length = m' + 1 ∧ e.1.sum ≤ K := by
      intro k hk
      induction k with
      | zero => simp [laminarNodeTablesPrefix_zero]
      | succ k ih =>
        obtain ⟨heq_k, hval_k⟩ := ih (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, heq_k,
          laminarNodeTablesPrefix_succ]
        set prev := laminarNodeTablesPrefix jobs W K m' k
        have hproc : processLaminarNodeCapped jobs W K m' cap prev k =
            processLaminarNode jobs W K m' prev k ∧
            ∀ e ∈ processLaminarNode jobs W K m' prev k, e.1.length = m' + 1 ∧ e.1.sum ≤ K := by
          rw [processLaminarNodeCapped_eq, processLaminarNode_eq]
          dsimp only
          have hinit_len : ((List.range (min K (privateCap W k) + 1)).map fun a ↦
              (emptySlotProfile m' a, 0)).length ≤ cap := by
            simp only [List.length_map, List.length_range]
            exact (Nat.add_le_add_right (Nat.min_le_left _ _) 1).trans hK1
          have hinit_eq : ((List.range (min K (privateCap W k) + 1)).map fun a ↦
              (emptySlotProfile m' a, 0)).take cap =
              (List.range (min K (privateCap W k) + 1)).map fun a ↦ (emptySlotProfile m' a, 0) :=
            List.take_of_length_le hinit_len
          rw [hinit_eq]
          set initTbl := (List.range (min K (privateCap W k) + 1)).map
            fun a ↦ (emptySlotProfile m' a, 0)
          have hinit_val : ∀ e ∈ initTbl, e.1.length = m' + 1 ∧ e.1.sum ≤ K := by
            intro e he
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
            have hale := Nat.lt_succ_iff.mp (List.mem_range.mp ha)
            have hsp := emptySlotProfile_spec m' a
            exact ⟨hsp.1, hsp.2.1.symm ▸ hale.trans (Nat.min_le_left _ _)⟩
          have hget_val : ∀ v, ∀ e ∈ prev.getD v [], e.1.length = m' + 1 ∧ e.1.sum ≤ K := by
            intro v e he
            rw [List.getD_eq_getElem?_getD] at he
            cases hq : prev[v]? with
            | none => rw [hq] at he; simp at he
            | some t =>
              rw [hq, Option.getD_some] at he
              exact hval_k t (List.mem_of_getElem? hq) e he
          have hcomb : ∀ (vs : List ℕ) (acc : List (List ℕ × ℕ)),
              (∀ e ∈ acc, e.1.length = m' + 1 ∧ e.1.sum ≤ K) →
              vs.foldl (fun a v ↦ combineProfileTablesCapped K cap a (prev.getD v [])) acc =
                vs.foldl (fun a v ↦ combineProfileTables K a (prev.getD v [])) acc ∧
              ∀ e ∈ vs.foldl (fun a v ↦ combineProfileTables K a (prev.getD v [])) acc,
                e.1.length = m' + 1 ∧ e.1.sum ≤ K := by
            intro vs
            induction vs with
            | nil => intro acc hacc; exact ⟨rfl, hacc⟩
            | cons v rest ihr =>
              intro acc hacc
              simp only [List.foldl_cons]
              obtain ⟨h1, h2⟩ := combineProfileTables_valid_and_eq hchoose hacc (hget_val v)
              rw [h1]
              exact ihr _ h2
          obtain ⟨hcomb_eq, hcomb_val⟩ := hcomb (childrenOf W k) initTbl hinit_val
          rw [hcomb_eq]
          set combined := (childrenOf W k).foldl
            (fun acc v ↦ combineProfileTables K acc (prev.getD v [])) initTbl
          have hjobs_fold : ∀ (js : List Job) (acc : List (List ℕ × ℕ)),
              (∀ j ∈ js, j.processingTime ≤ K) →
              (∀ e ∈ acc, e.1.length = m' + 1 ∧ e.1.sum ≤ K) →
              js.foldl (fun a j ↦ stepLaminarJobCapped cap j a) acc =
                js.foldl (fun a j ↦ stepLaminarJob j a) acc ∧
              ∀ e ∈ js.foldl (fun a j ↦ stepLaminarJob j a) acc,
                e.1.length = m' + 1 ∧ e.1.sum ≤ K := by
            intro js
            induction js with
            | nil => intro acc _ hacc; exact ⟨rfl, hacc⟩
            | cons j rest ihr =>
              intro acc hjs hacc
              simp only [List.foldl_cons]
              obtain ⟨h1, h2⟩ := stepLaminarJob_valid_and_eq hcap1 hKcap hchoose hpow
                (hjs j List.mem_cons_self) hacc
              rw [h1]
              exact ihr _ (fun j' hj' ↦ hjs j' (List.mem_cons_of_mem _ hj')) h2
          refine hjobs_fold _ combined (fun j hj ↦ ?_) hcomb_val
          simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hj
          exact hj.2.1
        refine ⟨by rw [hproc.1], fun t ht e he ↦ ?_⟩
        rcases List.mem_append.mp ht with h1 | h2
        · exact hval_k t h1 e he
        · rw [List.mem_singleton] at h2; subst h2; exact hproc.2 e he
    obtain ⟨htables_eq, htables_val⟩ := hnodes W.length le_rfl
    have htables_eq' : laminarNodeTablesCapped jobs W K m' cap = laminarNodeTables jobs W K m' := by
      rw [laminarNodeTablesCapped_eq, laminarNodeTables_eq_prefix]
      exact htables_eq
    have hroot_eq : laminarRootTableCapped jobs W K m' cap = laminarRootTable jobs W K m' := by
      rw [laminarRootTableCapped_eq, laminarRootTable_eq, htables_eq',
        List.take_of_length_le hcap1]
      set tbls := laminarNodeTables jobs W K m'
      have hget_val : ∀ v, ∀ e ∈ tbls.getD v [], e.1.length = m' + 1 ∧ e.1.sum ≤ K := by
        intro v e he
        rw [List.getD_eq_getElem?_getD] at he
        cases hq : tbls[v]? with
        | none => rw [hq] at he; simp at he
        | some t =>
          rw [hq, Option.getD_some] at he
          have hmem : t ∈ laminarNodeTablesPrefix jobs W K m' W.length := by
            rw [← laminarNodeTables_eq_prefix]; exact List.mem_of_getElem? hq
          exact htables_val t hmem e he
      have hinit_val : ∀ e ∈ [(emptySlotProfile m' 0, 0)],
          e.1.length = m' + 1 ∧ e.1.sum ≤ K := by
        intro e he
        rw [List.mem_singleton] at he; subst he
        have hsp := emptySlotProfile_spec m' 0
        exact ⟨hsp.1, by rw [hsp.2.1]; exact Nat.zero_le _⟩
      have hfold : ∀ (rs : List ℕ) (acc : List (List ℕ × ℕ)),
          (∀ e ∈ acc, e.1.length = m' + 1 ∧ e.1.sum ≤ K) →
          rs.foldl (fun a v ↦ combineProfileTablesCapped K cap a (tbls.getD v [])) acc =
            rs.foldl (fun a v ↦ combineProfileTables K a (tbls.getD v [])) acc := by
        intro rs
        induction rs with
        | nil => intro _ _; rfl
        | cons r rest ihr =>
          intro acc hacc
          simp only [List.foldl_cons]
          obtain ⟨h1, h2⟩ := combineProfileTables_valid_and_eq hchoose hacc (hget_val r)
          rw [h1]
          exact ihr _ h2
      exact hfold (rootsOf W) [(emptySlotProfile m' 0, 0)] hinit_val
    rw [hroot_eq]

end Papers.arxiv_2608_29418
