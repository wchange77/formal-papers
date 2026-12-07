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

public import Papers.arxiv_2608_29418.ProperDP
public import TauCeti.Data.Finset.Laminar
import Mathlib.Tactic.Linarith

/-!
# Section 4: Laminar Forest, Capacity Profiles & Bottom-Up DP (Theorem 4)

Formalizes the laminar interval forest, stars-and-bars capacity profiles `H_{K, m}`, job
allocation vectors `A_{K, m}`, and bottom-up dynamic program for weighted-throughput active-time
scheduling on laminar intervals (`arXiv:2608.29418`, Section 4, `main.tex:603–741`). Reuses
`Finset.NestedOrDisjoint` from `TauCeti.Data.Finset.Laminar`. Exact soundness and completeness live
in `LaminarCorrect.lean`, and full-binary Turing-machine `FPT` membership lives in
`LaminarFPT.lean`.

## Main definitions

* `IsLaminarFamily`: every pair of job windows satisfies `Finset.NestedOrDisjoint`.
* `winFinset`, `winLen`, `sortedWindows`, `parentOf`, `childrenOf`, `rootsOf`, `privateSlots`,
  `privateCap`: bottom-up laminar forest representation ordered by increasing window length.
* `boundedSumLists`, `capProfiles`, `boundedAllocLists`: exact enumeration of residual-capacity
  profiles `H_{K, m}` and job-allocation vectors.
* `emptySlotProfile`, `addProfiles`, `applyAlloc`, `mergeProfileTable`, `combineProfileTables`,
  `stepLaminarJob`, `processLaminarNode`, `laminarNodeTables`, `laminarRootTable`, `laminarDP`:
  the Section 4 bottom-up dynamic program.

## Main results

* `childrenOf_spec`, `childrenOf_pairwise_disjoint`, `rootsOf_pairwise_disjoint`,
  `card_privateSlots_eq`: laminar forest disjointness and private-region cardinality identity.
* `mem_capProfiles_iff`, `nodup_capProfiles`, `length_capProfiles`: exact stars-and-bars count
  `|H_{K, m}| = Nat.choose (K + m + 1) (m + 1)`.
* `mem_boundedAllocLists_iff`, `length_boundedAllocLists_le`: allocation-vector characterization
  and `(p + 1)^m` bound.
* `applyAlloc_sum_eq`: total active-slot conservation under job placement.
-/

public section

namespace Papers.arxiv_2608_29418

open Finset
open scoped List

/-! ### Laminar job families and bottom-up laminar forest -/

/-- A job family is *laminar* when every pair of job windows is nested or disjoint
(`main.tex:606`), expressed directly via `TauCeti`'s `Finset.NestedOrDisjoint`. -/
def IsLaminarFamily (jobs : List Job) : Prop :=
  ∀ i j : Fin jobs.length, Finset.NestedOrDisjoint (jobs[i]).window (jobs[j]).window

/-- Characterization of `IsLaminarFamily`. -/
theorem isLaminarFamily_iff {jobs : List Job} :
    IsLaminarFamily jobs ↔
      ∀ i j : Fin jobs.length, Finset.NestedOrDisjoint (jobs[i]).window (jobs[j]).window :=
  Iff.rfl

/-- Discrete interval `[r, d] ∩ ℤ` corresponding to endpoint pair `w = (r, d)`. -/
def winFinset (w : ℤ × ℤ) : Finset ℤ :=
  Finset.Icc w.1 w.2

/-- Membership in `winFinset`. -/
@[simp]
theorem mem_winFinset {w : ℤ × ℤ} {t : ℤ} : t ∈ winFinset w ↔ w.1 ≤ t ∧ t ≤ w.2 := by
  simp [winFinset]

/-- Cardinality of a discrete interval `w = (r, d)`. -/
def winLen (w : ℤ × ℤ) : ℕ :=
  (w.2 - w.1 + 1).toNat

/-- Equation lemma for `winLen`. -/
theorem winLen_eq (w : ℤ × ℤ) : winLen w = (w.2 - w.1 + 1).toNat := by
  unfold winLen; rfl

/-- Exact cardinality of `winFinset w`. -/
theorem card_winFinset_eq (w : ℤ × ℤ) : (winFinset w).card = winLen w := by
  unfold winFinset winLen
  rw [Int.card_Icc]
  have h1 : w.2 + 1 - w.1 = w.2 - w.1 + 1 := by omega
  rw [h1]

/-- For a job `j`, `winFinset (j.release, j.deadline) = j.window`. -/
theorem winFinset_job_eq (j : Job) : winFinset (j.release, j.deadline) = j.window := by
  ext t; simp [Job.mem_window]

/-- Strict window containment test `a ⊂ b` on nonempty discrete intervals. -/
def isStrictSubWin (a b : ℤ × ℤ) : Bool :=
  decide (b.1 ≤ a.1 ∧ a.2 ≤ b.2 ∧ (b.1 < a.1 ∨ a.2 < b.2))

/-- Equation lemma for `isStrictSubWin`. -/
theorem isStrictSubWin_eq (a b : ℤ × ℤ) :
    isStrictSubWin a b = decide (b.1 ≤ a.1 ∧ a.2 ≤ b.2 ∧ (b.1 < a.1 ∨ a.2 < b.2)) := by
  unfold isStrictSubWin; rfl

/-- `isStrictSubWin a b` characterizes `winFinset a ⊂ winFinset b` for nonempty windows. -/
theorem isStrictSubWin_eq_true_iff {a b : ℤ × ℤ} (ha : a.1 ≤ a.2) (hb : b.1 ≤ b.2) :
    isStrictSubWin a b = true ↔ winFinset a ⊂ winFinset b := by
  simp only [isStrictSubWin, decide_eq_true_eq, Finset.ssubset_iff_subset_ne]
  constructor
  · rintro ⟨h1, h2, hstrict⟩
    refine ⟨fun t ht ↦ ?_, fun heq ↦ ?_⟩
    · rw [mem_winFinset] at ht ⊢; omega
    · rcases hstrict with hl | hr
      · have hmem : b.1 ∈ winFinset b := mem_winFinset.mpr ⟨le_rfl, hb⟩
        rw [← heq, mem_winFinset] at hmem; omega
      · have hmem : b.2 ∈ winFinset b := mem_winFinset.mpr ⟨hb, le_rfl⟩
        rw [← heq, mem_winFinset] at hmem; omega
  · rintro ⟨hsub, hne⟩
    have h1 : b.1 ≤ a.1 := (mem_winFinset.mp (hsub (mem_winFinset.mpr ⟨le_rfl, ha⟩))).1
    have h2 : a.2 ≤ b.2 := (mem_winFinset.mp (hsub (mem_winFinset.mpr ⟨ha, le_rfl⟩))).2
    refine ⟨h1, h2, ?_⟩
    by_contra hnot
    push Not at hnot
    apply hne
    ext t; simp only [mem_winFinset]; omega

/-- Comparator ordering windows by nondecreasing length `d - r`, then lexicographically. -/
def winLe (a b : ℤ × ℤ) : Bool :=
  decide (a.2 - a.1 < b.2 - b.1 ∨
    (a.2 - a.1 = b.2 - b.1 ∧ (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))))

/-- Equation lemma for `winLe`. -/
theorem winLe_eq (a b : ℤ × ℤ) :
    winLe a b = decide (a.2 - a.1 < b.2 - b.1 ∨
      (a.2 - a.1 = b.2 - b.1 ∧ (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)))) := by
  unfold winLe; rfl

/-- Deduplicates a list of integer endpoint pairs preserving first occurrence. -/
def dedupWin (l : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  l.foldl (fun acc w ↦ if acc.contains w then acc else acc ++ [w]) []

/-- Equation lemma for `dedupWin`. -/
theorem dedupWin_eq (l : List (ℤ × ℤ)) :
    dedupWin l = l.foldl (fun acc w ↦ if acc.contains w then acc else acc ++ [w]) [] := by
  unfold dedupWin; rfl

/-- Membership in `dedupWin`. -/
theorem mem_dedupWin (l : List (ℤ × ℤ)) (w : ℤ × ℤ) : w ∈ dedupWin l ↔ w ∈ l := by
  have haux : ∀ (xs acc : List (ℤ × ℤ)),
      w ∈ xs.foldl (fun a x ↦ if a.contains x then a else a ++ [x]) acc ↔ w ∈ acc ∨ w ∈ xs := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x rest ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.mem_cons]
      split_ifs with h
      · have hx : x ∈ acc := by simpa using h
        constructor
        · rintro (ha | hr)
          · exact Or.inl ha
          · exact Or.inr (Or.inr hr)
        · rintro (ha | rfl | hr)
          · exact Or.inl ha
          · exact Or.inl hx
          · exact Or.inr hr
      · simp only [List.mem_append, List.mem_singleton]
        tauto
  simpa [dedupWin] using haux l []

/-- `dedupWin` produces a duplicate-free list. -/
theorem nodup_dedupWin (l : List (ℤ × ℤ)) : (dedupWin l).Nodup := by
  have haux : ∀ (xs acc : List (ℤ × ℤ)), acc.Nodup →
      (xs.foldl (fun a x ↦ if a.contains x then a else a ++ [x]) acc).Nodup := by
    intro xs
    induction xs with
    | nil => intro acc h; exact h
    | cons x rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      split_ifs with hc
      · exact ih acc hacc
      · refine ih (acc ++ [x]) ?_
        rw [List.nodup_append]
        refine ⟨hacc, List.nodup_singleton _, fun a ha b hb heq ↦ ?_⟩
        rw [List.mem_singleton] at hb; subst hb; subst heq
        exact hc (by simpa using ha)
  exact haux l [] List.nodup_nil

/-- Distinct job windows sorted by nondecreasing cardinality (so every proper subwindow precedes
its superwindows). -/
def sortedWindows (jobs : List Job) : List (ℤ × ℤ) :=
  insertSort winLe (dedupWin (jobs.map fun j ↦ (j.release, j.deadline)))

/-- Equation lemma for `sortedWindows`. -/
theorem sortedWindows_eq (jobs : List Job) :
    sortedWindows jobs =
      insertSort winLe (dedupWin (jobs.map fun j ↦ (j.release, j.deadline))) := by
  unfold sortedWindows; rfl

/-- Properties of `sortedWindows`: duplicate-free, exact window set, nondecreasing span, and
laminar inheritance. -/
theorem sortedWindows_spec {jobs : List Job}
    (hnonempty : ∀ j ∈ jobs, j.release ≤ j.deadline)
    (hlam : IsLaminarFamily jobs) :
    (sortedWindows jobs).Nodup ∧
    (∀ w, w ∈ sortedWindows jobs ↔ ∃ j ∈ jobs, (j.release, j.deadline) = w) ∧
    (∀ w ∈ sortedWindows jobs, w.1 ≤ w.2) ∧
    (sortedWindows jobs).Pairwise (fun a b ↦ a.2 - a.1 ≤ b.2 - b.1) ∧
    ∀ u v : Fin (sortedWindows jobs).length,
      Finset.NestedOrDisjoint (winFinset (sortedWindows jobs)[u])
        (winFinset (sortedWindows jobs)[v]) := by
  have hperm : (sortedWindows jobs).Perm (dedupWin (jobs.map fun j ↦ (j.release, j.deadline))) :=
    insertSort_perm winLe _
  have hnd : (sortedWindows jobs).Nodup := hperm.nodup_iff.mpr (nodup_dedupWin _)
  have hmem : ∀ w, w ∈ sortedWindows jobs ↔ ∃ j ∈ jobs, (j.release, j.deadline) = w := by
    intro w
    rw [hperm.mem_iff, mem_dedupWin, List.mem_map]
  have hne : ∀ w ∈ sortedWindows jobs, w.1 ≤ w.2 := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := (hmem w).mp hw
    exact hnonempty j hj
  have hpair : (sortedWindows jobs).Pairwise (fun a b ↦ a.2 - a.1 ≤ b.2 - b.1) := by
    have htrans : ∀ a b c : ℤ × ℤ, winLe a b = true → winLe b c = true → winLe a c = true := by
      intro a b c hab hbc
      simp only [winLe, decide_eq_true_eq] at hab hbc ⊢; omega
    have htotal : ∀ a b : ℤ × ℤ, winLe a b = true ∨ winLe b a = true := by
      intro a b
      simp only [winLe, decide_eq_true_eq]; omega
    exact (insertSort_pairwise htrans htotal _).imp fun h ↦ by
      simp only [winLe, decide_eq_true_eq] at h; omega
  have hlamW : ∀ u v : Fin (sortedWindows jobs).length,
      Finset.NestedOrDisjoint (winFinset (sortedWindows jobs)[u])
        (winFinset (sortedWindows jobs)[v]) := by
    intro u v
    obtain ⟨ju, hju, hjuEq⟩ := (hmem _).mp (List.getElem_mem u.isLt)
    obtain ⟨jv, hjv, hjvEq⟩ := (hmem _).mp (List.getElem_mem v.isLt)
    obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp hju
    obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp hjv
    simp only [Fin.getElem_fin]
    rw [← hjuEq, ← hjvEq, winFinset_job_eq, winFinset_job_eq]
    exact (isLaminarFamily_iff.mp hlam) ⟨iu, hiu⟩ ⟨iv, hiv⟩
  exact ⟨hnd, hmem, hne, hpair, hlamW⟩

/-- Unique parent index of node `v` in the bottom-up laminar forest `W`: the smallest index `u`
whose window strictly contains `W[v]`, or `none` if `v` is a root. -/
def parentOf (W : List (ℤ × ℤ)) (v : ℕ) : Option ℕ :=
  ((List.range W.length).filter fun u ↦ isStrictSubWin (W.getD v (0, 0)) (W.getD u (0, 0))).head?

/-- Equation lemma for `parentOf`. -/
theorem parentOf_eq (W : List (ℤ × ℤ)) (v : ℕ) :
    parentOf W v =
      ((List.range W.length).filter fun u ↦
        isStrictSubWin (W.getD v (0, 0)) (W.getD u (0, 0))).head? := by
  unfold parentOf; rfl

/-- Direct children of node `u` in the laminar forest `W` (every child has index `< u`). -/
def childrenOf (W : List (ℤ × ℤ)) (u : ℕ) : List ℕ :=
  (List.range u).filter fun v ↦ parentOf W v == some u

/-- Equation lemma for `childrenOf`. -/
theorem childrenOf_eq (W : List (ℤ × ℤ)) (u : ℕ) :
    childrenOf W u = (List.range u).filter fun v ↦ parentOf W v == some u := by
  unfold childrenOf; rfl

/-- Roots of the laminar forest `W` (children of the dummy root). -/
def rootsOf (W : List (ℤ × ℤ)) : List ℕ :=
  (List.range W.length).filter fun v ↦ (parentOf W v).isNone

/-- Equation lemma for `rootsOf`. -/
theorem rootsOf_eq (W : List (ℤ × ℤ)) :
    rootsOf W = (List.range W.length).filter fun v ↦ (parentOf W v).isNone := by
  unfold rootsOf; rfl

/-- Private slot set `P(u) = W_u \ ⋃_{v child of u} W_v` (`main.tex:621`). -/
def privateSlots (W : List (ℤ × ℤ)) (u : ℕ) : Finset ℤ :=
  winFinset (W.getD u (0, 0)) \
    ((childrenOf W u).toFinset.biUnion fun v ↦ winFinset (W.getD v (0, 0)))

/-- Equation lemma for `privateSlots`. -/
theorem privateSlots_eq (W : List (ℤ × ℤ)) (u : ℕ) :
    privateSlots W u =
      winFinset (W.getD u (0, 0)) \
        ((childrenOf W u).toFinset.biUnion fun v ↦ winFinset (W.getD v (0, 0))) := by
  unfold privateSlots; rfl

/-- Number of private time slots `λ_u = |P(u)|` computed directly from endpoint arithmetic. -/
def privateCap (W : List (ℤ × ℤ)) (u : ℕ) : ℕ :=
  winLen (W.getD u (0, 0)) - ((childrenOf W u).map fun v ↦ winLen (W.getD v (0, 0))).sum

/-- Equation lemma for `privateCap`. -/
theorem privateCap_eq (W : List (ℤ × ℤ)) (u : ℕ) :
    privateCap W u =
      winLen (W.getD u (0, 0)) - ((childrenOf W u).map fun v ↦ winLen (W.getD v (0, 0))).sum := by
  unfold privateCap; rfl

/-- Characterization of `parentOf`: on a valid sorted laminar window list `W`, `parentOf W v =
some u` iff `u < W.length`, `v < u`, `W[v] ⊂ W[u]`, and no `z` lies strictly between them. -/
theorem parentOf_eq_some_iff {W : List (ℤ × ℤ)} (hnd : W.Nodup)
    (hne : ∀ w ∈ W, w.1 ≤ w.2)
    (hspan : W.Pairwise fun a b ↦ a.2 - a.1 ≤ b.2 - b.1)
    (hlam : ∀ i j : Fin W.length, Finset.NestedOrDisjoint (winFinset W[i]) (winFinset W[j]))
    {v : ℕ} (hv : v < W.length) (u : ℕ) :
    parentOf W v = some u ↔
      ∃ hu : u < W.length, v < u ∧ winFinset W[v] ⊂ winFinset W[u] ∧
        ∀ (z : ℕ) (hz : z < W.length), ¬ (winFinset W[v] ⊂ winFinset W[z] ∧
          winFinset W[z] ⊂ winFinset W[u]) := by
  have hlt_of_ssub : ∀ {a b : ℕ} (ha : a < W.length) (hb : b < W.length),
      winFinset W[a] ⊂ winFinset W[b] → a < b := by
    intro a b ha hb hss
    have hcard := Finset.card_lt_card hss
    rw [card_winFinset_eq, card_winFinset_eq] at hcard
    unfold winLen at hcard
    have h1 := hne _ (List.getElem_mem ha)
    have h2 := hne _ (List.getElem_mem hb)
    have hdiff : W[a].2 - W[a].1 < W[b].2 - W[b].1 := by omega
    by_contra hge
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hba
    · exact lt_irrefl _ hdiff
    · have := List.pairwise_iff_getElem.mp hspan b a hb ha hba
      omega
  have hhead_iff : ∀ (p : ℕ → Bool) (x : ℕ),
      ((List.range W.length).filter p).head? = some x ↔
        x < W.length ∧ p x = true ∧ ∀ y < x, p y = false := by
    intro p x
    constructor
    · intro h
      have hmem : x ∈ (List.range W.length).filter p := List.mem_of_head? h
      obtain ⟨hxlt, hpx⟩ := List.mem_filter.mp hmem
      refine ⟨List.mem_range.mp hxlt, hpx, fun y hyx ↦ ?_⟩
      by_contra hpy
      have hpyt : p y = true := Bool.eq_true_of_not_eq_false hpy
      have hymem : y ∈ (List.range W.length).filter p :=
        List.mem_filter.mpr ⟨List.mem_range.mpr (hyx.trans (List.mem_range.mp hxlt)), hpyt⟩
      have hpw : ((List.range W.length).filter p).Pairwise (· < ·) :=
        List.pairwise_lt_range.filter p
      cases hf : (List.range W.length).filter p with
      | nil => simp [hf] at h
      | cons a as =>
        rw [hf] at h hymem hpw
        simp only [List.head?_cons, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp hymem with rfl | hyas
        · exact lt_irrefl _ hyx
        · have := (List.pairwise_cons.mp hpw).1 y hyas; omega
    · rintro ⟨hxlt, hpx, hmin⟩
      have hxmem : x ∈ (List.range W.length).filter p :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hxlt, hpx⟩
      have hpw : ((List.range W.length).filter p).Pairwise (· < ·) :=
        List.pairwise_lt_range.filter p
      cases hf : (List.range W.length).filter p with
      | nil => rw [hf] at hxmem; simp at hxmem
      | cons a as =>
        rw [hf] at hxmem hpw
        simp only [List.head?_cons, Option.some.injEq]
        have ha_mem : a ∈ (List.range W.length).filter p := by rw [hf]; exact List.mem_cons_self
        have hpa : p a = true := (List.mem_filter.mp ha_mem).2
        rcases List.mem_cons.mp hxmem with rfl | hxas
        · rfl
        · have hax : a < x := (List.pairwise_cons.mp hpw).1 x hxas
          exact absurd hpa (by rw [hmin a hax]; simp)
  rw [parentOf_eq, hhead_iff]
  constructor
  · rintro ⟨hult, hsub, hmin⟩
    have hss : winFinset W[v] ⊂ winFinset W[u] := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv,
        List.getElem?_eq_getElem hult, Option.getD_some, Option.getD_some] at hsub
      exact (isStrictSubWin_eq_true_iff (hne _ (List.getElem_mem hv))
        (hne _ (List.getElem_mem hult))).mp hsub
    refine ⟨hult, hlt_of_ssub hv hult hss, hss, fun z hz ⟨hvz, hzu⟩ ↦ ?_⟩
    have hzu_lt : z < u := hlt_of_ssub hz hult hzu
    have hfz := hmin z hzu_lt
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv,
      List.getElem?_eq_getElem hz, Option.getD_some, Option.getD_some] at hfz
    have htz := (isStrictSubWin_eq_true_iff (hne _ (List.getElem_mem hv))
      (hne _ (List.getElem_mem hz))).mpr hvz
    simp [htz] at hfz
  · rintro ⟨hult, _, hss, hno⟩
    refine ⟨hult, ?_, fun y hyu ↦ ?_⟩
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv,
        List.getElem?_eq_getElem hult, Option.getD_some, Option.getD_some]
      exact (isStrictSubWin_eq_true_iff (hne _ (List.getElem_mem hv))
        (hne _ (List.getElem_mem hult))).mpr hss
    · by_contra hnt
      have ht : isStrictSubWin (W.getD v (0, 0)) (W.getD y (0, 0)) = true :=
        Bool.eq_true_of_not_eq_false hnt
      have hylt : y < W.length := hyu.trans hult
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv,
        List.getElem?_eq_getElem hylt, Option.getD_some, Option.getD_some] at ht
      have hvy := (isStrictSubWin_eq_true_iff (hne _ (List.getElem_mem hv))
        (hne _ (List.getElem_mem hylt))).mp ht
      have hne_v : (winFinset W[v]).Nonempty :=
        ⟨W[v].1, mem_winFinset.mpr ⟨le_rfl, hne _ (List.getElem_mem hv)⟩⟩
      rcases Finset.nestedOrDisjoint_def.mp (hlam ⟨y, hylt⟩ ⟨u, hult⟩) with
        hyu_sub | huy_sub | hdisj
      · have hne_yu : winFinset W[y] ≠ winFinset W[u] := by
          intro heq
          have h1 : W[y] = W[u] := by
            have hy1 := hne _ (List.getElem_mem hylt)
            have hu1 := hne _ (List.getElem_mem hult)
            have ha := mem_winFinset.mp (heq ▸ mem_winFinset.mpr ⟨le_rfl, hy1⟩)
            have hb := mem_winFinset.mp (heq ▸ mem_winFinset.mpr ⟨hy1, le_rfl⟩)
            have hc := mem_winFinset.mp (heq.symm ▸ mem_winFinset.mpr ⟨le_rfl, hu1⟩)
            have hd := mem_winFinset.mp (heq.symm ▸ mem_winFinset.mpr ⟨hu1, le_rfl⟩)
            exact Prod.ext (by omega) (by omega)
          have := (List.Nodup.getElem_inj_iff hnd).mp h1
          omega
        exact hno y hylt ⟨hvy, Finset.ssubset_iff_subset_ne.mpr ⟨hyu_sub, hne_yu⟩⟩
      · have hne_uy : winFinset W[u] ≠ winFinset W[y] := by
          intro heq
          have h1 : W[u] = W[y] := by
            have hy1 := hne _ (List.getElem_mem hylt)
            have hu1 := hne _ (List.getElem_mem hult)
            have ha := mem_winFinset.mp (heq ▸ mem_winFinset.mpr ⟨le_rfl, hu1⟩)
            have hb := mem_winFinset.mp (heq ▸ mem_winFinset.mpr ⟨hu1, le_rfl⟩)
            have hc := mem_winFinset.mp (heq.symm ▸ mem_winFinset.mpr ⟨le_rfl, hy1⟩)
            have hd := mem_winFinset.mp (heq.symm ▸ mem_winFinset.mpr ⟨hy1, le_rfl⟩)
            exact Prod.ext (by omega) (by omega)
          have := (List.Nodup.getElem_inj_iff hnd).mp h1
          omega
        have := hlt_of_ssub hult hylt (Finset.ssubset_iff_subset_ne.mpr ⟨huy_sub, hne_uy⟩)
        omega
      · obtain ⟨t, ht⟩ := hne_v
        exact Finset.disjoint_left.mp hdisj (hvy.subset ht) (hss.subset ht)

/-- On a laminar window list `W`, if two distinct nodes have the same `parentOf` (either `some u`
or `none`), their windows are disjoint! -/
theorem disjoint_of_parentOf_eq {W : List (ℤ × ℤ)} (hnd : W.Nodup)
    (hne : ∀ w ∈ W, w.1 ≤ w.2)
    (hspan : W.Pairwise fun a b ↦ a.2 - a.1 ≤ b.2 - b.1)
    (hlam : ∀ i j : Fin W.length, Finset.NestedOrDisjoint (winFinset W[i]) (winFinset W[j]))
    {v₁ v₂ : ℕ} (hv₁ : v₁ < W.length) (hv₂ : v₂ < W.length) (hne_idx : v₁ ≠ v₂)
    (hpar : parentOf W v₁ = parentOf W v₂) :
    Disjoint (winFinset W[v₁]) (winFinset W[v₂]) := by
  have hne_fin : ∀ {a b : ℕ} (ha : a < W.length) (hb : b < W.length), a ≠ b →
      winFinset W[a] ≠ winFinset W[b] := by
    intro a b ha hb hab heq
    have ha1 := hne _ (List.getElem_mem ha)
    have hb1 := hne _ (List.getElem_mem hb)
    have h1 := mem_winFinset.mp (heq ▸ mem_winFinset.mpr ⟨le_rfl, ha1⟩)
    have h2 := mem_winFinset.mp (heq ▸ mem_winFinset.mpr ⟨ha1, le_rfl⟩)
    have h3 := mem_winFinset.mp (heq.symm ▸ mem_winFinset.mpr ⟨le_rfl, hb1⟩)
    have h4 := mem_winFinset.mp (heq.symm ▸ mem_winFinset.mpr ⟨hb1, le_rfl⟩)
    exact hab ((List.Nodup.getElem_inj_iff hnd).mp (Prod.ext (by omega) (by omega)))
  rcases Finset.nestedOrDisjoint_def.mp (hlam ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩) with h12 | h21 | hdisj
  · exfalso
    have hss : winFinset W[v₁] ⊂ winFinset W[v₂] :=
      Finset.ssubset_iff_subset_ne.mpr ⟨h12, hne_fin hv₁ hv₂ hne_idx⟩
    cases hp : parentOf W v₂ with
    | none =>
      have hnone : parentOf W v₁ = none := hpar.trans hp
      rw [parentOf_eq, List.head?_eq_none_iff, List.filter_eq_nil_iff] at hnone
      have hbad := hnone v₂ (List.mem_range.mpr hv₂)
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv₁,
        List.getElem?_eq_getElem hv₂, Option.getD_some, Option.getD_some] at hbad
      exact hbad ((isStrictSubWin_eq_true_iff (hne _ (List.getElem_mem hv₁))
        (hne _ (List.getElem_mem hv₂))).mpr hss)
    | some u =>
      have hp1 := (parentOf_eq_some_iff hnd hne hspan hlam hv₁ u).mp (hpar.trans hp)
      have hp2 := (parentOf_eq_some_iff hnd hne hspan hlam hv₂ u).mp hp
      exact hp1.2.2.2 v₂ hv₂ ⟨hss, hp2.2.2.1⟩
  · exfalso
    have hss : winFinset W[v₂] ⊂ winFinset W[v₁] :=
      Finset.ssubset_iff_subset_ne.mpr ⟨h21, hne_fin hv₂ hv₁ hne_idx.symm⟩
    cases hp : parentOf W v₁ with
    | none =>
      have hnone : parentOf W v₂ = none := hpar.symm.trans hp
      rw [parentOf_eq, List.head?_eq_none_iff, List.filter_eq_nil_iff] at hnone
      have hbad := hnone v₁ (List.mem_range.mpr hv₁)
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv₂,
        List.getElem?_eq_getElem hv₁, Option.getD_some, Option.getD_some] at hbad
      exact hbad ((isStrictSubWin_eq_true_iff (hne _ (List.getElem_mem hv₂))
        (hne _ (List.getElem_mem hv₁))).mpr hss)
    | some u =>
      have hp1 := (parentOf_eq_some_iff hnd hne hspan hlam hv₁ u).mp hp
      have hp2 := (parentOf_eq_some_iff hnd hne hspan hlam hv₂ u).mp (hpar.symm.trans hp)
      exact hp2.2.2.2 v₁ hv₁ ⟨hss, hp1.2.2.1⟩
  · exact hdisj

/-- Exact private-slot cardinality identity: `(privateSlots W u).card = privateCap W u`. -/
theorem card_privateSlots_eq {W : List (ℤ × ℤ)} (hnd : W.Nodup)
    (hne : ∀ w ∈ W, w.1 ≤ w.2)
    (hspan : W.Pairwise fun a b ↦ a.2 - a.1 ≤ b.2 - b.1)
    (hlam : ∀ i j : Fin W.length, Finset.NestedOrDisjoint (winFinset W[i]) (winFinset W[j]))
    {u : ℕ} (hu : u < W.length) :
    (privateSlots W u).card = privateCap W u := by
  have hch_nd : (childrenOf W u).Nodup := List.nodup_range.filter _
  have hch_mem : ∀ v ∈ childrenOf W u, v < u ∧ parentOf W v = some u := by
    intro v hv
    simp only [childrenOf, List.mem_filter, List.mem_range, beq_iff_eq] at hv
    exact hv
  have hsub : ((childrenOf W u).toFinset.biUnion fun v ↦ winFinset (W.getD v (0, 0))) ⊆
      winFinset (W.getD u (0, 0)) := by
    intro t ht
    obtain ⟨v, hv, htv⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨hvu, hpar⟩ := hch_mem v (List.mem_toFinset.mp hv)
    have hvlt : v < W.length := hvu.trans hu
    have hss := ((parentOf_eq_some_iff hnd hne hspan hlam hvlt u).mp hpar).2.2.1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu,
      List.getElem?_eq_getElem hvlt, Option.getD_some] at htv ⊢
    exact hss.subset htv
  have hdisj : Set.PairwiseDisjoint (↑(childrenOf W u).toFinset : Set ℕ)
      (fun v ↦ winFinset (W.getD v (0, 0))) := by
    intro v₁ hv₁ v₂ hv₂ hne12
    obtain ⟨hv₁u, hpar₁⟩ := hch_mem v₁ (List.mem_toFinset.mp hv₁)
    obtain ⟨hv₂u, hpar₂⟩ := hch_mem v₂ (List.mem_toFinset.mp hv₂)
    have hv₁lt : v₁ < W.length := hv₁u.trans hu
    have hv₂lt : v₂ < W.length := hv₂u.trans hu
    simp only [Function.onFun, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv₁lt,
      List.getElem?_eq_getElem hv₂lt, Option.getD_some]
    exact disjoint_of_parentOf_eq hnd hne hspan hlam hv₁lt hv₂lt hne12 (hpar₁.trans hpar₂.symm)
  unfold privateSlots privateCap
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_biUnion hdisj]
  have hcard_u : (winFinset (W.getD u (0, 0))).card = winLen (W.getD u (0, 0)) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
    exact card_winFinset_eq _
  have hsum_ch : ∑ v ∈ (childrenOf W u).toFinset, (winFinset (W.getD v (0, 0))).card =
      ((childrenOf W u).map fun v ↦ winLen (W.getD v (0, 0))).sum := by
    rw [← List.sum_toFinset _ hch_nd]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvlt : v < W.length := (hch_mem v (List.mem_toFinset.mp hv)).1.trans hu
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvlt, Option.getD_some]
    exact card_winFinset_eq _
  rw [hcard_u, hsum_ch]

/-- Every node `v < W.length` has a unique ancestor among `rootsOf W` (or is itself a root), and
every proper subwindow of `W[u]` is contained in a unique direct child of `u`. -/
theorem exists_child_superset_of_ssubset {W : List (ℤ × ℤ)} (hnd : W.Nodup)
    (hne : ∀ w ∈ W, w.1 ≤ w.2)
    (hspan : W.Pairwise fun a b ↦ a.2 - a.1 ≤ b.2 - b.1)
    (hlam : ∀ i j : Fin W.length, Finset.NestedOrDisjoint (winFinset W[i]) (winFinset W[j]))
    {u w : ℕ} (hu : u < W.length) (hw : w < W.length) (hss : winFinset W[w] ⊂ winFinset W[u]) :
    ∃ v ∈ childrenOf W u, winFinset W[w] ⊆ winFinset (W.getD v (0, 0)) := by
  -- Strong induction on `u - w` (wait: `w` increases as we climb `parentOf`!).
  induction hn : u - w using Nat.strong_induction_on generalizing w with
  | _ d ih =>
    have hpar_some : ∃ p, parentOf W w = some p := by
      rw [parentOf_eq]
      cases h : ((List.range W.length).filter fun z ↦
          isStrictSubWin (W.getD w (0, 0)) (W.getD z (0, 0))) with
      | nil =>
        have hbad := (List.filter_eq_nil_iff.mp h) u (List.mem_range.mpr hu)
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw,
          List.getElem?_eq_getElem hu, Option.getD_some, Option.getD_some] at hbad
        exact absurd ((isStrictSubWin_eq_true_iff (hne _ (List.getElem_mem hw))
          (hne _ (List.getElem_mem hu))).mpr hss) hbad
      | cons p _ => exact ⟨p, by simp⟩
    obtain ⟨p, hp⟩ := hpar_some
    obtain ⟨hplt, hwp, hwss, hno⟩ := (parentOf_eq_some_iff hnd hne hspan hlam hw p).mp hp
    by_cases hpu : p = u
    · subst hpu
      have hmem : w ∈ childrenOf W p := by
        simp [childrenOf, hwp, hp]
      refine ⟨w, hmem, ?_⟩
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw]
    · -- `W[p]` and `W[u]` both contain nonempty `W[w]`, so one contains the other; by minimality
      -- of `p`, we must have `W[p] ⊂ W[u]`.
      have hne_w : (winFinset W[w]).Nonempty :=
        ⟨W[w].1, mem_winFinset.mpr ⟨le_rfl, hne _ (List.getElem_mem hw)⟩⟩
      have hne_pu : winFinset W[p] ≠ winFinset W[u] := by
        intro heq
        have hp1 := hne _ (List.getElem_mem hplt)
        have hu1 := hne _ (List.getElem_mem hu)
        have h1 := mem_winFinset.mp (heq ▸ mem_winFinset.mpr ⟨le_rfl, hp1⟩)
        have h2 := mem_winFinset.mp (heq ▸ mem_winFinset.mpr ⟨hp1, le_rfl⟩)
        have h3 := mem_winFinset.mp (heq.symm ▸ mem_winFinset.mpr ⟨le_rfl, hu1⟩)
        have h4 := mem_winFinset.mp (heq.symm ▸ mem_winFinset.mpr ⟨hu1, le_rfl⟩)
        exact hpu ((List.Nodup.getElem_inj_iff hnd).mp (Prod.ext (by omega) (by omega)))
      have hpss : winFinset W[p] ⊂ winFinset W[u] := by
        rcases Finset.nestedOrDisjoint_def.mp (hlam ⟨p, hplt⟩ ⟨u, hu⟩) with h1 | h2 | hdisj
        · exact Finset.ssubset_iff_subset_ne.mpr ⟨h1, hne_pu⟩
        · exfalso
          exact hno u hu ⟨hss, Finset.ssubset_iff_subset_ne.mpr ⟨h2, hne_pu.symm⟩⟩
        · exfalso
          obtain ⟨t, ht⟩ := hne_w
          exact Finset.disjoint_left.mp hdisj (hwss.subset ht) (hss.subset ht)
      have hpu_lt : p < u := by
        have hcard := Finset.card_lt_card hpss
        rw [card_winFinset_eq, card_winFinset_eq] at hcard
        unfold winLen at hcard
        have h1 := hne _ (List.getElem_mem hplt)
        have h2 := hne _ (List.getElem_mem hu)
        by_contra hge
        have hup : u < p := by omega
        have := List.pairwise_iff_getElem.mp hspan u p hu hplt hup
        omega
      obtain ⟨v, hv, hsub⟩ := ih (u - p) (by omega) hplt hpss rfl
      exact ⟨v, hv, hwss.subset.trans hsub⟩

/-- Every node `w < W.length` is contained in some root `r ∈ rootsOf W`. -/
theorem exists_root_superset {W : List (ℤ × ℤ)} (hnd : W.Nodup)
    (hne : ∀ w ∈ W, w.1 ≤ w.2)
    (hspan : W.Pairwise fun a b ↦ a.2 - a.1 ≤ b.2 - b.1)
    (hlam : ∀ i j : Fin W.length, Finset.NestedOrDisjoint (winFinset W[i]) (winFinset W[j]))
    {w : ℕ} (hw : w < W.length) :
    ∃ r ∈ rootsOf W, winFinset W[w] ⊆ winFinset (W.getD r (0, 0)) := by
  induction hd : W.length - w using Nat.strong_induction_on generalizing w with
  | _ d ih =>
    cases hp : parentOf W w with
    | none =>
      refine ⟨w, ?_, ?_⟩
      · simp [rootsOf, hw, hp]
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw]
    | some p =>
      obtain ⟨hplt, hwp, hwss, _⟩ := (parentOf_eq_some_iff hnd hne hspan hlam hw p).mp hp
      obtain ⟨r, hr, hsub⟩ := ih (W.length - p) (by omega) hplt rfl
      exact ⟨r, hr, hwss.subset.trans hsub⟩

/-! ### Capacity profiles `H_{K, m}` (stars-and-bars) and allocation vectors `A_{K, m}` -/

/-- All lists of `len` nonnegative integers whose sum is at most `budget`. -/
def boundedSumLists (budget : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | len + 1 =>
    (List.range (budget + 1)).flatMap fun x ↦
      (boundedSumLists (budget - x) len).map fun rest ↦ x :: rest

/-- Membership characterization of `boundedSumLists`. -/
theorem mem_boundedSumLists_iff (budget len : ℕ) (h : List ℕ) :
    h ∈ boundedSumLists budget len ↔ h.length = len ∧ h.sum ≤ budget := by
  induction len generalizing budget h with
  | zero =>
    simp only [boundedSumLists, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; simp
    · rintro ⟨rfl, _⟩; rfl
  | succ len ih =>
    simp only [boundedSumLists, List.mem_flatMap, List.mem_range, List.mem_map, ih]
    constructor
    · rintro ⟨x, hx, rest, ⟨hlen, hsum⟩, rfl⟩
      simp only [List.length_cons, List.sum_cons]; omega
    · rintro ⟨hlen, hsum⟩
      cases h with
      | nil => simp at hlen
      | cons x rest =>
        simp only [List.length_cons, List.sum_cons] at hlen hsum
        exact ⟨x, by omega, rest, ⟨by omega, by omega⟩, rfl⟩

/-- `boundedSumLists` is duplicate-free. -/
theorem nodup_boundedSumLists (budget len : ℕ) : (boundedSumLists budget len).Nodup := by
  induction len generalizing budget with
  | zero => simp [boundedSumLists]
  | succ len ih =>
    unfold boundedSumLists
    rw [List.nodup_flatMap]
    refine ⟨fun x _ ↦ (ih (budget - x)).map (fun _ _ h ↦ (List.cons.inj h).2), ?_⟩
    exact List.nodup_range.imp fun hne l hl₁ hl₂ ↦ by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl₁
      obtain ⟨_, _, heq⟩ := List.mem_map.mp hl₂
      exact hne (List.cons.inj heq).1.symm

/-- Hockey-stick identity `∑_{x=0}^K C(x + r, r) = C(K + r + 1, r + 1)`. -/
private lemma sum_choose_add (K r : ℕ) :
    ∑ x ∈ Finset.range (K + 1), Nat.choose (x + r) r = Nat.choose (K + r + 1) (r + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : K + 1 + r + 1 = (K + r + 1) + 1 := by omega
    have h2 : K + 1 + r = K + r + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ (K + r + 1) r, Nat.succ_eq_add_one]
    omega

/-- Exact stars-and-bars count of `boundedSumLists budget len`: `C(budget + len, len)`. -/
theorem length_boundedSumLists (budget len : ℕ) :
    (boundedSumLists budget len).length = Nat.choose (budget + len) len := by
  induction len generalizing budget with
  | zero => simp [boundedSumLists]
  | succ len ih =>
    unfold boundedSumLists
    rw [List.length_flatMap]
    have hmap : ((List.range (budget + 1)).map fun x ↦
        ((boundedSumLists (budget - x) len).map fun rest ↦ x :: rest).length) =
        (List.range (budget + 1)).map fun x ↦ Nat.choose ((budget - x) + len) len := by
      refine List.map_congr_left fun x _ ↦ ?_
      rw [List.length_map, ih]
    rw [hmap]
    have hsum : ((List.range (budget + 1)).map fun x ↦ Nat.choose ((budget - x) + len) len).sum =
        ∑ x ∈ Finset.range (budget + 1), Nat.choose ((budget - x) + len) len := by
      rw [← List.sum_toFinset _ List.nodup_range]
      congr 1; ext x; simp
    rw [hsum]
    have hrev : ∑ x ∈ Finset.range (budget + 1), Nat.choose ((budget - x) + len) len =
        ∑ y ∈ Finset.range (budget + 1), Nat.choose (y + len) len := by
      refine Finset.sum_bij (fun x _ ↦ budget - x) ?_ ?_ ?_ ?_
      · intro x hx; rw [Finset.mem_range] at hx ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
      · intro y hy; rw [Finset.mem_range] at hy
        exact ⟨budget - y, Finset.mem_range.mpr (by omega), by omega⟩
      · intro x _; rfl
    rw [hrev, sum_choose_add, add_assoc]

/-- The full set of capacity profiles `H_{K, m}` (`main.tex:637`). -/
def capProfiles (K m : ℕ) : List (List ℕ) :=
  boundedSumLists K (m + 1)

/-- Membership in `capProfiles K m`: length `m + 1` and sum `≤ K`. -/
theorem mem_capProfiles_iff (K m : ℕ) (h : List ℕ) :
    h ∈ capProfiles K m ↔ h.length = m + 1 ∧ h.sum ≤ K :=
  mem_boundedSumLists_iff K (m + 1) h

/-- `capProfiles K m` is duplicate-free. -/
theorem nodup_capProfiles (K m : ℕ) : (capProfiles K m).Nodup :=
  nodup_boundedSumLists K (m + 1)

/-- **Stars-and-bars count (`main.tex:639`)**: `|H_{K, m}| = Nat.choose (K + m + 1) (m + 1)`. -/
theorem length_capProfiles (K m : ℕ) :
    (capProfiles K m).length = Nat.choose (K + m + 1) (m + 1) :=
  length_boundedSumLists K (m + 1)

/-- Elementary upper bound `Nat.choose (K + r) r ≤ (K + 1) ^ r`. -/
theorem choose_add_le_pow (K r : ℕ) : Nat.choose (K + r) r ≤ (K + 1) ^ r := by
  induction r generalizing K with
  | zero => simp
  | succ r ih =>
    have h1 : Nat.choose (K + (r + 1)) (r + 1) =
        ∑ x ∈ Finset.range (K + 1), Nat.choose (x + r) r := by
      have := sum_choose_add K r
      have heq : K + r + 1 = K + (r + 1) := by omega
      rw [← heq, this]
    rw [h1, pow_succ']
    calc ∑ x ∈ Finset.range (K + 1), Nat.choose (x + r) r
        ≤ ∑ _x ∈ Finset.range (K + 1), (K + 1) ^ r := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hxr : x ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
          exact (ih x).trans (Nat.pow_le_pow_left (Nat.add_le_add_right hxr 1) r)
      _ = (K + 1) * (K + 1) ^ r := by simp

/-- Enumerates all allocation vectors `a` of length `caps.length` with `a[i] ≤ caps[i]` and
`a.sum = target` (`main.tex:680–681`). -/
def boundedAllocLists : List ℕ → ℕ → List (List ℕ)
  | [], target => if target = 0 then [[]] else []
  | c :: cs, target =>
    (List.range (min c target + 1)).flatMap fun a ↦
      (boundedAllocLists cs (target - a)).map fun rest ↦ a :: rest

/-- Nil equation lemma for `boundedAllocLists`. -/
theorem boundedAllocLists_nil (target : ℕ) :
    boundedAllocLists [] target = if target = 0 then [[]] else [] := by
  unfold boundedAllocLists; rfl

/-- Cons equation lemma for `boundedAllocLists`. -/
theorem boundedAllocLists_cons (c : ℕ) (cs : List ℕ) (target : ℕ) :
    boundedAllocLists (c :: cs) target =
      (List.range (min c target + 1)).flatMap fun a ↦
        (boundedAllocLists cs (target - a)).map fun rest ↦ a :: rest := by
  rw [boundedAllocLists]

/-- Membership characterization of `boundedAllocLists`. -/
theorem mem_boundedAllocLists_iff (caps : List ℕ) (target : ℕ) (a : List ℕ) :
    a ∈ boundedAllocLists caps target ↔
      a.length = caps.length ∧
      (∀ (i : ℕ) (ha : i < a.length) (hc : i < caps.length), a[i] ≤ caps[i]) ∧
      a.sum = target := by
  induction caps generalizing target a with
  | nil =>
    unfold boundedAllocLists
    split_ifs with ht
    · subst ht
      simp only [List.mem_singleton, List.length_nil, List.length_eq_zero_iff]
      constructor
      · rintro rfl; exact ⟨rfl, fun _ h _ ↦ absurd h (Nat.not_lt_zero _), rfl⟩
      · rintro ⟨rfl, _, _⟩; rfl
    · simp only [List.not_mem_nil, false_iff, List.length_nil, List.length_eq_zero_iff]
      rintro ⟨rfl, _, hsum⟩; exact ht hsum.symm
  | cons c cs ih =>
    simp only [boundedAllocLists, List.mem_flatMap, List.mem_range, List.mem_map, ih]
    constructor
    · rintro ⟨x, hx, rest, ⟨hlen, hle, hsum⟩, rfl⟩
      refine ⟨by simp [hlen], fun i ha hc ↦ ?_, by simp; omega⟩
      cases i with
      | zero => simp; omega
      | succ i' => exact hle i' (by simpa using ha) (by simpa using hc)
    · rintro ⟨hlen, hle, hsum⟩
      cases a with
      | nil => simp at hlen
      | cons x rest =>
        simp only [List.length_cons, List.sum_cons] at hlen hsum
        have hx0 : x ≤ c := hle 0 (Nat.succ_pos _) (Nat.succ_pos _)
        refine ⟨x, by omega, rest, ⟨by omega, fun i ha hc ↦ ?_, by omega⟩, rfl⟩
        exact hle (i + 1) (Nat.succ_lt_succ ha) (Nat.succ_lt_succ hc)

/-- Bound on the number of job allocation vectors `A_{K, m} ≤ (target + 1) ^ caps.length`
(`main.tex:734`). -/
theorem length_boundedAllocLists_le (caps : List ℕ) (target : ℕ) :
    (boundedAllocLists caps target).length ≤ (target + 1) ^ caps.length := by
  induction caps generalizing target with
  | nil => unfold boundedAllocLists; split_ifs <;> simp
  | cons c cs ih =>
    unfold boundedAllocLists
    rw [List.length_flatMap, List.length_cons, pow_succ']
    have hsum : ((List.range (min c target + 1)).map fun x ↦
        ((boundedAllocLists cs (target - x)).map fun rest ↦ x :: rest).length).sum ≤
        (min c target + 1) * (target + 1) ^ cs.length := by
      have hlen : (List.range (min c target + 1)).length = min c target + 1 := List.length_range
      calc ((List.range (min c target + 1)).map fun x ↦
              ((boundedAllocLists cs (target - x)).map fun rest ↦ x :: rest).length).sum
          ≤ ((List.range (min c target + 1)).map fun _ ↦ (target + 1) ^ cs.length).sum := by
            refine List.sum_le_sum fun x _ ↦ ?_
            rw [List.length_map]
            exact (ih (target - x)).trans
              (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.sub_le target x) 1) _)
        _ = (min c target + 1) * (target + 1) ^ cs.length := by
            rw [List.map_const', List.sum_replicate, smul_eq_mul, hlen]
    exact hsum.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.min_le_right c target) 1))

/-! ### Profile operations and Section 4 bottom-up dynamic program -/

/-- Profile `e^{(a)} = (0, ..., 0, a)` representing `a` freshly reserved empty active slots of
capacity `m` (`main.tex:652`). -/
def emptySlotProfile (m a : ℕ) : List ℕ :=
  List.replicate m 0 ++ [a]

/-- Equation lemma for `emptySlotProfile`. -/
theorem emptySlotProfile_eq (m a : ℕ) : emptySlotProfile m a = List.replicate m 0 ++ [a] := by
  unfold emptySlotProfile; rfl

/-- Length and sum of `emptySlotProfile m a`. -/
theorem emptySlotProfile_spec (m a : ℕ) :
    (emptySlotProfile m a).length = m + 1 ∧ (emptySlotProfile m a).sum = a ∧
    ∀ c ≤ m, (emptySlotProfile m a).getD c 0 = if c = m then a else 0 := by
  refine ⟨by simp [emptySlotProfile], by simp [emptySlotProfile], fun c hc ↦ ?_⟩
  unfold emptySlotProfile
  rw [List.getD_eq_getElem?_getD]
  by_cases hcm : c = m
  · subst hcm; simp
  · have hlt : c < m := by omega
    rw [List.getElem?_append_left (by simp [hlt])]
    simp [hlt, hcm]

/-- Componentwise addition of two capacity profiles (`main.tex:662`). -/
def addProfiles (a b : List ℕ) : List ℕ :=
  List.zipWith (· + ·) a b

/-- Equation lemma for `addProfiles`. -/
theorem addProfiles_eq (a b : List ℕ) : addProfiles a b = List.zipWith (· + ·) a b := by
  unfold addProfiles; rfl

/-- Length, entries, and sum of `addProfiles a b` when `a.length = b.length`. -/
theorem addProfiles_spec {a b : List ℕ} (hlen : a.length = b.length) :
    (addProfiles a b).length = a.length ∧
    (addProfiles a b).sum = a.sum + b.sum ∧
    ∀ c < a.length, (addProfiles a b).getD c 0 = a.getD c 0 + b.getD c 0 := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [addProfiles]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      have hxy : xs.length = ys.length := by simpa using hlen
      obtain ⟨_, hs, hg⟩ := ih hxy
      refine ⟨by simp [addProfiles, hxy], ?_, fun c hc ↦ ?_⟩
      · unfold addProfiles at hs ⊢
        simp only [List.zipWith_cons_cons, List.sum_cons, hs]
        omega
      · cases c with
        | zero => simp [addProfiles]
        | succ c' => simpa [addProfiles] using hg c' (by simpa using hc)

/-- Updates residual-capacity profile `h = (h_0, ..., h_m)` after scheduling a job via allocation
vector `a = (a_1, ..., a_m)` (`main.tex:683`). -/
def applyAlloc (h a : List ℕ) : List ℕ :=
  (List.range h.length).map fun c ↦
    if c = 0 then h.getD 0 0 + a.getD 0 0
    else h.getD c 0 - a.getD (c - 1) 0 + a.getD c 0

/-- Equation lemma for `applyAlloc`. -/
theorem applyAlloc_eq (h a : List ℕ) :
    applyAlloc h a =
      (List.range h.length).map fun c ↦
        if c = 0 then h.getD 0 0 + a.getD 0 0
        else h.getD c 0 - a.getD (c - 1) 0 + a.getD c 0 := by
  unfold applyAlloc; rfl

/-- Length, entries, and total-slot conservation of `applyAlloc h a`. -/
theorem applyAlloc_spec {m : ℕ} {h a : List ℕ} (hh : h.length = m + 1) (ha : a.length = m)
    (hle : ∀ c < m, a.getD c 0 ≤ h.getD (c + 1) 0) :
    (applyAlloc h a).length = m + 1 ∧
    (applyAlloc h a).sum = h.sum ∧
    (applyAlloc h a).getD 0 0 = h.getD 0 0 + a.getD 0 0 ∧
    ∀ c, 1 ≤ c → c ≤ m →
      (applyAlloc h a).getD c 0 = h.getD c 0 - a.getD (c - 1) 0 + a.getD c 0 := by
  have hlen : (applyAlloc h a).length = m + 1 := by simp [applyAlloc, hh]
  have hget : ∀ c ≤ m, (applyAlloc h a).getD c 0 =
      if c = 0 then h.getD 0 0 + a.getD 0 0
      else h.getD c 0 - a.getD (c - 1) 0 + a.getD c 0 := by
    intro c hc
    unfold applyAlloc
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp
  have hsum_pref : ∀ k, 1 ≤ k → k ≤ m + 1 →
      ((List.range k).map fun c ↦
        if c = 0 then h.getD 0 0 + a.getD 0 0
        else h.getD c 0 - a.getD (c - 1) 0 + a.getD c 0).sum =
      ((List.range k).map fun c ↦ h.getD c 0).sum + a.getD (k - 1) 0 := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append,
          ih (by omega) (by omega)]
        simp only [List.map_singleton, List.sum_singleton, hk0, ↓reduceIte, Nat.add_sub_cancel]
        have hstep : a.getD (k - 1) 0 ≤ h.getD k 0 := by
          have := hle (k - 1) (by omega)
          rwa [Nat.sub_add_cancel (by omega)] at this
        omega
  have hrange_h : ((List.range (m + 1)).map fun c ↦ h.getD c 0) = h := by
    refine List.ext_getElem (by simp [hh]) fun i h1 h2 ↦ ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  have hsum : (applyAlloc h a).sum = h.sum := by
    unfold applyAlloc
    rw [hh, hsum_pref (m + 1) (Nat.succ_pos _) le_rfl, hrange_h, Nat.add_sub_cancel]
    have ha_m : a.getD m 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [ha_m, add_zero]
  refine ⟨hlen, hsum, by simpa using hget 0 (Nat.zero_le m), fun c hc1 hcm ↦ ?_⟩
  have hne : c ≠ 0 := by omega
  simpa [hne] using hget c hcm

/-- Inserts or updates `(h, val)` in a profile-value table keeping the maximum value per profile. -/
def mergeProfileEntry (acc : List (List ℕ × ℕ)) (entry : List ℕ × ℕ) : List (List ℕ × ℕ) :=
  if acc.any fun p ↦ p.1 == entry.1 then
    acc.map fun p ↦ if p.1 == entry.1 then (p.1, max p.2 entry.2) else p
  else
    acc ++ [entry]

/-- Equation lemma for `mergeProfileEntry`. -/
theorem mergeProfileEntry_eq (acc : List (List ℕ × ℕ)) (entry : List ℕ × ℕ) :
    mergeProfileEntry acc entry =
      if acc.any fun p ↦ p.1 == entry.1 then
        acc.map fun p ↦ if p.1 == entry.1 then (p.1, max p.2 entry.2) else p
      else
        acc ++ [entry] := by
  unfold mergeProfileEntry; rfl

/-- Deduplicates a profile-value list keeping the maximum weight for each capacity profile. -/
def mergeProfileTable (l : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  l.foldl mergeProfileEntry []

/-- Equation lemma for `mergeProfileTable`. -/
theorem mergeProfileTable_eq (l : List (List ℕ × ℕ)) :
    mergeProfileTable l = l.foldl mergeProfileEntry [] := by
  unfold mergeProfileTable; rfl

/-- Every entry in `mergeProfileEntry acc entry` came from `acc` or equals `entry`. -/
theorem mergeProfileEntry_mem_subset (acc : List (List ℕ × ℕ)) (entry : List ℕ × ℕ)
    {p : List ℕ × ℕ} (hp : p ∈ mergeProfileEntry acc entry) :
    p ∈ acc ∨ p = entry := by
  unfold mergeProfileEntry at hp
  split_ifs at hp with hany
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    split_ifs with heq
    · have hqeq : q.1 = entry.1 := beq_iff_eq.mp heq
      rcases le_total q.2 entry.2 with hle | hle
      · right; rw [max_eq_right hle, hqeq]
      · left; rw [max_eq_left hle]; exact hq
    · exact Or.inl hq
  · rcases List.mem_append.mp hp with hp1 | hp2
    · exact Or.inl hp1
    · rw [List.mem_singleton] at hp2; exact Or.inr hp2

/-- `mergeProfileTable l` has duplicate-free profile keys. -/
theorem mergeProfileTable_nodup (l : List (List ℕ × ℕ)) :
    ((mergeProfileTable l).map Prod.fst).Nodup := by
  have hstep : ∀ (acc : List (List ℕ × ℕ)) (entry : List ℕ × ℕ),
      (acc.map Prod.fst).Nodup → ((mergeProfileEntry acc entry).map Prod.fst).Nodup := by
    intro acc entry hnd
    unfold mergeProfileEntry
    split_ifs with hany
    · have heq : ((acc.map fun p ↦ if p.1 == entry.1 then (p.1, max p.2 entry.2) else p).map
          Prod.fst) = acc.map Prod.fst := by
        rw [List.map_map]
        refine List.map_congr_left fun p _ ↦ ?_
        dsimp only [Function.comp_def]; split_ifs <;> rfl
      rwa [heq]
    · rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨hnd, List.nodup_singleton _, fun a ha b hb heq ↦ ?_⟩
      rw [List.mem_singleton] at hb; subst hb; subst heq
      obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp ha
      exact hany (List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr hpeq⟩)
  have haux : ∀ (xs acc : List (List ℕ × ℕ)), (acc.map Prod.fst).Nodup →
      ((xs.foldl mergeProfileEntry acc).map Prod.fst).Nodup := by
    intro xs
    induction xs with
    | nil => intro acc h; exact h
    | cons x rest ih => intro acc h; exact ih _ (hstep acc x h)
  exact haux l [] List.nodup_nil

/-- Every `(h, v) ∈ mergeProfileTable l` is an actual element of `l`. -/
theorem mergeProfileTable_subset {l : List (List ℕ × ℕ)} {p : List ℕ × ℕ}
    (hp : p ∈ mergeProfileTable l) : p ∈ l := by
  have haux : ∀ (xs acc : List (List ℕ × ℕ)),
      p ∈ xs.foldl mergeProfileEntry acc → p ∈ acc ∨ p ∈ xs := by
    intro xs
    induction xs with
    | nil => intro acc h; exact Or.inl h
    | cons x rest ih =>
      intro acc h
      rcases ih (mergeProfileEntry acc x) h with h1 | h2
      · rcases mergeProfileEntry_mem_subset acc x h1 with ha | rfl
        · exact Or.inl ha
        · exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ h2)
  rcases haux l [] hp with h | h
  · simp at h
  · exact h

/-- Every `(h, v) ∈ l` is dominated by an entry `(h, v') ∈ mergeProfileTable l` with `v ≤ v'`. -/
theorem exists_ge_mem_mergeProfileTable {l : List (List ℕ × ℕ)} {h : List ℕ} {v : ℕ}
    (hmem : (h, v) ∈ l) : ∃ v', (h, v') ∈ mergeProfileTable l ∧ v ≤ v' := by
  have hge_ex : ∀ (acc : List (List ℕ × ℕ)) (entry : List ℕ × ℕ) (s : List ℕ) (w : ℕ),
      (s, w) ∈ acc → ∃ w', (s, w') ∈ mergeProfileEntry acc entry ∧ w ≤ w' := by
    intro acc entry s w hsw
    unfold mergeProfileEntry
    split_ifs with hany
    · refine ⟨if s == entry.1 then max w entry.2 else w, ?_, by split_ifs <;> omega⟩
      exact List.mem_map.mpr ⟨(s, w), hsw, by split_ifs <;> rfl⟩
    · exact ⟨w, List.mem_append_left _ hsw, le_rfl⟩
  have hge_new : ∀ (acc : List (List ℕ × ℕ)) (entry : List ℕ × ℕ),
      ∃ w', (entry.1, w') ∈ mergeProfileEntry acc entry ∧ entry.2 ≤ w' := by
    intro acc entry
    unfold mergeProfileEntry
    split_ifs with hany
    · obtain ⟨q, hq, hqeq⟩ := List.any_eq_true.mp hany
      have hq1 : q.1 = entry.1 := beq_iff_eq.mp hqeq
      refine ⟨max q.2 entry.2, ?_, le_max_right _ _⟩
      refine List.mem_map.mpr ⟨q, hq, ?_⟩
      simp [hq1]
    · exact ⟨entry.2, List.mem_append_right _ (List.mem_singleton.mpr rfl), le_rfl⟩
  have hpres : ∀ (xs acc : List (List ℕ × ℕ)) (s : List ℕ) (w : ℕ),
      (s, w) ∈ acc → ∃ w', (s, w') ∈ xs.foldl mergeProfileEntry acc ∧ w ≤ w' := by
    intro xs
    induction xs with
    | nil => intro acc s w hsw; exact ⟨w, hsw, le_rfl⟩
    | cons x rest ih =>
      intro acc s w hsw
      obtain ⟨w1, hw1, hle1⟩ := hge_ex acc x s w hsw
      obtain ⟨w2, hw2, hle2⟩ := ih (mergeProfileEntry acc x) s w1 hw1
      exact ⟨w2, hw2, hle1.trans hle2⟩
  have haux : ∀ (xs acc : List (List ℕ × ℕ)),
      (h, v) ∈ xs → ∃ v', (h, v') ∈ xs.foldl mergeProfileEntry acc ∧ v ≤ v' := by
    intro xs
    induction xs with
    | nil => intro _ hm; simp at hm
    | cons x rest ih =>
      intro acc hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · obtain ⟨v1, hv1, hle1⟩ := hge_new acc (h, v)
        obtain ⟨v2, hv2, hle2⟩ := hpres rest (mergeProfileEntry acc (h, v)) h v1 hv1
        exact ⟨v2, hv2, hle1.trans hle2⟩
      · exact ih (mergeProfileEntry acc x) hrest
  exact haux l [] hmem

/-- `mergeProfileEntry` never decreases table length. -/
theorem mergeProfileEntry_length_ge (acc : List (List ℕ × ℕ)) (entry : List ℕ × ℕ) :
    acc.length ≤ (mergeProfileEntry acc entry).length := by
  unfold mergeProfileEntry; split_ifs <;> simp

/-- Combines two profile tables from disjoint subtrees keeping summed profiles of total active
slots `≤ K` (`main.tex:661–665`). -/
def combineProfileTables (K : ℕ) (t₁ t₂ : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  mergeProfileTable (t₁.flatMap fun e₁ ↦
    (t₂.filter fun e₂ ↦ decide (e₁.1.sum + e₂.1.sum ≤ K)).map fun e₂ ↦
      (addProfiles e₁.1 e₂.1, e₁.2 + e₂.2))

/-- Equation lemma for `combineProfileTables`. -/
theorem combineProfileTables_eq (K : ℕ) (t₁ t₂ : List (List ℕ × ℕ)) :
    combineProfileTables K t₁ t₂ =
      mergeProfileTable (t₁.flatMap fun e₁ ↦
        (t₂.filter fun e₂ ↦ decide (e₁.1.sum + e₂.1.sum ≤ K)).map fun e₂ ↦
          (addProfiles e₁.1 e₂.1, e₁.2 + e₂.2)) := by
  unfold combineProfileTables; rfl

/-- Processes a single job `j ∈ J(u)` across the current table `tbl` (`main.tex:672–685`): either
reject `j` (keeping `(h, v)`) or accept `j` (allocating `p_j` units across distinct slots). -/
def stepLaminarJob (j : Job) (tbl : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  let accept := tbl.flatMap fun e ↦
    (boundedAllocLists e.1.tail j.processingTime).map fun a ↦
      (applyAlloc e.1 a, e.2 + j.weight)
  mergeProfileTable (tbl ++ accept)

/-- Equation lemma for `stepLaminarJob`. -/
theorem stepLaminarJob_eq (j : Job) (tbl : List (List ℕ × ℕ)) :
    stepLaminarJob j tbl =
      mergeProfileTable (tbl ++ tbl.flatMap fun e ↦
        (boundedAllocLists e.1.tail j.processingTime).map fun a ↦
          (applyAlloc e.1 a, e.2 + j.weight)) := by
  unfold stepLaminarJob; rfl

/-- Computes the DP table `DP_u` for node `u` given previously computed tables for nodes `< u`
(`main.tex:657–688`). -/
def processLaminarNode (jobs : List Job) (W : List (ℤ × ℤ)) (K m : ℕ)
    (tables : List (List (List ℕ × ℕ))) (u : ℕ) : List (List ℕ × ℕ) :=
  let initTbl := (List.range (min K (privateCap W u) + 1)).map fun a ↦ (emptySlotProfile m a, 0)
  let combined := (childrenOf W u).foldl
    (fun acc v ↦ combineProfileTables K acc (tables.getD v [])) initTbl
  let nodeJobs := jobs.filter fun j ↦
    decide (j.processingTime ≤ K) && decide ((j.release, j.deadline) = W.getD u (0, 0))
  nodeJobs.foldl (fun acc j ↦ stepLaminarJob j acc) combined

/-- Equation lemma for `processLaminarNode`. -/
theorem processLaminarNode_eq (jobs : List Job) (W : List (ℤ × ℤ)) (K m : ℕ)
    (tables : List (List (List ℕ × ℕ))) (u : ℕ) :
    processLaminarNode jobs W K m tables u =
      let initTbl := (List.range (min K (privateCap W u) + 1)).map fun a ↦
        (emptySlotProfile m a, 0)
      let combined := (childrenOf W u).foldl
        (fun acc v ↦ combineProfileTables K acc (tables.getD v [])) initTbl
      let nodeJobs := jobs.filter fun j ↦
        decide (j.processingTime ≤ K) && decide ((j.release, j.deadline) = W.getD u (0, 0))
      nodeJobs.foldl (fun acc j ↦ stepLaminarJob j acc) combined := by
  unfold processLaminarNode; rfl

/-- Bottom-up list of node DP tables `[DP_0, ..., DP_{U-1}]` for the laminar forest `W`. -/
def laminarNodeTables (jobs : List Job) (W : List (ℤ × ℤ)) (K m : ℕ) :
    List (List (List ℕ × ℕ)) :=
  (List.range W.length).foldl
    (fun tables u ↦ tables ++ [processLaminarNode jobs W K m tables u]) []

/-- Prefix of `laminarNodeTables` after processing nodes `0, ..., k - 1`. -/
def laminarNodeTablesPrefix (jobs : List Job) (W : List (ℤ × ℤ)) (K m k : ℕ) :
    List (List (List ℕ × ℕ)) :=
  (List.range k).foldl
    (fun tables u ↦ tables ++ [processLaminarNode jobs W K m tables u]) []

/-- Base equation `k = 0` for `laminarNodeTablesPrefix`. -/
theorem laminarNodeTablesPrefix_zero (jobs : List Job) (W : List (ℤ × ℤ)) (K m : ℕ) :
    laminarNodeTablesPrefix jobs W K m 0 = [] := by
  simp [laminarNodeTablesPrefix]

/-- Step equation `k → k + 1` for `laminarNodeTablesPrefix`. -/
theorem laminarNodeTablesPrefix_succ (jobs : List Job) (W : List (ℤ × ℤ)) (K m k : ℕ) :
    laminarNodeTablesPrefix jobs W K m (k + 1) =
      laminarNodeTablesPrefix jobs W K m k ++
        [processLaminarNode jobs W K m (laminarNodeTablesPrefix jobs W K m k) k] := by
  unfold laminarNodeTablesPrefix
  rw [List.range_succ, List.foldl_append]; simp

/-- Length of `laminarNodeTablesPrefix` equals `k`. -/
theorem length_laminarNodeTablesPrefix (jobs : List Job) (W : List (ℤ × ℤ)) (K m k : ℕ) :
    (laminarNodeTablesPrefix jobs W K m k).length = k := by
  induction k with
  | zero => simp [laminarNodeTablesPrefix_zero]
  | succ k ih => rw [laminarNodeTablesPrefix_succ, List.length_append, List.length_singleton, ih]

/-- `laminarNodeTables` equals `laminarNodeTablesPrefix` at `k = W.length`. -/
theorem laminarNodeTables_eq_prefix (jobs : List Job) (W : List (ℤ × ℤ)) (K m : ℕ) :
    laminarNodeTables jobs W K m = laminarNodeTablesPrefix jobs W K m W.length := by
  unfold laminarNodeTables laminarNodeTablesPrefix; rfl

/-- Dummy-root DP table `DP_r` combining all forest roots (`main.tex:689`). -/
def laminarRootTable (jobs : List Job) (W : List (ℤ × ℤ)) (K m : ℕ) : List (List ℕ × ℕ) :=
  let tables := laminarNodeTables jobs W K m
  (rootsOf W).foldl (fun acc v ↦ combineProfileTables K acc (tables.getD v []))
    [(emptySlotProfile m 0, 0)]

/-- Equation lemma for `laminarRootTable`. -/
theorem laminarRootTable_eq (jobs : List Job) (W : List (ℤ × ℤ)) (K m : ℕ) :
    laminarRootTable jobs W K m =
      (rootsOf W).foldl
        (fun acc v ↦ combineProfileTables K acc ((laminarNodeTables jobs W K m).getD v []))
        [(emptySlotProfile m 0, 0)] := by
  unfold laminarRootTable; rfl

/-- Complete Section 4 bottom-up dynamic program computing the exact maximum weighted throughput
on a laminar family of intervals (`main.tex:689`). -/
def laminarDP (jobs : List Job) (K m : ℕ) : ℕ :=
  let m' := min m jobs.length
  if m' = 0 || K = 0 then 0
  else
    let W := sortedWindows jobs
    (laminarRootTable jobs W K m').foldl (fun best p ↦ max best p.2) 0

/-- Unfolding equation for `laminarDP` when `0 < min m jobs.length` and `0 < K`. -/
theorem laminarDP_eq_of_pos (jobs : List Job) (K m : ℕ)
    (hm : 0 < min m jobs.length) (hK : 0 < K) :
    laminarDP jobs K m =
      (laminarRootTable jobs (sortedWindows jobs) K (min m jobs.length)).foldl
        (fun best p ↦ max best p.2) 0 := by
  unfold laminarDP
  dsimp only
  have hf : (decide (min m jobs.length = 0) || decide (K = 0)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [hf, Bool.false_eq_true, ↓reduceIte]

/-- `laminarDP` vanishes when `min m jobs.length = 0` or `K = 0`. -/
theorem laminarDP_eq_zero_of_zero (jobs : List Job) (K m : ℕ)
    (h : min m jobs.length = 0 ∨ K = 0) :
    laminarDP jobs K m = 0 := by
  unfold laminarDP
  dsimp only
  have ht : (decide (min m jobs.length = 0) || decide (K = 0)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; exact h
  simp only [ht, ↓reduceIte]

end Papers.arxiv_2608_29418
