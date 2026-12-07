module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey M. White, Kevin A. Wortman,
   "Divide-and-Conquer 3D Convex Hulls on the GPU", arXiv:1205.1171,
   https://arxiv.org/abs/1205.1171. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1205_1171.Defs

/-!
# Array-Based Doubly Linked Lists, `act()`, and Pointer-vs-Array Simulation

Formalizes Section 3 and Figures `point_datatypes`, `point_lists`, `act_functions`, and
`time_calculations` (`main.tex:70–186`) of Jeffrey M. White and Kevin A. Wortman,
*"Divide-and-Conquer 3D Convex Hulls on the GPU"* (`arXiv:1205.1171`).

## Main definitions

- `PointerNode`, `PointerStore`, `pointerAct`, `relocatePointArray`: abstract pointer-addressed
  doubly linked list modeling the CPU `struct Point` with `Point *prev, *next` and `point->act()`
  (`main.tex:74–79`, `main.tex:126–143`).
- `arrayEventTime`, `pointerEventTime`: event-time lookup `time(P[idx].prev, idx, P[idx].next)`
  versus `time(p->prev, p, p->next)` (`main.tex:172–181`, Figure `time_calculations`).

## Main results

- `act_preserves_pos` and `act_eq_of_ne_neighbors`: `act P i` preserves all 3D coordinates and
  mutates only the stored neighbors `P[i].prev` and `P[i].next` (enabling disjoint-slice GPU
  memory isolation in `act_frame_slice`).
- `act_delete`: deleting an interior active vertex `i` from `pref ++ [p, i, q] ++ suff` yields a
  valid doubly linked chain `pref ++ [p, q] ++ suff` with `i` detached between `p` and `q`.
- `act_insert`: inserting a detached vertex `i` between adjacent `p, q` in `pref ++ [p, q] ++ suff`
  restores the doubly linked chain `pref ++ [p, i, q] ++ suff`.
- `act_involutive_of_interior` and `act_involutive_of_detached`: `act (act P i) i = P`.
- `relocate_act` and `relocate_eventTime`: exact simulation between CPU pointer-based `act()` /
  `time()` and GPU integer-indexed array `act()` / `time()`.
-/

public section

namespace Papers.arxiv_1205_1171

/-! ### 1. Locality and Coordinate Preservation of `act()` (`main.tex:149–164`) -/

/-- `act P i` preserves the 3D Euclidean coordinates of every point in the array `P`. -/
public theorem act_preserves_pos {n : ℕ} (P : PointArray n) (i j : Fin n) :
    (act P i j).pos = (P j).pos := by
  cases hp : (P i).prev with
  | none =>
      rw [act_of_prev_none P hp]
  | some p =>
      cases hq : (P i).next with
      | none =>
          rw [act_of_next_none P hq]
      | some q =>
          rw [act_of_prev_next P hp hq]
          split_ifs
          · by_cases hjq : j = q
            · subst hjq
              simp only [setPrev_self]
              by_cases hqp : j = p
              · subst hqp; simp
              · simp [hqp]
            · simp only [setPrev_of_ne _ hjq]
              by_cases hjp : j = p
              · subst hjp; simp
              · simp [hjp]
          · by_cases hjq : j = q
            · subst hjq
              simp only [setPrev_self]
              by_cases hqp : j = p
              · subst hqp; simp
              · simp [hqp]
            · simp only [setPrev_of_ne _ hjq]
              by_cases hjp : j = p
              · subst hjp; simp
              · simp [hjp]

/-- `act P i` leaves every array entry `j` outside `{P[i].prev, P[i].next}` completely unchanged. -/
public theorem act_eq_of_ne_neighbors {n : ℕ} (P : PointArray n) {i j : Fin n}
    (hp : (P i).prev ≠ some j) (hq : (P i).next ≠ some j) :
    act P i j = P j := by
  cases hpr : (P i).prev with
  | none => rw [act_of_prev_none P hpr]
  | some p =>
      cases hnx : (P i).next with
      | none => rw [act_of_next_none P hnx]
      | some q =>
          have hjp : j ≠ p := fun h ↦ hp (by rw [hpr, h])
          have hjq : j ≠ q := fun h ↦ hq (by rw [hnx, h])
          rw [act_of_prev_next P hpr hnx]
          split_ifs <;> simp [hjq, hjp]

/-- Disjoint-slice memory isolation for `act`: if `P[i].prev` and `P[i].next` lie in `[lo, hi)`,
then `act P i` leaves every array index outside `[lo, hi)` bit-for-bit unchanged. -/
public theorem act_frame_slice {n : ℕ} (P : PointArray n) {i : Fin n} {lo hi : ℕ}
    (hprev : ∀ p, (P i).prev = some p → lo ≤ p.val ∧ p.val < hi)
    (hnext : ∀ q, (P i).next = some q → lo ≤ q.val ∧ q.val < hi)
    {j : Fin n} (hj : j.val < lo ∨ hi ≤ j.val) :
    act P i j = P j := by
  apply act_eq_of_ne_neighbors
  · intro hp
    have := hprev j hp
    omega
  · intro hq
    have := hnext j hq
    omega

/-! ### 2. Doubly Linked Chain Helpers and `act` Insert / Delete / Involution Theorems -/

private lemma chain_of_append_left {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).IsChain R) : l₁.IsChain R := by
  induction l₁ with
  | nil => exact List.IsChain.nil
  | cons a t ih =>
      cases t with
      | nil => exact List.IsChain.singleton a
      | cons b t' =>
          simp only [List.cons_append, List.isChain_cons_cons] at h ⊢
          exact ⟨h.1, ih h.2⟩

private lemma chain_of_append_right {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).IsChain R) : l₂.IsChain R := by
  induction l₁ with
  | nil => simpa using h
  | cons a t ih =>
      simp only [List.cons_append] at h
      exact ih (List.IsChain.tail h)

private lemma chain_append_iff {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α} :
    (l₁ ++ l₂).IsChain R ↔
      l₁.IsChain R ∧ l₂.IsChain R ∧
        ∀ (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []), R (l₁.getLast h₁) (l₂.head h₂) := by
  induction l₁ with
  | nil =>
      simp
  | cons a t ih =>
      cases t with
      | nil =>
          cases l₂ with
          | nil => simp
          | cons b t₂ => simp [and_comm]
      | cons b t' =>
          rw [List.cons_append, List.cons_append, List.isChain_cons_cons, List.isChain_cons_cons]
          have ih' : ((b :: t') ++ l₂).IsChain R ↔
              (b :: t').IsChain R ∧ l₂.IsChain R ∧
                ∀ (h₁ : b :: t' ≠ []) (h₂ : l₂ ≠ []), R ((b :: t').getLast h₁) (l₂.head h₂) := ih
          rw [List.cons_append] at ih'
          rw [ih']
          constructor
          · rintro ⟨hab, ht, hl₂, hlink⟩
            refine ⟨⟨hab, ht⟩, hl₂, ?_⟩
            intro _ h₂
            simpa using hlink (List.cons_ne_nil b t') h₂
          · rintro ⟨⟨hab, ht⟩, hl₂, hlink⟩
            refine ⟨hab, ht, hl₂, ?_⟩
            intro _ h₂
            simpa using hlink (List.cons_ne_nil a (b :: t')) h₂

private lemma chain_congr_mem {α : Type*} {R₁ R₂ : α → α → Prop} {l : List α}
    (h : l.IsChain R₁) (hEq : ∀ a ∈ l, ∀ b ∈ l, R₁ a b → R₂ a b) :
    l.IsChain R₂ := by
  induction l with
  | nil => exact List.IsChain.nil
  | cons a t ih =>
      cases t with
      | nil => exact List.IsChain.singleton a
      | cons b t' =>
          rw [List.isChain_cons_cons] at h ⊢
          refine ⟨hEq a (by simp) b (by simp) h.1, ih h.2 ?_⟩
          intro x hx y hy
          exact hEq x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)

private lemma interior_links_of_chain {n : ℕ} {P : PointArray n}
    {pref suff : List (Fin n)} {p i q : Fin n}
    (h : IsDoublyLinkedChain P (pref ++ [p, i, q] ++ suff)) :
    (P p).next = some i ∧ (P i).prev = some p ∧ (P i).next = some q ∧ (P q).prev = some i ∧
    p ≠ i ∧ i ≠ q ∧ p ≠ q := by
  rw [isDoublyLinkedChain_iff] at h
  rcases h with ⟨hnodup, hchain, _, _⟩
  have hmid : ([p, i, q] : List (Fin n)).IsChain
      (fun u v ↦ (P u).next = some v ∧ (P v).prev = some u) := by
    have h1 := chain_of_append_left hchain
    exact chain_of_append_right h1
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hmid
  have hnd : ([p, i, q] : List (Fin n)).Nodup := by
    have hsub : List.Sublist [p, i, q] (pref ++ [p, i, q] ++ suff) := by
      rw [List.append_assoc]
      exact (List.sublist_append_left [p, i, q] suff).trans (List.sublist_append_right pref _)
    exact hnodup.sublist hsub
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  exact ⟨hmid.1.1, hmid.1.2, hmid.2.1, hmid.2.2, hnd.1.1, hnd.2.1, hnd.1.2⟩

/-- Deletion correctness of `act()` (`main.tex:157–163`): when `i` is an interior active vertex in
the doubly linked hull chain `pref ++ [p, i, q] ++ suff`, `act P i` removes `i` from the active
chain (linking `p` directly to `q`) and leaves `i` detached between `p` and `q` with its stored
`prev`/`next` fields intact. -/
public theorem act_delete {n : ℕ} {P : PointArray n} {pref suff : List (Fin n)} {p i q : Fin n}
    (h : IsDoublyLinkedChain P (pref ++ [p, i, q] ++ suff)) :
    IsDetachedBetween (act P i) (pref ++ [p, q] ++ suff) i p q := by
  obtain ⟨hpnext, hiprev, hinext, hqprev, hpi, hiq, hpq⟩ := interior_links_of_chain h
  rw [isDoublyLinkedChain_iff] at h
  rcases h with ⟨hnodup, hchain, hhead, hlast⟩
  have hact_eq : act P i = setPrev (setNext P p (some q)) q (some p) := by
    rw [act_of_prev_next P hiprev hinext]
    simp [hpnext]
  have hpi_not_pref : p ∉ pref ∧ i ∉ pref ∧ q ∉ pref := by
    have hnd := hnodup
    rw [List.append_assoc, List.nodup_append] at hnd
    have hp_m : p ∈ [p, i, q] ++ suff := by simp
    have hi_m : i ∈ [p, i, q] ++ suff := by simp
    have hq_m : q ∈ [p, i, q] ++ suff := by simp
    exact ⟨fun hm ↦ hnd.2.2 p hm p hp_m rfl,
      fun hm ↦ hnd.2.2 i hm i hi_m rfl,
      fun hm ↦ hnd.2.2 q hm q hq_m rfl⟩
  have hpi_not_suff : p ∉ suff ∧ i ∉ suff ∧ q ∉ suff := by
    have hnd := hnodup
    rw [List.nodup_append] at hnd
    have hp_m : p ∈ pref ++ [p, i, q] := by simp
    have hi_m : i ∈ pref ++ [p, i, q] := by simp
    have hq_m : q ∈ pref ++ [p, i, q] := by simp
    exact ⟨fun hm ↦ hnd.2.2 p hp_m p hm rfl,
      fun hm ↦ hnd.2.2 i hi_m i hm rfl,
      fun hm ↦ hnd.2.2 q hq_m q hm rfl⟩
  have hnodup' : (pref ++ [p, q] ++ suff).Nodup := by
    have hsub : List.Sublist (pref ++ [p, q] ++ suff) (pref ++ [p, i, q] ++ suff) := by
      apply List.Sublist.append_right
      apply List.Sublist.append_left
      exact List.Sublist.cons_cons p (List.Sublist.cons i (List.Sublist.refl [q]))
    exact hnodup.sublist hsub
  have hi_not_mem' : i ∉ pref ++ [p, q] ++ suff := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨⟨hpi_not_pref.2.1, hpi.symm, hiq⟩, hpi_not_suff.2.1⟩
  have hP'_pref : ∀ u ∈ pref, act P i u = P u := by
    intro u hu
    rw [hact_eq]
    have hup : u ≠ p := fun heq ↦ hpi_not_pref.1 (heq ▸ hu)
    have huq : u ≠ q := fun heq ↦ hpi_not_pref.2.2 (heq ▸ hu)
    simp [huq, hup]
  have hP'_suff : ∀ u ∈ suff, act P i u = P u := by
    intro u hu
    rw [hact_eq]
    have hup : u ≠ p := fun heq ↦ hpi_not_suff.1 (heq ▸ hu)
    have huq : u ≠ q := fun heq ↦ hpi_not_suff.2.2 (heq ▸ hu)
    simp [huq, hup]
  have hP'_p : (act P i p).prev = (P p).prev ∧ (act P i p).next = some q := by
    rw [hact_eq]
    simp [hpq]
  have hP'_q : (act P i q).prev = some p ∧ (act P i q).next = (P q).next := by
    rw [hact_eq]
    simp [hpq.symm]
  have hP'_i : act P i i = P i := by
    rw [hact_eq]
    simp [hiq, hpi.symm]
  have hchain' : (pref ++ [p, q] ++ suff).IsChain
      (fun u v ↦ (act P i u).next = some v ∧ (act P i v).prev = some u) := by
    have h1 := chain_append_iff.mp hchain
    have h2 := chain_append_iff.mp h1.1
    rw [chain_append_iff, chain_append_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · exact chain_congr_mem h2.1 (fun a ha b hb hr ↦ by rw [hP'_pref a ha, hP'_pref b hb]; exact hr)
    · simp [hP'_p.2, hP'_q.1]
    · intro hpref _
      have hlink := h2.2.2 hpref (List.cons_ne_nil p [i, q])
      simp only [List.head_cons] at hlink ⊢
      rw [hP'_pref _ (List.getLast_mem hpref), hP'_p.1]
      exact hlink
    · exact chain_congr_mem h1.2.1
        (fun a ha b hb hr ↦ by rw [hP'_suff a ha, hP'_suff b hb]; exact hr)
    · intro _ hsuff
      have hne1 : pref ++ [p, i, q] ≠ [] := by simp
      have hlink := h1.2.2 hne1 hsuff
      have hlast1 : (pref ++ [p, i, q]).getLast hne1 = q := by
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil p [i, q])]; rfl
      have hlast2 : (pref ++ [p, q]).getLast (by simp) = q := by
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil p [q])]; rfl
      rw [hlast1] at hlink
      rw [hlast2, hP'_q.2, hP'_suff _ (List.head_mem hsuff)]
      exact hlink
  have hhead' : ∀ hne : pref ++ [p, q] ++ suff ≠ [],
      (act P i ((pref ++ [p, q] ++ suff).head hne)).prev = none := by
    intro hne
    have hne_old : pref ++ [p, i, q] ++ suff ≠ [] := by simp
    have hhd := hhead hne_old
    cases pref with
    | nil =>
        simp only [List.nil_append, List.cons_append, List.head_cons] at hhd ⊢
        rw [hP'_p.1]
        exact hhd
    | cons a t =>
        simp only [List.cons_append, List.head_cons] at hhd ⊢
        rw [hP'_pref a (by simp)]
        exact hhd
  have hlast' : ∀ hne : pref ++ [p, q] ++ suff ≠ [],
      (act P i ((pref ++ [p, q] ++ suff).getLast hne)).next = none := by
    intro hne
    have hne_old : pref ++ [p, i, q] ++ suff ≠ [] := by simp
    have hlt := hlast hne_old
    cases suff with
    | nil =>
        have hl1 : (pref ++ [p, i, q] ++ []).getLast hne_old = q := by
          simp [List.getLast_append_of_ne_nil]
        have hl2 : (pref ++ [p, q] ++ []).getLast hne = q := by
          simp [List.getLast_append_of_ne_nil]
        rw [hl1] at hlt
        rw [hl2, hP'_q.2]
        exact hlt
    | cons a t =>
        have hl1 : (pref ++ [p, i, q] ++ a :: t).getLast hne_old = (a :: t).getLast (by simp) :=
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil a t)
        have hl2 : (pref ++ [p, q] ++ a :: t).getLast hne = (a :: t).getLast (by simp) :=
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil a t)
        rw [hl1] at hlt
        rw [hl2, hP'_suff _ (List.getLast_mem (List.cons_ne_nil a t))]
        exact hlt
  rw [isDetachedBetween_iff]
  refine ⟨?_, hi_not_mem', ?_, ?_, pref, suff, rfl⟩
  · rw [isDoublyLinkedChain_iff]
    exact ⟨hnodup', hchain', hhead', hlast'⟩
  · rw [hP'_i]; exact hiprev
  · rw [hP'_i]; exact hinext

/-- Insertion correctness of `act()` (`main.tex:150–156`): when `i` is detached between adjacent
active nodes `p` and `q` in `L = pref ++ [p, q] ++ suff`, `act P i` inserts `i` between `p` and
`q`, yielding a valid doubly linked chain `pref ++ [p, i, q] ++ suff`. -/
public theorem act_insert {n : ℕ} {P : PointArray n} {pref suff : List (Fin n)} {i p q : Fin n}
    (h : IsDetachedBetween P (pref ++ [p, q] ++ suff) i p q) :
    IsDoublyLinkedChain (act P i) (pref ++ [p, i, q] ++ suff) := by
  rw [isDetachedBetween_iff] at h
  rcases h with ⟨hchainAll, hiNotMem, hiprev, hinext, _⟩
  rw [isDoublyLinkedChain_iff] at hchainAll
  rcases hchainAll with ⟨hnodup, hchain, hhead, hlast⟩
  have hmid : ([p, q] : List (Fin n)).IsChain
      (fun u v ↦ (P u).next = some v ∧ (P v).prev = some u) :=
    chain_of_append_right (chain_of_append_left hchain)
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hmid
  have hpnext : (P p).next = some q := hmid.1
  have hqprev : (P q).prev = some p := hmid.2
  have hpq : p ≠ q := by
    have hnd : ([p, q] : List (Fin n)).Nodup := by
      have hsub : List.Sublist [p, q] (pref ++ [p, q] ++ suff) := by
        rw [List.append_assoc]
        exact (List.sublist_append_left [p, q] suff).trans (List.sublist_append_right pref _)
      exact hnodup.sublist hsub
    simpa using hnd
  have hpi : p ≠ i := fun heq ↦ hiNotMem (by subst heq; simp)
  have hiq : i ≠ q := fun heq ↦ hiNotMem (by subst heq; simp)
  have hbranch : (P p).next ≠ some i := by
    rw [hpnext]
    intro hEq
    exact hiq (Option.some.inj hEq).symm
  have hact_eq : act P i = setPrev (setNext P p (some i)) q (some i) := by
    rw [act_of_prev_next P hiprev hinext]
    simp [hbranch]
  have hpq_not_pref : p ∉ pref ∧ q ∉ pref := by
    have hnd := hnodup
    rw [List.append_assoc, List.nodup_append] at hnd
    exact ⟨fun hm ↦ hnd.2.2 p hm p (by simp) rfl, fun hm ↦ hnd.2.2 q hm q (by simp) rfl⟩
  have hpq_not_suff : p ∉ suff ∧ q ∉ suff := by
    have hnd := hnodup
    rw [List.nodup_append] at hnd
    exact ⟨fun hm ↦ hnd.2.2 p (by simp) p hm rfl, fun hm ↦ hnd.2.2 q (by simp) q hm rfl⟩
  have hP'_pref : ∀ u ∈ pref, act P i u = P u := by
    intro u hu
    rw [hact_eq]
    have hup : u ≠ p := fun heq ↦ hpq_not_pref.1 (heq ▸ hu)
    have huq : u ≠ q := fun heq ↦ hpq_not_pref.2 (heq ▸ hu)
    simp [huq, hup]
  have hP'_suff : ∀ u ∈ suff, act P i u = P u := by
    intro u hu
    rw [hact_eq]
    have hup : u ≠ p := fun heq ↦ hpq_not_suff.1 (heq ▸ hu)
    have huq : u ≠ q := fun heq ↦ hpq_not_suff.2 (heq ▸ hu)
    simp [huq, hup]
  have hP'_p : (act P i p).prev = (P p).prev ∧ (act P i p).next = some i := by
    rw [hact_eq]; simp [hpq]
  have hP'_q : (act P i q).prev = some i ∧ (act P i q).next = (P q).next := by
    rw [hact_eq]; simp [hpq.symm]
  have hP'_i : act P i i = P i := by
    rw [hact_eq]; simp [hiq, hpi.symm]
  have hnodup' : (pref ++ [p, i, q] ++ suff).Nodup := by
    have hi_pref : i ∉ pref := fun hm ↦ hiNotMem (by simp [hm])
    have hi_suff : i ∉ suff := fun hm ↦ hiNotMem (by simp [hm])
    rw [List.append_assoc] at hnodup ⊢
    rw [List.nodup_append] at hnodup ⊢
    refine ⟨hnodup.1, ?_, ?_⟩
    · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
        not_or] at hnodup ⊢
      rcases hnodup.2.1 with ⟨⟨hpq', hps⟩, hqns, hns⟩
      exact ⟨⟨hpi, hpq', hps⟩, ⟨hiq, hi_suff⟩, hqns, hns⟩
    · intro a ha b hb
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hb
      rcases hb with hbp | hbi | hbq | hb'
      · rw [hbp]; exact hnodup.2.2 a ha p (by simp)
      · rw [hbi]; exact fun h ↦ hi_pref (h ▸ ha)
      · rw [hbq]; exact hnodup.2.2 a ha q (by simp)
      · exact hnodup.2.2 a ha b (by simp [hb'])
  have hchain' : (pref ++ [p, i, q] ++ suff).IsChain
      (fun u v ↦ (act P i u).next = some v ∧ (act P i v).prev = some u) := by
    have h1 := chain_append_iff.mp hchain
    have h2 := chain_append_iff.mp h1.1
    rw [chain_append_iff, chain_append_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · exact chain_congr_mem h2.1 (fun a ha b hb hr ↦ by rw [hP'_pref a ha, hP'_pref b hb]; exact hr)
    · simp [hP'_p.2, hP'_q.1, hP'_i, hiprev, hinext]
    · intro hpref _
      have hlink := h2.2.2 hpref (List.cons_ne_nil p [q])
      simp only [List.head_cons] at hlink ⊢
      rw [hP'_pref _ (List.getLast_mem hpref), hP'_p.1]
      exact hlink
    · exact chain_congr_mem h1.2.1
        (fun a ha b hb hr ↦ by rw [hP'_suff a ha, hP'_suff b hb]; exact hr)
    · intro _ hsuff
      have hne1 : pref ++ [p, q] ≠ [] := by simp
      have hlink := h1.2.2 hne1 hsuff
      have hlast1 : (pref ++ [p, q]).getLast hne1 = q := by
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil p [q])]; rfl
      have hlast2 : (pref ++ [p, i, q]).getLast (by simp) = q := by
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil p [i, q])]; rfl
      rw [hlast1] at hlink
      rw [hlast2, hP'_q.2, hP'_suff _ (List.head_mem hsuff)]
      exact hlink
  have hhead' : ∀ hne : pref ++ [p, i, q] ++ suff ≠ [],
      (act P i ((pref ++ [p, i, q] ++ suff).head hne)).prev = none := by
    intro hne
    have hne_old : pref ++ [p, q] ++ suff ≠ [] := by simp
    have hhd := hhead hne_old
    cases pref with
    | nil =>
        simp only [List.nil_append, List.cons_append, List.head_cons] at hhd ⊢
        rw [hP'_p.1]; exact hhd
    | cons a t =>
        simp only [List.cons_append, List.head_cons] at hhd ⊢
        rw [hP'_pref a (by simp)]; exact hhd
  have hlast' : ∀ hne : pref ++ [p, i, q] ++ suff ≠ [],
      (act P i ((pref ++ [p, i, q] ++ suff).getLast hne)).next = none := by
    intro hne
    have hne_old : pref ++ [p, q] ++ suff ≠ [] := by simp
    have hlt := hlast hne_old
    cases suff with
    | nil =>
        have hl1 : (pref ++ [p, q] ++ []).getLast hne_old = q := by
          simp [List.getLast_append_of_ne_nil]
        have hl2 : (pref ++ [p, i, q] ++ []).getLast hne = q := by
          simp [List.getLast_append_of_ne_nil]
        rw [hl1] at hlt
        rw [hl2, hP'_q.2]; exact hlt
    | cons a t =>
        have hl1 : (pref ++ [p, q] ++ a :: t).getLast hne_old = (a :: t).getLast (by simp) :=
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil a t)
        have hl2 : (pref ++ [p, i, q] ++ a :: t).getLast hne = (a :: t).getLast (by simp) :=
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil a t)
        rw [hl1] at hlt
        rw [hl2, hP'_suff _ (List.getLast_mem (List.cons_ne_nil a t))]; exact hlt
  rw [isDoublyLinkedChain_iff]
  exact ⟨hnodup', hchain', hhead', hlast'⟩

/-- Involution theorem for `act()` starting from an active interior vertex (`main.tex:149–164`):
deleting `i` and immediately calling `act` again restores the exact original array `P`. -/
public theorem act_involutive_of_interior {n : ℕ} {P : PointArray n}
    {pref suff : List (Fin n)} {p i q : Fin n}
    (h : IsDoublyLinkedChain P (pref ++ [p, i, q] ++ suff)) :
    act (act P i) i = P := by
  obtain ⟨hpnext, hiprev, hinext, hqprev, hpi, hiq, hpq⟩ := interior_links_of_chain h
  have h1 : act P i = setPrev (setNext P p (some q)) q (some p) := by
    rw [act_of_prev_next P hiprev hinext]; simp [hpnext]
  have hP1_i : act P i i = P i := by rw [h1]; simp [hiq, hpi.symm]
  have hP1_p_next : (act P i p).next = some q := by rw [h1]; simp [hpq]
  have hbranch2 : (act P i p).next ≠ some i := by
    rw [hP1_p_next]
    intro hEq
    exact hiq (Option.some.inj hEq).symm
  rw [act_of_prev_next (act P i) (by rw [hP1_i]; exact hiprev) (by rw [hP1_i]; exact hinext)]
  simp only [hbranch2, ne_eq, not_false_eq_true, ↓reduceIte]
  funext j
  by_cases hjq : j = q
  · subst hjq
    ext
    · simp [h1, hpq.symm]
    · simp [hqprev]
    · simp [h1, hpq.symm]
  · by_cases hjp : j = p
    · subst hjp
      ext
      · simp [h1, hpq]
      · simp [h1, hpq]
      · simp [hjq, hpnext]
    · simp [hjq, hjp, h1]

/-- Involution theorem for `act()` starting from a detached vertex (`main.tex:149–164`):
inserting `i` and immediately calling `act` again restores the exact original array `P`. -/
public theorem act_involutive_of_detached {n : ℕ} {P : PointArray n}
    {pref suff : List (Fin n)} {i p q : Fin n}
    (h : IsDetachedBetween P (pref ++ [p, q] ++ suff) i p q) :
    act (act P i) i = P := by
  have hIns := act_insert h
  have hDel := act_delete hIns
  rw [isDetachedBetween_iff] at h hDel
  rcases h with ⟨hchainAll, hiNotMem, hiprev, hinext, _⟩
  rw [isDoublyLinkedChain_iff] at hchainAll
  have hmid : ([p, q] : List (Fin n)).IsChain
      (fun u v ↦ (P u).next = some v ∧ (P v).prev = some u) :=
    chain_of_append_right (chain_of_append_left hchainAll.2.1)
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hmid
  have hpnext : (P p).next = some q := hmid.1
  have hqprev : (P q).prev = some p := hmid.2
  have hpq : p ≠ q := by
    have hnd : ([p, q] : List (Fin n)).Nodup :=
      hchainAll.1.sublist (by
        rw [List.append_assoc]
        exact (List.sublist_append_left [p, q] suff).trans (List.sublist_append_right pref _))
    simpa using hnd
  have hpi : p ≠ i := fun heq ↦ hiNotMem (by subst heq; simp)
  have hiq : i ≠ q := fun heq ↦ hiNotMem (by subst heq; simp)
  have hbranch1 : (P p).next ≠ some i := by
    rw [hpnext]; intro hEq; exact hiq (Option.some.inj hEq).symm
  have h1 : act P i = setPrev (setNext P p (some i)) q (some i) := by
    rw [act_of_prev_next P hiprev hinext]; simp [hbranch1]
  have hP1_i : act P i i = P i := by rw [h1]; simp [hiq, hpi.symm]
  have hP1_p_next : (act P i p).next = some i := by rw [h1]; simp [hpq]
  rw [act_of_prev_next (act P i) (by rw [hP1_i]; exact hiprev) (by rw [hP1_i]; exact hinext)]
  simp only [hP1_p_next, ne_eq, not_true_eq_false, ↓reduceIte]
  funext j
  by_cases hjq : j = q
  · subst hjq
    ext
    · simp [h1, hpq.symm]
    · simp [hqprev]
    · simp [h1, hpq.symm]
  · by_cases hjp : j = p
    · subst hjp
      ext
      · simp [h1, hpq]
      · simp [h1, hpq]
      · simp [hjq, hpnext]
    · simp [hjq, hjp, h1]

/-! ### 3. CPU Pointer-Based vs. GPU Array-Indexed Equivalence (`main.tex:70–186`) -/

/-- CPU pointer-based point record (`main.tex:74–79`, Figure `point_datatypes`): `struct Point`
holding 3D coordinates and nullable pointer addresses `prev`, `next` in an address space `Addr`. -/
@[ext] public structure PointerNode (Addr : Type*) where
  /-- 3D coordinates `(x, y, z)`. -/
  pos : Point3D
  /-- Predecessor pointer `Point *prev`. -/
  prev : Option Addr
  /-- Successor pointer `Point *next`. -/
  next : Option Addr

/-- CPU heap store mapping pointer addresses to `PointerNode` records. -/
public abbrev PointerStore (Addr : Type*) : Type _ := Addr → PointerNode Addr

/-- Pointer-based `point->act()` (`main.tex:132–142`, Figure `act_functions`). -/
public def pointerAct {Addr : Type*} [DecidableEq Addr]
    (M : PointerStore Addr) (a : Addr) : PointerStore Addr :=
  match (M a).prev, (M a).next with
  | some p, some q =>
      if (M p).next ≠ some a then
        Function.update (Function.update M p { M p with next := some a })
          q { Function.update M p { M p with next := some a } q with prev := some a }
      else
        Function.update (Function.update M p { M p with next := some q })
          q { Function.update M p { M p with next := some q } q with prev := some p }
  | _, _ => M

/-- Relocate an array-indexed `PointArray n` into a pointer-addressed `PointerStore Addr` along a
bijection `e : Fin n ≃ Addr` (`main.tex:70–120`, Figures `point_datatypes`, `point_lists`). -/
public def relocatePointArray {n : ℕ} {Addr : Type*} (e : Fin n ≃ Addr)
    (P : PointArray n) : PointerStore Addr :=
  fun a ↦
    let node := P (e.symm a)
    { pos := node.pos, prev := node.prev.map e, next := node.next.map e }

/-- GPU array-indexed event-time calculation `time(P[idx].prev, idx, P[idx].next)`
(`main.tex:178–180`, Figure `time_calculations`). -/
public noncomputable def arrayEventTime {n : ℕ} (P : PointArray n) (idx : Fin n) : Option ℝ :=
  match (P idx).prev, (P idx).next with
  | some p, some q => some (eventTime (P p).pos (P idx).pos (P q).pos)
  | _, _ => none

/-- CPU pointer-based event-time calculation `time(p->prev, p, p->next)` (`main.tex:173–175`,
Figure `time_calculations`). -/
public noncomputable def pointerEventTime {Addr : Type*}
    (M : PointerStore Addr) (a : Addr) : Option ℝ :=
  match (M a).prev, (M a).next with
  | some p, some q => some (eventTime (M p).pos (M a).pos (M q).pos)
  | _, _ => none

/-- Exact simulation of CPU `point->act()` by GPU `act(pointIndex)` (`main.tex:122–168`, Figure
`act_functions`): address relocation commutes with `act`. -/
public theorem relocate_act {n : ℕ} {Addr : Type*} [DecidableEq Addr]
    (e : Fin n ≃ Addr) (P : PointArray n) (i : Fin n) :
    relocatePointArray e (act P i) = pointerAct (relocatePointArray e P) (e i) := by
  funext a
  obtain ⟨j, rfl⟩ := e.surjective a
  cases hp : (P i).prev with
  | none =>
      simp [relocatePointArray, act_of_prev_none P hp, pointerAct, hp]
  | some p =>
      cases hq : (P i).next with
      | none =>
          simp [relocatePointArray, act_of_next_none P hq, pointerAct, hp, hq]
      | some q =>
          have hcond : ((relocatePointArray e P (e p)).next ≠ some (e i)) ↔
              ((P p).next ≠ some i) := by
            simp only [relocatePointArray, Equiv.symm_apply_apply, ne_eq]
            cases (P p).next with
            | none => simp
            | some r => simp
          rw [act_of_prev_next P hp hq]
          unfold pointerAct
          simp only [relocatePointArray, Equiv.symm_apply_apply, hp, hq, Option.map_some]
          by_cases hbr : (P p).next ≠ some i
          · have hbr' : Option.map (⇑e) (P p).next ≠ some (e i) := by
              simpa [relocatePointArray] using hcond.mpr hbr
            rw [ite_eq_left_iff.mpr (fun h ↦ (h hbr).elim),
              ite_eq_left_iff.mpr (fun h ↦ (h hbr').elim)]
            by_cases hjq : j = q
            · subst hjq
              simp only [setPrev_self, Function.update_self]
              by_cases hjp : j = p
              · subst hjp
                simp [setNext_self]
              · have hejp : e j ≠ e p := fun h ↦ hjp (e.injective h)
                simp [setNext_of_ne _ hjp, Function.update_of_ne hejp, relocatePointArray]
            · have hejq : e j ≠ e q := fun h ↦ hjq (e.injective h)
              simp only [setPrev_of_ne _ hjq, Function.update_of_ne hejq]
              by_cases hjp : j = p
              · subst hjp
                simp [setNext_self]
              · have hejp : e j ≠ e p := fun h ↦ hjp (e.injective h)
                simp [setNext_of_ne _ hjp, Function.update_of_ne hejp, relocatePointArray]
          · have hbr' : ¬ (Option.map (⇑e) (P p).next ≠ some (e i)) := by
              intro h; exact hbr (hcond.mp (by simpa [relocatePointArray] using h))
            rw [ite_eq_right_iff.mpr (fun h ↦ (hbr h).elim),
              ite_eq_right_iff.mpr (fun h ↦ (hbr' h).elim)]
            by_cases hjq : j = q
            · subst hjq
              simp only [setPrev_self, Function.update_self]
              by_cases hjp : j = p
              · subst hjp
                simp [setNext_self]
              · have hejp : e j ≠ e p := fun h ↦ hjp (e.injective h)
                simp [setNext_of_ne _ hjp, Function.update_of_ne hejp, relocatePointArray]
            · have hejq : e j ≠ e q := fun h ↦ hjq (e.injective h)
              simp only [setPrev_of_ne _ hjq, Function.update_of_ne hejq]
              by_cases hjp : j = p
              · subst hjp
                simp [setNext_self]
              · have hejp : e j ≠ e p := fun h ↦ hjp (e.injective h)
                simp [setNext_of_ne _ hjp, Function.update_of_ne hejp, relocatePointArray]

/-- Exact simulation of CPU `time(B[i]->prev, B[i], B[i]->next)` by GPU
`time(P[B[i]].prev, B[i], P[B[i]].next)` (`main.tex:170–184`, Figure `time_calculations`). -/
public theorem relocate_eventTime {n : ℕ} {Addr : Type*} (e : Fin n ≃ Addr)
    (P : PointArray n) (idx : Fin n) :
    arrayEventTime P idx = pointerEventTime (relocatePointArray e P) (e idx) := by
  unfold arrayEventTime pointerEventTime
  simp only [relocatePointArray, Equiv.symm_apply_apply]
  cases h1 : (P idx).prev with
  | none => simp
  | some p =>
      cases h2 : (P idx).next with
      | none => simp
      | some q => simp

end Papers.arxiv_1205_1171

end
