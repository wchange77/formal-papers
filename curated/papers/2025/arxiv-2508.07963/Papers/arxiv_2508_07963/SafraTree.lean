module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Esparza, Vincent Fischer, "Runtime
   Verification for LTL in Stochastic Systems", arXiv:2508.07963,
   https://arxiv.org/abs/2508.07963. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07963.LTLToNBA
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi

/-!
# Safra Trees and Deterministic Transition Structure

This module defines the flat finite Safra tree representation (`SafraState Q`), proves the
explicit cardinality bound `card_safraState_le`, constructs the deterministic transition function
`safraStep` and the Safra deterministic Rabin automaton `safraDRA`, and establishes all
structural validity invariants along every run.

## Main definitions

* `Papers.arxiv_2508_07963.SafraNode`: finite node index type `Fin (2 * |Q| + 1)`.
* `Papers.arxiv_2508_07963.SafraState`: flat Safra tree state with labels, parent pointers,
  sibling age order, and green flags.
* `Papers.arxiv_2508_07963.safraDRA`: Safra deterministic Rabin automaton for a finite
  `Cslib.Automata.NA.Buchi`.

## Main results

* `Papers.arxiv_2508_07963.card_safraState_le`:
  `Fintype.card (SafraState Q) ≤ 2 ^ (16 * (Fintype.card Q + 1) ^ 2)`.
* `Papers.arxiv_2508_07963.isValid_safraRun`: every reachable state along `(safraDRA A).run w`
  satisfies the full Safra tree validity invariant.
-/

public section

namespace Papers.arxiv_2508_07963

open Filter Set Cslib Cslib.Automata Cslib.ωSequence

section SafraTree

/-- Node names for Safra trees over a finite state space `Q`: `2 * |Q| + 1` slots guarantee
a canonical root `0` and at least `|Q| + 1` free slots whenever at most `|Q|` nodes are active. -/
abbrev SafraNode (Q : Type*) [Fintype Q] := Fin (2 * Fintype.card Q + 1)

/-- The designated root node `0` of a Safra tree. -/
@[expose] def safraRoot (Q : Type*) [Fintype Q] : SafraNode Q :=
  ⟨0, Nat.zero_lt_succ _⟩

/-- Flat finite state representation of a Safra tree over state space `Q`. -/
@[ext]
structure SafraState (Q : Type*) [Fintype Q] where
  /-- Subset of NBA states labelling each node (empty iff node is inactive). -/
  label : SafraNode Q → Finset Q
  /-- Parent pointer (`none` for the root and inactive nodes). -/
  parent : SafraNode Q → Option (SafraNode Q)
  /-- Strict sibling age relation: `older u v = true` iff `u` is a strictly older sibling of `v`. -/
  older : SafraNode Q → SafraNode Q → Bool
  /-- Green mark indicating that `label v` equals the union of its children's labels. -/
  green : SafraNode Q → Bool

/-- Intermediate stage (Steps 1–3) of Safra's transition. -/
structure SafraStage1 (Q : Type*) [Fintype Q] where
  /-- Post-image labels after spawning. -/
  label : SafraNode Q → Finset Q
  /-- Parent map after spawning. -/
  parent : SafraNode Q → Option (SafraNode Q)
  /-- Sibling age relation after spawning. -/
  older : SafraNode Q → SafraNode Q → Bool

/-- Equivalence between `SafraState Q` and a finite product of functions. -/
def safraStateEquiv (Q : Type*) [Fintype Q] :
    SafraState Q ≃
      (SafraNode Q → Finset Q) ×
      (SafraNode Q → Option (SafraNode Q)) ×
      (SafraNode Q → SafraNode Q → Bool) ×
      (SafraNode Q → Bool) where
  toFun t := (t.label, t.parent, t.older, t.green)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv t := by cases t; rfl
  right_inv x := by rcases x with ⟨_, _, _, _⟩; rfl

variable {Q Symbol : Type*} [Fintype Q]

noncomputable instance : Fintype (SafraState Q) :=
  Fintype.ofEquiv _ (safraStateEquiv Q).symm

/-- Explicit cardinality upper bound on `SafraState Q`:
`Fintype.card (SafraState Q) ≤ 2 ^ (16 * (Fintype.card Q + 1) ^ 2)`. -/
theorem card_safraState_le :
    Fintype.card (SafraState Q) ≤ 2 ^ (16 * (Fintype.card Q + 1) ^ 2) := by
  classical
  set N := Fintype.card Q
  set M := 2 * N + 1
  have hcard : Fintype.card (SafraState Q) =
      (2 ^ N) ^ M * (M + 1) ^ M * (2 ^ M) ^ M * 2 ^ M := by
    rw [Fintype.card_congr (safraStateEquiv Q)]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_bool,
      Fintype.card_fin, SafraNode, Fintype.card_finset, N, M]
    ring
  have hM1 : M + 1 ≤ 2 ^ M := by
    have hlt : M < 2 ^ M := Nat.lt_two_pow_self
    omega
  have h1 : (2 ^ N) ^ M * (M + 1) ^ M * (2 ^ M) ^ M * 2 ^ M ≤
      2 ^ (N * M + M * M + M * M + M) := by
    calc (2 ^ N) ^ M * (M + 1) ^ M * (2 ^ M) ^ M * 2 ^ M
        ≤ (2 ^ N) ^ M * (2 ^ M) ^ M * (2 ^ M) ^ M * 2 ^ M := by gcongr
      _ = 2 ^ (N * M) * 2 ^ (M * M) * 2 ^ (M * M) * 2 ^ M := by
          simp only [← pow_mul]
      _ = 2 ^ (N * M + M * M + M * M + M) := by
          simp only [← pow_add]
  have hexp : N * M + M * M + M * M + M ≤ 16 * (N + 1) ^ 2 := by
    have hMle : M ≤ 2 * (N + 1) := by omega
    have hNle : N ≤ N + 1 := Nat.le_succ N
    nlinarith
  rw [hcard]
  exact h1.trans (Nat.pow_le_pow_right (by omega) hexp)

/-- One-step nondeterministic image of a set of NBA states under letter `σ`. -/
noncomputable def postSet (A : NA.Buchi Q Symbol) (S : Finset Q) (σ : Symbol) : Finset Q := by
  classical
  exact Finset.univ.filter fun q' => ∃ q ∈ S, A.Tr q σ q'

/-- Membership characterization for `postSet`. -/
theorem mem_postSet {A : NA.Buchi Q Symbol} {S : Finset Q} {σ : Symbol} {q' : Q} :
    q' ∈ postSet A S σ ↔ ∃ q ∈ S, A.Tr q σ q' := by
  classical
  simp [postSet]

/-- Monotonicity of `postSet` in the state set. -/
theorem postSet_mono {A : NA.Buchi Q Symbol} {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) (σ : Symbol) :
    postSet A S₁ σ ⊆ postSet A S₂ σ := by
  intro q' hq'
  rw [mem_postSet] at hq' ⊢
  obtain ⟨q, hq, htr⟩ := hq'
  exact ⟨q, h hq, htr⟩

/-- Structural validity invariant of a Safra tree state. -/
structure IsValidSafra (t : SafraState Q) : Prop where
  /-- The root has no parent. -/
  root_parent : t.parent (safraRoot Q) = none
  /-- Every active non-root node has an active parent. -/
  parent_some_of_active : ∀ v, v ≠ safraRoot Q → (t.label v).Nonempty →
    ∃ p, t.parent v = some p ∧ (t.label p).Nonempty
  /-- Every inactive node has no parent. -/
  parent_none_of_empty : ∀ v, ¬ (t.label v).Nonempty → t.parent v = none
  /-- Every child's label is a strict subset of its parent's label. -/
  child_ssubset : ∀ c p, t.parent c = some p → t.label c ⊂ t.label p
  /-- Distinct children of the same parent have disjoint labels. -/
  children_disjoint : ∀ c₁ c₂ p, t.parent c₁ = some p → t.parent c₂ = some p → c₁ ≠ c₂ →
    Disjoint (t.label c₁) (t.label c₂)
  /-- Every active node has a state not covered by any of its children. -/
  children_strict_union : ∀ p, (t.label p).Nonempty →
    ∃ q ∈ t.label p, ∀ c, t.parent c = some p → q ∉ t.label c
  /-- `older` holds only between distinct siblings. -/
  older_siblings : ∀ u v, t.older u v = true →
    u ≠ v ∧ ∃ p, t.parent u = some p ∧ t.parent v = some p
  /-- `older` is irreflexive. -/
  older_irrefl : ∀ u, t.older u u = false
  /-- `older` is transitive. -/
  older_trans : ∀ u v w, t.older u v = true → t.older v w = true → t.older u w = true
  /-- `older` is total on distinct siblings. -/
  older_total : ∀ u v p, t.parent u = some p → t.parent v = some p → u ≠ v →
    t.older u v = true ∨ t.older v u = true

/-- Follow a parent map up to `k` steps, collecting all visited nodes (including the start). -/
def ancList (par : SafraNode Q → Option (SafraNode Q)) :
    ℕ → SafraNode Q → List (SafraNode Q)
  | 0, v => [v]
  | k + 1, v =>
    match par v with
    | none => [v]
    | some p => v :: ancList par k p

/-- Every node belongs to its own ancestor list. -/
theorem mem_ancList_self (par : SafraNode Q → Option (SafraNode Q)) (k : ℕ)
    (v : SafraNode Q) : v ∈ ancList par k v := by
  cases k with
  | zero => simp [ancList]
  | succ k =>
    unfold ancList
    cases par v <;> simp

/-- Ancestors of a parent belong to the child's ancestor list one step deeper. -/
theorem mem_ancList_of_parent {par : SafraNode Q → Option (SafraNode Q)} {k : ℕ}
    {c p a : SafraNode Q} (hcp : par c = some p) (ha : a ∈ ancList par k p) :
    a ∈ ancList par (k + 1) c := by
  simp [ancList, hcp, ha]

/-- Characterization of membership in `ancList par (k + 1) v`. -/
theorem mem_ancList_succ_iff {par : SafraNode Q → Option (SafraNode Q)} {k : ℕ}
    {v a : SafraNode Q} :
    a ∈ ancList par (k + 1) v ↔
      a = v ∨ ∃ p, par v = some p ∧ a ∈ ancList par k p := by
  rw [ancList]
  cases hpar : par v with
  | none => simp
  | some p => simp

/-- Proper ancestors of `v` in `par` up to depth `B`. -/
def propAncList (par : SafraNode Q → Option (SafraNode Q)) (B : ℕ)
    (v : SafraNode Q) : List (SafraNode Q) :=
  match par v with
  | none => []
  | some p => ancList par B p

/-- `ancList par (B + 1) v` splits into `v` and `propAncList par B v`. -/
theorem mem_ancList_iff_eq_or_mem_propAncList {par : SafraNode Q → Option (SafraNode Q)}
    {B : ℕ} {v a : SafraNode Q} :
    a ∈ ancList par (B + 1) v ↔ a = v ∨ a ∈ propAncList par B v := by
  unfold propAncList
  rw [mem_ancList_succ_iff]
  cases par v <;> simp

/-- If `par` strictly increases a bounded measure `rk ≤ B`, `ancList` stabilizes at depth `B`. -/
theorem ancList_stable_of_rank {par : SafraNode Q → Option (SafraNode Q)}
    {rk : SafraNode Q → ℕ} {B : ℕ}
    (hinc : ∀ c p, par c = some p → rk c < rk p) (hbound : ∀ v, rk v ≤ B) :
    ∀ k v, B - rk v ≤ k → ancList par (k + 1) v = ancList par k v := by
  intro k
  induction k with
  | zero =>
    intro v hv
    have hnone : par v = none := by
      cases hp : par v with
      | none => rfl
      | some p =>
        have h1 := hinc v p hp
        have h2 := hbound p
        omega
    simp [ancList, hnone]
  | succ k ih =>
    intro v hv
    rw [ancList, ancList]
    cases hp : par v with
    | none => rfl
    | some p =>
      have h1 := hinc v p hp
      dsimp only
      congr 1
      exact ih p (by omega)

/-- Every valid Safra tree has at most `Fintype.card Q` active nodes. -/
theorem isValidSafra_active_card_le {t : SafraState Q} (ht : IsValidSafra t) :
    (Finset.univ.filter fun v => (t.label v).Nonempty).card ≤ Fintype.card Q := by
  classical
  let priv (v : SafraNode Q) : Finset Q :=
    (t.label v).filter fun q => ∀ c, t.parent c = some v → q ∉ t.label c
  have hpriv_ne : ∀ v, (t.label v).Nonempty → (priv v).Nonempty := by
    intro v hv
    obtain ⟨q, hqv, hqc⟩ := ht.children_strict_union v hv
    exact ⟨q, Finset.mem_filter.mpr ⟨hqv, hqc⟩⟩
  have hanc_step : ∀ k w a, a ∈ ancList t.parent k w → a ≠ w →
      ∃ c ∈ ancList t.parent k w, t.parent c = some a ∧ t.label w ⊆ t.label c := by
    intro k
    induction k with
    | zero =>
      intro w a hw hne
      simp only [ancList, List.mem_singleton] at hw
      exact absurd hw hne
    | succ k ih =>
      intro w a hw hne
      rw [mem_ancList_succ_iff] at hw
      rcases hw with rfl | ⟨p, hp, hap⟩
      · exact absurd rfl hne
      · by_cases hap' : a = p
        · subst hap'
          exact ⟨w, mem_ancList_self _ _ _, hp, Finset.Subset.refl _⟩
        · obtain ⟨c, hc_anc, hcp, hpc⟩ := ih p a hap hap'
          exact ⟨c, mem_ancList_of_parent hp hc_anc, hcp,
            (ht.child_ssubset w p hp).subset.trans hpc⟩
  have hroot_anc : ∀ d v, Fintype.card Q - (t.label v).card ≤ d → (t.label v).Nonempty →
      safraRoot Q ∈ ancList t.parent d v := by
    intro d
    induction d with
    | zero =>
      intro v hd hv
      by_cases hvr : v = safraRoot Q
      · subst hvr; exact mem_ancList_self _ _ _
      · obtain ⟨p, hp, _⟩ := ht.parent_some_of_active v hvr hv
        have hlt := Finset.card_lt_card (ht.child_ssubset v p hp)
        have hle := Finset.card_le_univ (t.label p)
        omega
    | succ d ih =>
      intro v hd hv
      by_cases hvr : v = safraRoot Q
      · subst hvr; exact mem_ancList_self _ _ _
      · obtain ⟨p, hp, hpne⟩ := ht.parent_some_of_active v hvr hv
        have hlt := Finset.card_lt_card (ht.child_ssubset v p hp)
        exact mem_ancList_of_parent hp (ih p (by omega) hpne)
  have hpriv_disj : ∀ u v, (t.label u).Nonempty → (t.label v).Nonempty → u ≠ v →
      Disjoint (priv u) (priv v) := by
    intro u v hu hv huv
    rw [Finset.disjoint_left]
    intro q hqu hqv
    have hqu' := Finset.mem_filter.mp hqu
    have hqv' := Finset.mem_filter.mp hqv
    set N := Fintype.card Q
    have hca_nonempty :
        (Finset.univ.filter fun a =>
          a ∈ ancList t.parent N u ∧ a ∈ ancList t.parent N v).Nonempty :=
      ⟨safraRoot Q, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hroot_anc N u (Nat.sub_le _ _) hu, hroot_anc N v (Nat.sub_le _ _) hv⟩⟩
    obtain ⟨a, ha_mem, ha_min⟩ :=
      Finset.exists_min_image _ (fun a => (t.label a).card) hca_nonempty
    have ha := (Finset.mem_filter.mp ha_mem).2
    by_cases hau : a = u
    · subst hau
      obtain ⟨c, _, hc, hvc⟩ := hanc_step N v a ha.2 huv
      exact hqu'.2 c hc (hvc hqv'.1)
    · by_cases hav : a = v
      · subst hav
        obtain ⟨c, _, hc, huc⟩ := hanc_step N u a ha.1 (Ne.symm huv)
        exact hqv'.2 c hc (huc hqu'.1)
      · obtain ⟨cu, hcu_anc, hcu_par, hcu_sub⟩ := hanc_step N u a ha.1 hau
        obtain ⟨cv, hcv_anc, hcv_par, hcv_sub⟩ := hanc_step N v a ha.2 hav
        by_cases hceq : cu = cv
        · subst hceq
          have hmem' : cu ∈ Finset.univ.filter fun b =>
              b ∈ ancList t.parent N u ∧ b ∈ ancList t.parent N v :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu_anc, hcv_anc⟩
          have hle := ha_min cu hmem'
          have hlt := Finset.card_lt_card (ht.child_ssubset cu a hcu_par)
          omega
        · exact Finset.disjoint_left.mp (ht.children_disjoint cu cv a hcu_par hcv_par hceq)
            (hcu_sub hqu'.1) (hcv_sub hqv'.1)
  let active := Finset.univ.filter fun v => (t.label v).Nonempty
  by_cases ha : active.Nonempty
  · have hQ : Nonempty Q := by
      obtain ⟨w, hw⟩ := ha
      obtain ⟨q, _⟩ := (Finset.mem_filter.mp hw).2
      exact ⟨q⟩
    let pick' (v : SafraNode Q) : Q :=
      if h : (t.label v).Nonempty then (hpriv_ne v h).choose else Classical.arbitrary Q
    have hinj : Set.InjOn pick' active := by
      intro u hu v hv heq
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      by_contra hne
      have hqu : pick' u ∈ priv u := by
        simp only [pick', hu', ↓reduceDIte]
        exact (hpriv_ne u hu').choose_spec
      have hqv : pick' v ∈ priv v := by
        simp only [pick', hv', ↓reduceDIte]
        exact (hpriv_ne v hv').choose_spec
      rw [heq] at hqu
      exact Finset.disjoint_left.mp (hpriv_disj u v hu' hv' hne) hqu hqv
    calc active.card = (active.image pick').card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = Fintype.card Q := Finset.card_univ
  · rw [Finset.not_nonempty_iff_eq_empty] at ha
    simp [active, ha]

/-- If any node in a valid Safra tree is active, then the root is active. -/
theorem isValidSafra_root_nonempty_of_active {t : SafraState Q} (ht : IsValidSafra t)
    {v : SafraNode Q} (hv : (t.label v).Nonempty) : (t.label (safraRoot Q)).Nonempty := by
  suffices h : ∀ d u, Fintype.card Q - (t.label u).card ≤ d → (t.label u).Nonempty →
      (t.label (safraRoot Q)).Nonempty from h (Fintype.card Q) v (Nat.sub_le _ _) hv
  intro d
  induction d with
  | zero =>
    intro u hd hu
    by_cases hur : u = safraRoot Q
    · rwa [← hur]
    · obtain ⟨p, hp, _⟩ := ht.parent_some_of_active u hur hu
      have hlt := Finset.card_lt_card (ht.child_ssubset u p hp)
      have hle := Finset.card_le_univ (t.label p)
      omega
  | succ d ih =>
    intro u hd hu
    by_cases hur : u = safraRoot Q
    · rwa [← hur]
    · obtain ⟨p, hp, hpne⟩ := ht.parent_some_of_active u hur hu
      have hlt := Finset.card_lt_card (ht.child_ssubset u p hp)
      exact ih p (by omega) hpne

/-- Initial Safra tree for NBA `A`: root labelled by `A.start`, all other nodes empty. -/
noncomputable def safraInit (A : NA.Buchi Q Symbol) : SafraState Q := by
  classical
  exact
    { label := fun v => if v = safraRoot Q then Finset.univ.filter (· ∈ A.start) else ∅
      parent := fun _ => none
      older := fun _ _ => false
      green := fun _ => false }

/-- Membership in the initial Safra tree's node labels. -/
theorem mem_safraInit_label_iff (A : NA.Buchi Q Symbol) (v : SafraNode Q) (q : Q) :
    q ∈ (safraInit A).label v ↔ v = safraRoot Q ∧ q ∈ A.start := by
  classical
  simp only [safraInit]
  split_ifs with h <;> simp [h]

theorem safraInit_green (A : NA.Buchi Q Symbol) (v : SafraNode Q) :
    (safraInit A).green v = false := by classical rfl

/-- The initial Safra tree is valid. -/
theorem isValidSafra_safraInit (A : NA.Buchi Q Symbol) : IsValidSafra (safraInit A) := by
  classical
  refine
    { root_parent := rfl
      parent_some_of_active := fun v hne hv => by
        simp only [safraInit, hne, ↓reduceIte, Finset.not_nonempty_empty] at hv
      parent_none_of_empty := fun _ _ => rfl
      child_ssubset := fun _ _ h => by simp [safraInit] at h
      children_disjoint := fun _ _ _ h => by simp [safraInit] at h
      children_strict_union := fun p hp => by
        obtain ⟨q, hq⟩ := hp
        exact ⟨q, hq, fun c hc => by simp [safraInit] at hc⟩
      older_siblings := fun _ _ h => by simp [safraInit] at h
      older_irrefl := fun _ => rfl
      older_trans := fun _ _ _ h => by simp [safraInit] at h
      older_total := fun _ _ _ h => by simp [safraInit] at h }

/-- Spawn map assigning each active node `v` a unique inactive node slot in `SafraNode Q`. -/
noncomputable def spawnSlot (t : SafraState Q) (v : SafraNode Q) : Option (SafraNode Q) := by
  classical
  let activeL := (Finset.univ.filter fun u => (t.label u).Nonempty).sort (· ≤ ·)
  let freeL := (Finset.univ.filter fun u => ¬ (t.label u).Nonempty).sort (· ≤ ·)
  exact
    if h : ∃ i : Fin activeL.length, activeL[i] = v then
      let i := h.choose
      if hi : i.val < freeL.length then some freeL[i.val] else none
    else none

/-- Specification of `spawnSlot`: active nodes map injectively to inactive slots. -/
theorem spawnSlot_spec {t : SafraState Q} (ht : IsValidSafra t) :
    (∀ v, (t.label v).Nonempty → ∃ w, spawnSlot t v = some w ∧ ¬ (t.label w).Nonempty) ∧
    (∀ v, ¬ (t.label v).Nonempty → spawnSlot t v = none) ∧
    (∀ v₁ v₂ w, spawnSlot t v₁ = some w → spawnSlot t v₂ = some w → v₁ = v₂) := by
  classical
  set active := Finset.univ.filter fun u => (t.label u).Nonempty
  set free := Finset.univ.filter fun u => ¬ (t.label u).Nonempty
  set activeL := active.sort (· ≤ ·)
  set freeL := free.sort (· ≤ ·)
  have hact_len : activeL.length = active.card := Finset.length_sort _
  have hfree_len : freeL.length = free.card := Finset.length_sort _
  have hsum : active.card + free.card = 2 * Fintype.card Q + 1 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (SafraNode Q)))
      (p := fun u => (t.label u).Nonempty)
    simpa [active, free, SafraNode] using this
  have hact_le : active.card ≤ Fintype.card Q := isValidSafra_active_card_le ht
  have hle_free : activeL.length < freeL.length := by omega
  have hnodup_free : freeL.Nodup := Finset.sort_nodup _ _
  have hmem_act : ∀ u, u ∈ activeL ↔ (t.label u).Nonempty := by
    intro u; simp [activeL, active]
  have hmem_free : ∀ u, u ∈ freeL ↔ ¬ (t.label u).Nonempty := by
    intro u; simp [freeL, free]
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    have hmv : v ∈ activeL := (hmem_act v).mpr hv
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmv
    have hex : ∃ i : Fin activeL.length, activeL[i] = v := ⟨⟨idx, hidx⟩, hget⟩
    have hi : hex.choose.val < freeL.length := lt_trans hex.choose.isLt hle_free
    refine ⟨freeL[hex.choose.val], ?_, (hmem_free _).mp (List.getElem_mem hi)⟩
    change (if h : ∃ i : Fin activeL.length, activeL[i] = v then
      if hi : h.choose.val < freeL.length then some freeL[h.choose.val] else none
      else none) = some freeL[hex.choose.val]
    simp only [hex, ↓reduceDIte, hi]
  · intro v hv
    have hnot : ¬ ∃ i : Fin activeL.length, activeL[i] = v := by
      rintro ⟨i, hi⟩
      exact hv ((hmem_act v).mp (hi ▸ List.getElem_mem i.isLt))
    change (if h : ∃ i : Fin activeL.length, activeL[i] = v then _ else none) = none
    simp only [hnot, ↓reduceDIte]
  · intro v₁ v₂ w hw₁ hw₂
    change (if h : ∃ i : Fin activeL.length, activeL[i] = v₁ then
      if hi : h.choose.val < freeL.length then some freeL[h.choose.val] else none
      else none) = some w at hw₁
    change (if h : ∃ i : Fin activeL.length, activeL[i] = v₂ then
      if hi : h.choose.val < freeL.length then some freeL[h.choose.val] else none
      else none) = some w at hw₂
    split_ifs at hw₁ with h1 hi1
    · split_ifs at hw₂ with h2 hi2
      · have hval : freeL[h1.choose.val] = freeL[h2.choose.val] :=
          Option.some.inj (hw₁.trans hw₂.symm)
        have hidx : h1.choose.val = h2.choose.val :=
          (List.Nodup.getElem_inj_iff hnodup_free).mp hval
        have hfin : h1.choose = h2.choose := Fin.ext hidx
        rw [← h1.choose_spec, ← h2.choose_spec, hfin]

/-- The subset of accepting states of `A` currently in `t.label v`. -/
noncomputable def labelAccept (A : NA.Buchi Q Symbol) (t : SafraState Q) (v : SafraNode Q) :
    Finset Q := by
  classical
  exact (t.label v).filter (· ∈ A.accept)

theorem mem_labelAccept {A : NA.Buchi Q Symbol} {t : SafraState Q} {v : SafraNode Q} {q : Q} :
    q ∈ labelAccept A t v ↔ q ∈ t.label v ∧ q ∈ A.accept := by
  classical
  simp [labelAccept]

theorem labelAccept_subset (A : NA.Buchi Q Symbol) (t : SafraState Q) (v : SafraNode Q) :
    labelAccept A t v ⊆ t.label v := by
  classical
  exact Finset.filter_subset _ _

/-- The unique active node `v` (if any) that spawns inactive node `w` in Stage 1. -/
noncomputable def spawnParent (A : NA.Buchi Q Symbol) (t : SafraState Q) (w : SafraNode Q) :
    Option (SafraNode Q) := by
  classical
  exact if h : ∃ v, spawnSlot t v = some w ∧ (labelAccept A t v).Nonempty then
    some h.choose else none

/-- Characterization of `spawnParent A t w = some p` for a valid tree `t`. -/
theorem spawnParent_eq_some_iff {A : NA.Buchi Q Symbol} {t : SafraState Q} (ht : IsValidSafra t)
    {w p : SafraNode Q} :
    spawnParent A t w = some p ↔ spawnSlot t p = some w ∧ (labelAccept A t p).Nonempty := by
  classical
  obtain ⟨_, _, hsp_inj⟩ := spawnSlot_spec ht
  unfold spawnParent
  constructor
  · intro h
    split_ifs at h with hex
    · have heq : hex.choose = p := Option.some.inj h
      exact heq ▸ hex.choose_spec
  · rintro ⟨hsp, hF⟩
    have hex : ∃ v, spawnSlot t v = some w ∧ (labelAccept A t v).Nonempty := ⟨p, hsp, hF⟩
    simp only [hex, ↓reduceDIte]
    congr 1
    exact hsp_inj hex.choose p w hex.choose_spec.1 hsp

/-- Execute Steps 1–3 of Safra's transition on `t` with letter `σ`. -/
noncomputable def safraStage1 (A : NA.Buchi Q Symbol) (t : SafraState Q) (σ : Symbol) :
    SafraStage1 Q := by
  classical
  exact
    { label := fun u =>
        if (t.label u).Nonempty then postSet A (t.label u) σ
        else match spawnParent A t u with
          | some v => postSet A (labelAccept A t v) σ
          | none => ∅
      parent := fun u =>
        if (t.label u).Nonempty then t.parent u
        else spawnParent A t u
      older := fun u₁ u₂ =>
        if (t.label u₁).Nonempty ∧ (t.label u₂).Nonempty then t.older u₁ u₂
        else match spawnParent A t u₂ with
          | some v => decide ((t.label u₁).Nonempty ∧ t.parent u₁ = some v)
          | none => false }

/-- Stage 4 deduplicated labels: remove states appearing in any older sibling of any ancestor. -/
noncomputable def safraLabel2 (A : NA.Buchi Q Symbol) (t : SafraState Q) (σ : Symbol)
    (v : SafraNode Q) : Finset Q := by
  classical
  let s1 := safraStage1 A t σ
  exact (s1.label v).filter fun q =>
    ∀ a ∈ ancList s1.parent (Fintype.card Q + 1) v, ∀ u, s1.older u a = true → q ∉ s1.label u

/-- Stage 6 green predicate: `p` is nonempty and covered by the union of its Stage-1 children. -/
noncomputable def safraIsGreen2 (A : NA.Buchi Q Symbol) (t : SafraState Q) (σ : Symbol)
    (p : SafraNode Q) : Bool := by
  classical
  let s1 := safraStage1 A t σ
  exact decide ((safraLabel2 A t σ p).Nonempty ∧
    safraLabel2 A t σ p ⊆
      (Finset.univ.filter fun c => s1.parent c = some p).biUnion (safraLabel2 A t σ))

/-- Stages 5–6 survival predicate: nonempty and no proper ancestor is green. -/
noncomputable def safraSurvives (A : NA.Buchi Q Symbol) (t : SafraState Q) (σ : Symbol)
    (v : SafraNode Q) : Bool := by
  classical
  let s1 := safraStage1 A t σ
  exact decide ((safraLabel2 A t σ v).Nonempty ∧
    ∀ a ∈ propAncList s1.parent (Fintype.card Q + 1) v, safraIsGreen2 A t σ a = false)

/-- Full deterministic transition step of Safra's automaton. -/
noncomputable def safraStep (A : NA.Buchi Q Symbol) (t : SafraState Q) (σ : Symbol) :
    SafraState Q where
  label v := if safraSurvives A t σ v then safraLabel2 A t σ v else ∅
  parent v := if safraSurvives A t σ v then (safraStage1 A t σ).parent v else none
  older u v := safraSurvives A t σ u && safraSurvives A t σ v && (safraStage1 A t σ).older u v
  green v := safraSurvives A t σ v && safraIsGreen2 A t σ v

/-- The Safra deterministic Rabin automaton for a finite nondeterministic Büchi automaton `A`. -/
noncomputable def safraDRA (A : NA.Buchi Q Symbol) : DRA (SafraState Q) Symbol where
  tr := safraStep A
  start := safraInit A
  accept := Set.range fun v : SafraNode Q =>
    ({ t : SafraState Q | t.green v = true }, { t : SafraState Q | t.label v = ∅ })

@[simp] theorem safraStep_label (A : NA.Buchi Q Symbol) (t : SafraState Q) (σ : Symbol)
    (v : SafraNode Q) :
    (safraStep A t σ).label v = if safraSurvives A t σ v then safraLabel2 A t σ v else ∅ := by rfl

@[simp] theorem safraStep_parent (A : NA.Buchi Q Symbol) (t : SafraState Q) (σ : Symbol)
    (v : SafraNode Q) :
    (safraStep A t σ).parent v =
      if safraSurvives A t σ v then (safraStage1 A t σ).parent v else none := by rfl

@[simp] theorem safraStep_older (A : NA.Buchi Q Symbol) (t : SafraState Q) (σ : Symbol)
    (u v : SafraNode Q) :
    (safraStep A t σ).older u v =
      (safraSurvives A t σ u && safraSurvives A t σ v && (safraStage1 A t σ).older u v) := by rfl

@[simp] theorem safraStep_green (A : NA.Buchi Q Symbol) (t : SafraState Q) (σ : Symbol)
    (v : SafraNode Q) :
    (safraStep A t σ).green v = (safraSurvives A t σ v && safraIsGreen2 A t σ v) := by rfl

/-- Complete characterization of Stage 1 properties for a valid Safra tree `t`. -/
theorem stage1_props {A : NA.Buchi Q Symbol} {t : SafraState Q} (ht : IsValidSafra t) (σ : Symbol) :
    let s1 := safraStage1 A t σ
    (∀ v, (t.label v).Nonempty → s1.label v = postSet A (t.label v) σ ∧ s1.parent v = t.parent v) ∧
    (∀ c p, s1.parent c = some p →
      (t.label p).Nonempty ∧ s1.label c ⊆ s1.label p ∧
      (((t.label c).Nonempty ∧ t.parent c = some p) ∨
       (¬ (t.label c).Nonempty ∧ spawnSlot t p = some c ∧ (labelAccept A t p).Nonempty ∧
        s1.label c = postSet A (labelAccept A t p) σ))) ∧
    s1.parent (safraRoot Q) = none ∧
    (∀ u, s1.older u (safraRoot Q) = false) ∧
    (∀ u v, s1.older u v = true → u ≠ v ∧ ∃ p, s1.parent u = some p ∧ s1.parent v = some p) ∧
    (∀ u, s1.older u u = false) ∧
    (∀ u v w, s1.older u v = true → s1.older v w = true → s1.older u w = true) ∧
    (∀ u v p, s1.parent u = some p → s1.parent v = some p → u ≠ v →
      s1.older u v = true ∨ s1.older v u = true) ∧
    (∃ rk : SafraNode Q → ℕ, (∀ v, rk v ≤ Fintype.card Q + 1) ∧
      ∀ c p, s1.parent c = some p → rk c < rk p) ∧
    (∀ v, v ≠ safraRoot Q → (s1.label v).Nonempty → ∃ p, s1.parent v = some p) ∧
    (∀ v, (t.label v).Nonempty → (labelAccept A t v).Nonempty →
      ∃ w, spawnSlot t v = some w ∧ ¬ (t.label w).Nonempty ∧
        s1.parent w = some v ∧ s1.label w = postSet A (labelAccept A t v) σ) := by
  classical
  obtain ⟨hsp_some, hsp_none, _⟩ := spawnSlot_spec ht
  set s1 := safraStage1 A t σ
  have h1 : ∀ v, (t.label v).Nonempty →
      s1.label v = postSet A (t.label v) σ ∧ s1.parent v = t.parent v := by
    intro v hv
    simp [s1, safraStage1, hv]
  have h2 : ∀ c p, s1.parent c = some p →
      (t.label p).Nonempty ∧ s1.label c ⊆ s1.label p ∧
      (((t.label c).Nonempty ∧ t.parent c = some p) ∨
       (¬ (t.label c).Nonempty ∧ spawnSlot t p = some c ∧ (labelAccept A t p).Nonempty ∧
        s1.label c = postSet A (labelAccept A t p) σ)) := by
    intro c p hcp
    by_cases hc : (t.label c).Nonempty
    · have hpar : t.parent c = some p := by simpa [s1, safraStage1, hc] using hcp
      have hsub := (ht.child_ssubset c p hpar).subset
      have hp : (t.label p).Nonempty := hc.mono hsub
      refine ⟨hp, ?_, Or.inl ⟨hc, hpar⟩⟩
      rw [(h1 c hc).1, (h1 p hp).1]
      exact postSet_mono hsub σ
    · have hsp_eq : spawnParent A t c = some p := by simpa [s1, safraStage1, hc] using hcp
      have hspec := (spawnParent_eq_some_iff ht).mp hsp_eq
      have hp : (t.label p).Nonempty := by
        by_contra hp0
        rw [hsp_none p hp0] at hspec
        cases hspec.1
      have hlab : s1.label c = postSet A (labelAccept A t p) σ := by
        simp [s1, safraStage1, hc, hsp_eq]
      refine ⟨hp, ?_, Or.inr ⟨hc, hspec.1, hspec.2, hlab⟩⟩
      rw [hlab, (h1 p hp).1]
      exact postSet_mono (labelAccept_subset A t p) σ
  have hroot_par : s1.parent (safraRoot Q) = none := by
    by_cases hr : (t.label (safraRoot Q)).Nonempty
    · rw [(h1 _ hr).2, ht.root_parent]
    · cases hsp : spawnParent A t (safraRoot Q) with
      | none => simp [s1, safraStage1, hr, hsp]
      | some p =>
        exfalso
        have hspec := (spawnParent_eq_some_iff ht).mp hsp
        have hpne : (t.label p).Nonempty := by
          by_contra hp0
          rw [hsp_none p hp0] at hspec; cases hspec.1
        exact hr (isValidSafra_root_nonempty_of_active ht hpne)
  have h4_sib : ∀ u v, s1.older u v = true →
      u ≠ v ∧ ∃ p, s1.parent u = some p ∧ s1.parent v = some p := by
    intro u v huv
    simp only [s1, safraStage1] at huv
    split_ifs at huv with hboth
    · obtain ⟨hne, p, hpu, hpv⟩ := ht.older_siblings u v huv
      exact ⟨hne, p, (h1 u hboth.1).2.trans hpu, (h1 v hboth.2).2.trans hpv⟩
    · cases hsp : spawnParent A t v with
      | none => simp [hsp] at huv
      | some p =>
        simp only [hsp, decide_eq_true_eq] at huv
        have hnv : ¬ (t.label v).Nonempty := fun hv => hboth ⟨huv.1, hv⟩
        have hne : u ≠ v := fun h => hnv (h ▸ huv.1)
        refine ⟨hne, p, (h1 u huv.1).2.trans huv.2, ?_⟩
        simp [s1, safraStage1, hnv, hsp]
  have hroot_old : ∀ u, s1.older u (safraRoot Q) = false := by
    intro u
    cases h : s1.older u (safraRoot Q)
    · rfl
    · obtain ⟨_, p, _, hp⟩ := h4_sib u (safraRoot Q) h
      rw [hroot_par] at hp; cases hp
  have h4_irrefl : ∀ u, s1.older u u = false := by
    intro u
    cases h : s1.older u u
    · rfl
    · exact absurd rfl (h4_sib u u h).1
  have h4_trans : ∀ u v w, s1.older u v = true → s1.older v w = true → s1.older u w = true := by
    intro u v w huv hvw
    obtain ⟨_, p₁, hpu, hpv₁⟩ := h4_sib u v huv
    obtain ⟨_, p₂, hpv₂, hpw⟩ := h4_sib v w hvw
    have hp_eq : p₁ = p₂ := Option.some.inj (hpv₁.symm.trans hpv₂)
    subst hp_eq
    have hu_old : (t.label u).Nonempty := by
      simp only [s1, safraStage1] at huv
      split_ifs at huv with hboth
      · exact hboth.1
      · cases hsp : spawnParent A t v with
        | none => simp [hsp] at huv
        | some p => simp only [hsp, decide_eq_true_eq] at huv; exact huv.1
    have hv_old : (t.label v).Nonempty := by
      simp only [s1, safraStage1] at hvw
      split_ifs at hvw with hboth
      · exact hboth.1
      · cases hsp : spawnParent A t w with
        | none => simp [hsp] at hvw
        | some p => simp only [hsp, decide_eq_true_eq] at hvw; exact hvw.1
    by_cases hw_old : (t.label w).Nonempty
    · have huv' : t.older u v = true := by simpa [s1, safraStage1, hu_old, hv_old] using huv
      have hvw' : t.older v w = true := by simpa [s1, safraStage1, hv_old, hw_old] using hvw
      simpa [s1, safraStage1, hu_old, hw_old] using ht.older_trans u v w huv' hvw'
    · have hspw : spawnParent A t w = some p₁ := by simpa [s1, safraStage1, hw_old] using hpw
      have htu : t.parent u = some p₁ := (h1 u hu_old).2.symm.trans hpu
      simp [s1, safraStage1, hu_old, hw_old, hspw, htu]
  have h4_total : ∀ u v p, s1.parent u = some p → s1.parent v = some p → u ≠ v →
      s1.older u v = true ∨ s1.older v u = true := by
    intro u v p hpu hpv hne
    rcases (h2 u p hpu).2.2 with ⟨hu, htu⟩ | ⟨hnu, hspu, hFu, _⟩
    · rcases (h2 v p hpv).2.2 with ⟨hv, htv⟩ | ⟨hnv, hspv, hFv, _⟩
      · rcases ht.older_total u v p htu htv hne with h | h
        · exact Or.inl (by simpa [s1, safraStage1, hu, hv] using h)
        · exact Or.inr (by simpa [s1, safraStage1, hu, hv] using h)
      · left
        have hsp : spawnParent A t v = some p := (spawnParent_eq_some_iff ht).mpr ⟨hspv, hFv⟩
        simp [s1, safraStage1, hu, hnv, hsp, htu]
    · rcases (h2 v p hpv).2.2 with ⟨hv, htv⟩ | ⟨hnv, hspv, hFv, _⟩
      · right
        have hsp : spawnParent A t u = some p := (spawnParent_eq_some_iff ht).mpr ⟨hspu, hFu⟩
        simp [s1, safraStage1, hv, hnu, hsp, htv]
      · exact absurd (Option.some.inj (hspu.symm.trans hspv)) hne
  have h5 : ∃ rk : SafraNode Q → ℕ, (∀ v, rk v ≤ Fintype.card Q + 1) ∧
      ∀ c p, s1.parent c = some p → rk c < rk p := by
    refine ⟨fun v => if (t.label v).Nonempty then (t.label v).card + 1 else 0, fun v => ?_, ?_⟩
    · dsimp only
      split_ifs
      · have := Finset.card_le_univ (t.label v); omega
      · omega
    · intro c p hcp
      obtain ⟨hp, _, hcases⟩ := h2 c p hcp
      rcases hcases with ⟨hc, htc⟩ | ⟨hnc, _⟩
      · simp only [hc, hp, ↓reduceIte]
        have := Finset.card_lt_card (ht.child_ssubset c p htc)
        omega
      · simp only [hnc, hp, ↓reduceIte]
        omega
  have h6 : ∀ v, v ≠ safraRoot Q → (s1.label v).Nonempty → ∃ p, s1.parent v = some p := by
    intro v hne hv
    by_cases hold : (t.label v).Nonempty
    · obtain ⟨p, hp, _⟩ := ht.parent_some_of_active v hne hold
      exact ⟨p, (h1 v hold).2.trans hp⟩
    · cases hsp : spawnParent A t v with
      | none => simp [s1, safraStage1, hold, hsp] at hv
      | some p => exact ⟨p, by simp [s1, safraStage1, hold, hsp]⟩
  have h7 : ∀ v, (t.label v).Nonempty → (labelAccept A t v).Nonempty →
      ∃ w, spawnSlot t v = some w ∧ ¬ (t.label w).Nonempty ∧
        s1.parent w = some v ∧ s1.label w = postSet A (labelAccept A t v) σ := by
    intro v hv hF
    obtain ⟨w, hsp, hnw⟩ := hsp_some v hv
    have hspp : spawnParent A t w = some v := (spawnParent_eq_some_iff ht).mpr ⟨hsp, hF⟩
    refine ⟨w, hsp, hnw, by simp [s1, safraStage1, hnw, hspp], by simp [s1, safraStage1, hnw, hspp]⟩
  exact ⟨h1, h2, hroot_par, hroot_old, h4_sib, h4_irrefl, h4_trans, h4_total, h5, h6, h7⟩

/-- `safraStep` preserves `IsValidSafra`. -/
theorem isValidSafra_safraStep {A : NA.Buchi Q Symbol} {t : SafraState Q} (ht : IsValidSafra t)
    (σ : Symbol) : IsValidSafra (safraStep A t σ) := by
  classical
  obtain ⟨_, h2, hroot_par, _, h4_sib, h4_irrefl, h4_trans, h4_total,
    ⟨rk, hrk_le, hrk_lt⟩, h6, _⟩ := stage1_props (A := A) ht σ
  set s1 := safraStage1 A t σ
  set B := Fintype.card Q + 1
  have hanc_stable : ∀ v, ancList s1.parent (B + 1) v = ancList s1.parent B v := fun v =>
    ancList_stable_of_rank hrk_lt hrk_le B v (Nat.sub_le _ _)
  have hanc_sub : ∀ c p, s1.parent c = some p →
      ∀ a ∈ ancList s1.parent B p, a ∈ ancList s1.parent B c := by
    intro c p hcp a ha
    rw [← hanc_stable c]
    exact mem_ancList_of_parent hcp ha
  have hlab2_sub : ∀ c p, s1.parent c = some p → safraLabel2 A t σ c ⊆ safraLabel2 A t σ p := by
    intro c p hcp q hq
    unfold safraLabel2 at hq ⊢
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨(h2 c p hcp).2.1 hq.1, fun a ha => hq.2 a (hanc_sub c p hcp a ha)⟩
  have hpropAnc_mem : ∀ c p, s1.parent c = some p → p ∈ propAncList s1.parent B c := by
    intro c p hcp
    simp only [propAncList, hcp]
    exact mem_ancList_self _ _ _
  have hpropAnc_sub : ∀ c p, s1.parent c = some p →
      ∀ a ∈ propAncList s1.parent B p, a ∈ propAncList s1.parent B c := by
    intro c p hcp a ha
    simp only [propAncList, hcp]
    rw [← hanc_stable p]
    exact mem_ancList_iff_eq_or_mem_propAncList.mpr (Or.inr ha)
  have hsurv_iff : ∀ v, safraSurvives A t σ v = true ↔
      (safraLabel2 A t σ v).Nonempty ∧
        ∀ a ∈ propAncList s1.parent B v, safraIsGreen2 A t σ a = false := by
    intro v; simp [safraSurvives, s1, B]
  have hgreen_iff : ∀ p, safraIsGreen2 A t σ p = true ↔
      (safraLabel2 A t σ p).Nonempty ∧
        safraLabel2 A t σ p ⊆
          (Finset.univ.filter fun c => s1.parent c = some p).biUnion (safraLabel2 A t σ) := by
    intro p; simp [safraIsGreen2, s1]
  have hsurv_parent : ∀ c p, s1.parent c = some p →
      safraSurvives A t σ c = true → safraSurvives A t σ p = true := by
    intro c p hcp hc
    rw [hsurv_iff] at hc ⊢
    exact ⟨hc.1.mono (hlab2_sub c p hcp), fun a ha => hc.2 a (hpropAnc_sub c p hcp a ha)⟩
  have hact_iff : ∀ v, ((safraStep A t σ).label v).Nonempty ↔ safraSurvives A t σ v = true := by
    intro v
    rw [safraStep_label]
    cases hs : safraSurvives A t σ v
    · simp
    · simp only [↓reduceIte, iff_true]
      exact ((hsurv_iff v).mp hs).1
  refine
    { root_parent := by
        rw [safraStep_parent]
        simp [show (safraStage1 A t σ).parent (safraRoot Q) = none from hroot_par]
      parent_some_of_active := fun v hne hv => by
        have hsv := (hact_iff v).mp hv
        have hlab2 := ((hsurv_iff v).mp hsv).1
        have hlab1 : (s1.label v).Nonempty :=
          hlab2.mono (by unfold safraLabel2; exact Finset.filter_subset _ _)
        obtain ⟨p, hp⟩ := h6 v hne hlab1
        have hsp := hsurv_parent v p hp hsv
        exact ⟨p, by rw [safraStep_parent, hsv]; exact hp, (hact_iff p).mpr hsp⟩
      parent_none_of_empty := fun v hv => by
        have hnsv : safraSurvives A t σ v = false := by
          cases hs : safraSurvives A t σ v
          · rfl
          · exact absurd ((hact_iff v).mpr hs) hv
        simp [hnsv]
      child_ssubset := fun c p hcp => by
        rw [safraStep_parent] at hcp
        have hsc : safraSurvives A t σ c = true := by cases hs : safraSurvives A t σ c <;> simp_all
        have hcp1 : s1.parent c = some p := by simpa [hsc] using hcp
        have hsp : safraSurvives A t σ p = true := hsurv_parent c p hcp1 hsc
        have hng : safraIsGreen2 A t σ p = false :=
          ((hsurv_iff c).mp hsc).2 p (hpropAnc_mem c p hcp1)
        have hnotcov : ¬ (safraLabel2 A t σ p ⊆
            (Finset.univ.filter fun c' => s1.parent c' = some p).biUnion (safraLabel2 A t σ)) := by
          intro hcov
          have hg : safraIsGreen2 A t σ p = true :=
            (hgreen_iff p).mpr ⟨((hsurv_iff p).mp hsp).1, hcov⟩
          rw [hg] at hng; cases hng
        simp only [safraStep_label, hsc, hsp, ↓reduceIte]
        rw [Finset.ssubset_iff_of_subset (hlab2_sub c p hcp1)]
        obtain ⟨q, hqp, hqnot⟩ := Finset.not_subset.mp hnotcov
        refine ⟨q, hqp, fun hqc => hqnot ?_⟩
        exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcp1⟩, hqc⟩
      children_disjoint := fun c₁ c₂ p hc₁ hc₂ hne => by
        rw [safraStep_parent] at hc₁ hc₂
        have hsc₁ : safraSurvives A t σ c₁ = true := by
          cases hs : safraSurvives A t σ c₁ <;> simp_all
        have hsc₂ : safraSurvives A t σ c₂ = true := by
          cases hs : safraSurvives A t σ c₂ <;> simp_all
        have hp₁ : s1.parent c₁ = some p := by simpa [hsc₁] using hc₁
        have hp₂ : s1.parent c₂ = some p := by simpa [hsc₂] using hc₂
        simp only [safraStep_label, hsc₁, hsc₂, ↓reduceIte]
        rw [Finset.disjoint_left]
        intro q hq₁ hq₂
        unfold safraLabel2 at hq₁ hq₂
        rcases h4_total c₁ c₂ p hp₁ hp₂ hne with hord | hord
        · exact (Finset.mem_filter.mp hq₂).2 c₂ (mem_ancList_self _ _ _) c₁ hord
            (Finset.mem_filter.mp hq₁).1
        · exact (Finset.mem_filter.mp hq₁).2 c₁ (mem_ancList_self _ _ _) c₂ hord
            (Finset.mem_filter.mp hq₂).1
      children_strict_union := fun p hp => by
        have hsp := (hact_iff p).mp hp
        by_cases hgp : safraIsGreen2 A t σ p = true
        · obtain ⟨q, hqp⟩ := ((hsurv_iff p).mp hsp).1
          refine ⟨q, by simp [hsp, hqp], fun c hc => ?_⟩
          rw [safraStep_parent] at hc
          have hsc : safraSurvives A t σ c = true := by
            cases hs : safraSurvives A t σ c <;> simp_all
          have hcp1 : s1.parent c = some p := by simpa [hsc] using hc
          have hng := ((hsurv_iff c).mp hsc).2 p (hpropAnc_mem c p hcp1)
          rw [hgp] at hng; cases hng
        · have hnotcov : ¬ (safraLabel2 A t σ p ⊆
              (Finset.univ.filter fun c' =>
                s1.parent c' = some p).biUnion (safraLabel2 A t σ)) := by
            intro hcov
            exact hgp ((hgreen_iff p).mpr ⟨((hsurv_iff p).mp hsp).1, hcov⟩)
          obtain ⟨q, hqp, hqnot⟩ := Finset.not_subset.mp hnotcov
          refine ⟨q, by simp [hsp, hqp], fun c hc hqc => ?_⟩
          rw [safraStep_parent] at hc
          have hsc : safraSurvives A t σ c = true := by
            cases hs : safraSurvives A t σ c <;> simp_all
          have hcp1 : s1.parent c = some p := by simpa [hsc] using hc
          simp only [safraStep_label, hsc, ↓reduceIte] at hqc
          exact hqnot (Finset.mem_biUnion.mpr
            ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcp1⟩, hqc⟩)
      older_siblings := fun u v huv => by
        rw [safraStep_older] at huv
        simp only [Bool.and_eq_true] at huv
        obtain ⟨hne, p, hpu, hpv⟩ := h4_sib u v huv.2
        exact ⟨hne, p, by rw [safraStep_parent, huv.1.1]; exact hpu,
          by rw [safraStep_parent, huv.1.2]; exact hpv⟩
      older_irrefl := fun u => by
        rw [safraStep_older]
        simp [show (safraStage1 A t σ).older u u = false from h4_irrefl u]
      older_trans := fun u v w huv hvw => by
        rw [safraStep_older] at huv hvw ⊢
        simp only [Bool.and_eq_true] at huv hvw ⊢
        exact ⟨⟨huv.1.1, hvw.1.2⟩, h4_trans u v w huv.2 hvw.2⟩
      older_total := fun u v p hu hv hne => by
        rw [safraStep_parent] at hu hv
        have hsu : safraSurvives A t σ u = true := by cases hs : safraSurvives A t σ u <;> simp_all
        have hsv : safraSurvives A t σ v = true := by cases hs : safraSurvives A t σ v <;> simp_all
        have hpu : s1.parent u = some p := by simpa [hsu] using hu
        have hpv : s1.parent v = some p := by simpa [hsv] using hv
        simp only [safraStep_older, hsu, hsv, Bool.true_and]
        exact h4_total u v p hpu hpv hne }

/-- Every state along the run of `safraDRA A` on any ω-word `w` is a valid Safra tree. -/
theorem isValidSafra_run (A : NA.Buchi Q Symbol) (w : ωSequence Symbol) (k : ℕ) :
    IsValidSafra ((safraDRA A).run w k) := by
  induction k with
  | zero => exact isValidSafra_safraInit A
  | succ k ih => exact isValidSafra_safraStep ih (w k)

@[simp] theorem ancList_zero (par : SafraNode Q → Option (SafraNode Q)) (v : SafraNode Q) :
    ancList par 0 v = [v] := by rfl

theorem propAncList_eq (par : SafraNode Q → Option (SafraNode Q)) (B : ℕ) (v : SafraNode Q) :
    propAncList par B v = match par v with | none => [] | some p => ancList par B p := by rfl

theorem safraDRA_run_zero (A : NA.Buchi Q Symbol) (w : ωSequence Symbol) :
    (safraDRA A).run w 0 = safraInit A := by rfl

theorem safraDRA_run_succ (A : NA.Buchi Q Symbol) (w : ωSequence Symbol) (t : ℕ) :
    (safraDRA A).run w (t + 1) = safraStep A ((safraDRA A).run w t) (w t) := by rfl

theorem safraDRA_accept (A : NA.Buchi Q Symbol) :
    (safraDRA A).accept = Set.range fun v : SafraNode Q =>
      ({ t : SafraState Q | t.green v = true }, { t : SafraState Q | t.label v = ∅ }) := by rfl

theorem mem_safraLabel2_iff {A : NA.Buchi Q Symbol} {t : SafraState Q} {σ : Symbol}
    {v : SafraNode Q} {q : Q} :
    q ∈ safraLabel2 A t σ v ↔
      q ∈ (safraStage1 A t σ).label v ∧
        ∀ a ∈ ancList (safraStage1 A t σ).parent (Fintype.card Q + 1) v,
          ∀ u, (safraStage1 A t σ).older u a = true → q ∉ (safraStage1 A t σ).label u := by
  classical
  simp [safraLabel2]

theorem safraIsGreen2_eq_true_iff {A : NA.Buchi Q Symbol} {t : SafraState Q} {σ : Symbol}
    {p : SafraNode Q} :
    safraIsGreen2 A t σ p = true ↔
      (safraLabel2 A t σ p).Nonempty ∧
        ∀ q ∈ safraLabel2 A t σ p,
          ∃ c, (safraStage1 A t σ).parent c = some p ∧ q ∈ safraLabel2 A t σ c := by
  classical
  simp [safraIsGreen2, Finset.subset_iff, Finset.mem_biUnion]

theorem safraSurvives_eq_true_iff {A : NA.Buchi Q Symbol} {t : SafraState Q} {σ : Symbol}
    {v : SafraNode Q} :
    safraSurvives A t σ v = true ↔
      (safraLabel2 A t σ v).Nonempty ∧
        ∀ a ∈ propAncList (safraStage1 A t σ).parent (Fintype.card Q + 1) v,
          safraIsGreen2 A t σ a = false := by
  classical
  simp [safraSurvives]

/-- If the root of a valid Safra tree is empty, its Stage-1 label remains empty. -/
theorem safraStage1_root_label_of_empty {A : NA.Buchi Q Symbol} {t : SafraState Q}
    (ht : IsValidSafra t) (σ : Symbol) (hr : ¬ (t.label (safraRoot Q)).Nonempty) :
    (safraStage1 A t σ).label (safraRoot Q) = ∅ := by
  classical
  unfold safraStage1
  simp only [hr, ↓reduceIte]
  cases hsp : spawnParent A t (safraRoot Q) with
  | none => rfl
  | some p =>
    exfalso
    have hspec := (spawnParent_eq_some_iff ht).mp hsp
    obtain ⟨_, hsp_none, _⟩ := spawnSlot_spec ht
    have hpne : (t.label p).Nonempty := by
      by_contra hp0
      rw [hsp_none p hp0] at hspec; cases hspec.1
    exact hr (isValidSafra_root_nonempty_of_active ht hpne)

/-- Any Stage-1 node strictly older than an old active node `x` was already strictly older than
`x` in `t`. -/
theorem safraStage1_older_of_old {A : NA.Buchi Q Symbol} {t : SafraState Q} (ht : IsValidSafra t)
    (σ : Symbol) {u x : SafraNode Q} (hx : (t.label x).Nonempty)
    (hord : (safraStage1 A t σ).older u x = true) : t.older u x = true := by
  classical
  unfold safraStage1 at hord
  simp only [hx, and_true] at hord
  split_ifs at hord with hu
  · exact hord
  · cases hsp : spawnParent A t x with
    | none => simp [hsp] at hord
    | some p =>
      exfalso
      have hspec := (spawnParent_eq_some_iff ht).mp hsp
      obtain ⟨hsp_some, hsp_none, _⟩ := spawnSlot_spec ht
      have hpne : (t.label p).Nonempty := by
        by_contra hp0; rw [hsp_none p hp0] at hspec; cases hspec.1
      obtain ⟨w', hw', hnw'⟩ := hsp_some p hpne
      have heq : x = w' := Option.some.inj (hspec.1.symm.trans hw')
      exact hnw' (heq ▸ hx)

end SafraTree

end Papers.arxiv_2508_07963
