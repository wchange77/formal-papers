module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Cadilhac, Guillermo A. Pérez,
   "Acacia-Bonsai: A Modern Implementation of Downset-Based LTL Realizability",
   arXiv:2204.06079, https://arxiv.org/abs/2204.06079. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.Automata.ParityGame.ParityAutomaton
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Perm.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Index Appearance Record (Deterministic Rabin → Deterministic Parity Automaton)

Converts any deterministic transition system equipped with `m` Rabin acceptance pairs
`(good i, bad i)` into a finite-state `DeterministicParityAutomaton` using the standard
Index Appearance Record (IAR) construction, and establishes exact ω-language equivalence.

All proofs in this module use only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_06079

/-- Permutation list of `Fin m` tracking the ordering of Rabin pair indices. -/
@[ext]
structure IARPerm (m : ℕ) where
  /-- Ordered list of all `Fin m` indices. -/
  val : List (Fin m)
  /-- Proof that `val` is a permutation of `List.finRange m`. -/
  perm : val.Perm (List.finRange m)

instance instDecidableEqIARPerm (m : ℕ) : DecidableEq (IARPerm m) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) (by
    constructor
    · intro h; ext1; exact h
    · intro h; rw [h])

instance instFintypeIARPerm (m : ℕ) : Fintype (IARPerm m) where
  elems := ((List.finRange m).permutations.attach.map
    (fun x ↦ ⟨x.1, List.mem_permutations.mp x.2⟩)).toFinset
  complete x := by
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨⟨x.val, List.mem_permutations.mpr x.perm⟩, List.mem_attach _ _, rfl⟩

/-- State space for the Index Appearance Record (IAR) parity automaton: current base state `base`,
current ordering `order` of Rabin pair indices (most recently triggered `bad` indices at the front),
and emitted priority `prio < 2 * m + 2`. -/
@[ext]
structure IARState (S : Type*) (m : ℕ) where
  /-- Current state of the underlying deterministic transition system. -/
  base : S
  /-- Current index ordering of the `m` Rabin pairs. -/
  order : IARPerm m
  /-- Priority emitted on the incoming transition (`< 2 * m + 2`). -/
  prio : Fin (2 * m + 2)

instance instFintypeIARState {S : Type*} {m : ℕ} [Fintype S] :
    Fintype (IARState S m) :=
  Fintype.ofEquiv (S × IARPerm m × Fin (2 * m + 2))
    { toFun := fun x ↦ ⟨x.1, x.2.1, x.2.2⟩
      invFun := fun st ↦ (st.base, st.order, st.prio)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Priority contribution of position `p : Fin m` in `l` at state `s`. -/
def iarItemPrio {S : Type*} {m : ℕ} (good bad : Fin m → S → Bool)
    (s : S) (l : IARPerm m) (p : Fin m) : ℕ :=
  let i := l.val[p.1]'(by rw [l.perm.length_eq, List.length_finRange]; exact p.2)
  if bad i s then 2 * (m - 1 - p.1) + 1
  else if good i s then 2 * (m - 1 - p.1) + 2
  else 2 * m + 1

/-- Minimum priority over all positions `p : Fin m` (defaulting to the odd priority `2 * m + 1`). -/
def iarPriority {S : Type*} {m : ℕ} (good bad : Fin m → S → Bool)
    (s : S) (l : IARPerm m) : ℕ :=
  (List.finRange m).foldr (fun p acc ↦ min (iarItemPrio good bad s l p) acc) (2 * m + 1)

private theorem foldr_min_le_init {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    l.foldr (fun x acc ↦ min (f x) acc) init ≤ init := by
  induction l with
  | nil => exact le_rfl
  | cons a rest ih => exact (min_le_right _ _).trans ih

private theorem foldr_min_le_mem {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ)
    {x : α} (hx : x ∈ l) :
    l.foldr (fun y acc ↦ min (f y) acc) init ≤ f x := by
  induction l with
  | nil => simp at hx
  | cons a rest ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hx)

private theorem foldr_min_eq_or {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    l.foldr (fun y acc ↦ min (f y) acc) init = init ∨
      ∃ x ∈ l, l.foldr (fun y acc ↦ min (f y) acc) init = f x := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a rest ih =>
    simp only [List.foldr_cons]
    rcases min_cases (f a) (rest.foldr (fun y acc ↦ min (f y) acc) init) with
      ⟨hmin, _⟩ | ⟨hmin, _⟩
    · exact Or.inr ⟨a, List.mem_cons_self, hmin⟩
    · rw [hmin]
      rcases ih with h | ⟨x, hx, hfx⟩
      · exact Or.inl h
      · exact Or.inr ⟨x, List.mem_cons_of_mem a hx, hfx⟩

private theorem iarPriority_le_default {S : Type*} {m : ℕ} (good bad : Fin m → S → Bool)
    (s : S) (l : IARPerm m) :
    iarPriority good bad s l ≤ 2 * m + 1 :=
  foldr_min_le_init _ _ _

private theorem iarPriority_le {S : Type*} {m : ℕ} (good bad : Fin m → S → Bool)
    (s : S) (l : IARPerm m) (p : Fin m) :
    iarPriority good bad s l ≤ iarItemPrio good bad s l p :=
  foldr_min_le_mem _ _ _ (List.mem_finRange p)

private theorem iarPriority_eq_or {S : Type*} {m : ℕ} (good bad : Fin m → S → Bool)
    (s : S) (l : IARPerm m) :
    iarPriority good bad s l = 2 * m + 1 ∨
      ∃ p : Fin m, iarPriority good bad s l = iarItemPrio good bad s l p := by
  rcases foldr_min_eq_or (iarItemPrio good bad s l) (List.finRange m) (2 * m + 1) with
    h | ⟨p, _, hp⟩
  · exact Or.inl h
  · exact Or.inr ⟨p, hp⟩

private theorem filter_append_perm {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p ++ l.filter (fun x ↦ !p x)).Perm l := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons]
    cases hpa : p a with
    | true =>
      simp only [Bool.not_true]
      exact ih.cons a
    | false =>
      simp only [Bool.not_false]
      exact (List.perm_middle.trans (ih.cons a))

/-- Move-to-front update for `IARPerm m` moving all indices satisfying `p` to the front. -/
def moveToFront {m : ℕ} (p : Fin m → Bool) (l : IARPerm m) : IARPerm m :=
  ⟨l.val.filter p ++ l.val.filter (fun x ↦ !p x), (filter_append_perm p l.val).trans l.perm⟩

/-- Deterministic Parity Automaton constructed by the Index Appearance Record from `(s_init,
s_step, good, bad)`. -/
def iarDPA {α S : Type*} (s_init : S) (s_step : S → α → S)
    (m : ℕ) (good bad : Fin m → S → Bool) :
    DeterministicParityAutomaton α (IARState S m) where
  init := ⟨s_init, ⟨List.finRange m, List.Perm.refl _⟩, ⟨2 * m + 1, by omega⟩⟩
  step st a :=
    let s' := s_step st.base a
    let l' := moveToFront (fun i ↦ bad i s') st.order
    let prio : Fin (2 * m + 2) :=
      ⟨iarPriority good bad s' st.order,
        Nat.lt_succ_of_le (iarPriority_le_default good bad s' st.order)⟩
    ⟨s', l', prio⟩
  priority st := st.prio.1

/-- Deterministic state run of the underlying transition system `(s_init, s_step)` on `w`. -/
def iarBaseRun {α S : Type*} (s_init : S) (s_step : S → α → S) (w : ℕ → α) : ℕ → S
  | 0 => s_init
  | n + 1 => s_step (iarBaseRun s_init s_step w n) (w n)

/-- Initial state of `iarBaseRun`. -/
theorem iarBaseRun_zero {α S : Type*} (s_init : S) (s_step : S → α → S) (w : ℕ → α) :
    iarBaseRun s_init s_step w 0 = s_init := by rw [iarBaseRun]

/-- Step equation for `iarBaseRun`. -/
theorem iarBaseRun_succ {α S : Type*} (s_init : S) (s_step : S → α → S)
    (w : ℕ → α) (n : ℕ) :
    iarBaseRun s_init s_step w (n + 1) = s_step (iarBaseRun s_init s_step w n) (w n) := by
  rw [iarBaseRun]

private theorem iarDPA_run_fst {α S : Type*} (s_init : S) (s_step : S → α → S)
    (m : ℕ) (good bad : Fin m → S → Bool) (w : ℕ → α) (n : ℕ) :
    ((iarDPA s_init s_step m good bad).run w n).base = iarBaseRun s_init s_step w n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [DeterministicParityAutomaton.run_succ]
    exact congrFun (congrArg s_step ih) (w k)

private theorem iarDPA_run_succ_perm {α S : Type*} (s_init : S) (s_step : S → α → S)
    (m : ℕ) (good bad : Fin m → S → Bool) (w : ℕ → α) (n : ℕ) :
    ((iarDPA s_init s_step m good bad).run w (n + 1)).order =
      moveToFront (fun i ↦ bad i (iarBaseRun s_init s_step w (n + 1)))
        ((iarDPA s_init s_step m good bad).run w n).order := by
  rw [DeterministicParityAutomaton.run_succ]
  exact congrArg (fun x ↦ moveToFront (fun i ↦ bad i (s_step x (w n))) _)
    (iarDPA_run_fst s_init s_step m good bad w n)

private theorem iarDPA_run_succ_prio {α S : Type*} (s_init : S) (s_step : S → α → S)
    (m : ℕ) (good bad : Fin m → S → Bool) (w : ℕ → α) (n : ℕ) :
    (iarDPA s_init s_step m good bad).priority
        ((iarDPA s_init s_step m good bad).run w (n + 1)) =
      iarPriority good bad (iarBaseRun s_init s_step w (n + 1))
        ((iarDPA s_init s_step m good bad).run w n).order := by
  rw [DeterministicParityAutomaton.run_succ]
  exact congrArg (fun x ↦ iarPriority good bad (s_step x (w n)) _)
    (iarDPA_run_fst s_init s_step m good bad w n)

private theorem mem_iarPerm {m : ℕ} (l : IARPerm m) (i : Fin m) : i ∈ l.val :=
  l.perm.mem_iff.mpr (List.mem_finRange i)

private theorem nodup_iarPerm {m : ℕ} (l : IARPerm m) : l.val.Nodup :=
  l.perm.nodup_iff.mpr (List.nodup_finRange m)

private theorem length_iarPerm {m : ℕ} (l : IARPerm m) : l.val.length = m := by
  rw [l.perm.length_eq, List.length_finRange]

private theorem idxOf_lt_m {m : ℕ} (l : IARPerm m) (i : Fin m) : l.val.idxOf i < m := by
  have h := List.idxOf_lt_length_of_mem (mem_iarPerm l i)
  rwa [length_iarPerm l] at h

private theorem moveToFront_idxOf_spec {m : ℕ} (p : Fin m → Bool) (l : IARPerm m)
    {i : Fin m} (hpi : p i = false) :
    l.val.idxOf i ≤ (moveToFront p l).val.idxOf i ∧
    ((moveToFront p l).val.idxOf i = l.val.idxOf i →
      (∀ (q : Fin m), l.val.idxOf i ≤ q.1 →
        p (l.val[q.1]'(by rw [length_iarPerm l]; exact q.2)) = false) ∧
      (moveToFront p l).val.drop (l.val.idxOf i) = l.val.drop (l.val.idxOf i)) := by
  have hmem := mem_iarPerm l i
  have hnd := nodup_iarPerm l
  obtain ⟨a, b, hab⟩ := List.append_of_mem hmem
  have hnd_ab := hnd
  rw [hab, List.nodup_append, List.nodup_cons] at hnd_ab
  have hia : i ∉ a := fun h ↦ hnd_ab.2.2 i h i List.mem_cons_self rfl
  have hib : i ∉ b := hnd_ab.2.1.1
  have hidx_l : l.val.idxOf i = a.length := by
    rw [hab, List.idxOf_append_of_notMem hia, List.idxOf_cons_self, Nat.add_zero]
  have hmtf : (moveToFront p l).val =
      (a.filter p ++ b.filter p) ++ (a.filter (fun x ↦ !p x) ++ i :: b.filter (fun x ↦ !p x)) := by
    simp [moveToFront, hab, List.filter_append, hpi, List.append_assoc]
  have hni_left : i ∉ (a.filter p ++ b.filter p) ++ a.filter (fun x ↦ !p x) := by
    simp only [List.mem_append, List.mem_filter, not_or]
    exact ⟨⟨fun h ↦ hia h.1, fun h ↦ hib h.1⟩, fun h ↦ hia h.1⟩
  have hidx_mtf : (moveToFront p l).val.idxOf i =
      (a.filter p).length + (b.filter p).length + (a.filter (fun x ↦ !p x)).length := by
    rw [hmtf, show (a.filter p ++ b.filter p) ++ (a.filter (fun x ↦ !p x) ++
        i :: b.filter (fun x ↦ !p x)) =
      ((a.filter p ++ b.filter p) ++ a.filter (fun x ↦ !p x)) ++
        (i :: b.filter (fun x ↦ !p x)) by simp [List.append_assoc]]
    rw [List.idxOf_append_of_notMem hni_left, List.idxOf_cons_self, Nat.add_zero,
      List.length_append, List.length_append]
  have hlen_a : (a.filter p).length + (a.filter (fun x ↦ !p x)).length = a.length := by
    have := (filter_append_perm p a).length_eq
    rwa [List.length_append] at this
  have hle : l.val.idxOf i ≤ (moveToFront p l).val.idxOf i := by omega
  refine ⟨hle, fun heq ↦ ?_⟩
  have hbf_zero : (b.filter p).length = 0 := by omega
  have hbf_nil : b.filter p = [] := List.eq_nil_of_length_eq_zero hbf_zero
  have hb_false : ∀ x ∈ b, p x = false := by
    intro x hx
    by_contra hxt
    have hpx : p x = true := Bool.eq_true_of_not_eq_false hxt
    have hxmem : x ∈ b.filter p := List.mem_filter.mpr ⟨hx, hpx⟩
    rw [hbf_nil] at hxmem
    simp at hxmem
  have hbf_not : b.filter (fun x ↦ !p x) = b := by
    rw [List.filter_eq_self]
    intro x hx
    simp [hb_false x hx]
  refine ⟨fun q hq ↦ ?_, ?_⟩
  · have hq_len : q.1 < l.val.length := by rw [length_iarPerm l]; exact q.2
    rw [hidx_l] at hq
    have hmem_drop : l.val[q.1]'hq_len ∈ l.val.drop a.length := by
      have hgm := List.getElem_mem (l := l.val.drop a.length) (n := q.1 - a.length)
        (by rw [List.length_drop]; omega)
      rw [List.getElem_drop] at hgm
      convert hgm using 2
      omega
    have hdrop_l : l.val.drop a.length = i :: b := by rw [hab, List.drop_left]
    rw [hdrop_l, List.mem_cons] at hmem_drop
    rcases hmem_drop with heqi | hmem_b
    · rw [heqi, hpi]
    · exact hb_false _ hmem_b
  · have hpref_len : (a.filter p ++ a.filter (fun x ↦ !p x)).length = a.length := by
      rw [List.length_append, hlen_a]
    have hmtf_eq : (moveToFront p l).val =
        (a.filter p ++ a.filter (fun x ↦ !p x)) ++ (i :: b) := by
      rw [hmtf, hbf_nil, hbf_not, List.append_nil]
      simp [List.append_assoc]
    rw [hidx_l, hmtf_eq, hab, List.drop_left' hpref_len, List.drop_left]

private theorem drop_eq_of_no_bad_suffix {m : ℕ} (p : Fin m → Bool) (l : IARPerm m)
    {k : ℕ} (hk : k ≤ m)
    (hno : ∀ q : Fin m, k ≤ q.1 → p (l.val[q.1]'(by rw [length_iarPerm l]; exact q.2)) = false) :
    (moveToFront p l).val.drop k = l.val.drop k := by
  have hlen : l.val.length = m := length_iarPerm l
  let a := l.val.take k
  let b := l.val.drop k
  have hab : l.val = a ++ b := (List.take_append_drop k l.val).symm
  have hal : a.length = k := by simp [a, hlen, hk]
  have hb_false : ∀ x ∈ b, p x = false := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hx
    have hrb : k + r < m := by
      have : r < (l.val.drop k).length := hr
      rw [List.length_drop, hlen] at this; omega
    have hr' := hno ⟨k + r, hrb⟩ (by simp)
    simpa [b, List.getElem_drop] using hr'
  have hbf_nil : b.filter p = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx; simp [hb_false x hx]
  have hbf_not : b.filter (fun x ↦ !p x) = b := by
    rw [List.filter_eq_self]
    intro x hx; simp [hb_false x hx]
  have hmtf : (moveToFront p l).val = (a.filter p ++ a.filter (fun x ↦ !p x)) ++ b := by
    simp [moveToFront, hab, List.filter_append, hbf_nil, hbf_not]
  have hpref_len : (a.filter p ++ a.filter (fun x ↦ !p x)).length = k := by
    rw [List.length_append, ← List.length_append, (filter_append_perm p a).length_eq, hal]
  rw [hmtf, List.drop_left' hpref_len]

/-- Exact ω-language equivalence for the Index Appearance Record (`iarDPA`): `iarDPA` accepts `w`
iff there exists a Rabin index `i : Fin m` whose `good i` holds infinitely often and `bad i` holds
only finitely often along the base run. -/
theorem iarDPA_accepts_iff {α S : Type*}
    (s_init : S) (s_step : S → α → S) (m : ℕ) (good bad : Fin m → S → Bool)
    (w : ℕ → α) :
    (iarDPA s_init s_step m good bad).Accepts w ↔
      ∃ i : Fin m,
        (∃ᶠ n in Filter.atTop, good i (iarBaseRun s_init s_step w n) = true) ∧
        (∀ᶠ n in Filter.atTop, bad i (iarBaseRun s_init s_step w n) = false) := by
  let M := iarDPA s_init s_step m good bad
  have hfin_rng : (Set.range M.priority).Finite := by
    refine (Set.finite_lt_nat (2 * m + 2)).subset ?_
    rintro _ ⟨st, rfl⟩
    exact st.prio.2
  rw [M.accepts_of_finite_range_iff hfin_rng w]
  let s : ℕ → S := iarBaseRun s_init s_step w
  let l : ℕ → IARPerm m := fun n ↦ (M.run w n).order
  have hl_succ : ∀ n, l (n + 1) = moveToFront (fun i ↦ bad i (s (n + 1))) (l n) :=
    iarDPA_run_succ_perm s_init s_step m good bad w
  have hprio_succ : ∀ n, M.priority (M.run w (n + 1)) = iarPriority good bad (s (n + 1)) (l n) :=
    iarDPA_run_succ_prio s_init s_step m good bad w
  constructor
  · intro heven
    let c := M.minInfPriority w
    have hc_even : Even c := heven
    have hc_mem : c ∈ M.infOftenPriorities w :=
      M.toParityGame.minInfPriority_mem_infOftenPriorities hfin_rng (M.run w)
    rw [M.mem_infOftenPriorities_iff, Filter.frequently_atTop] at hc_mem
    have hc_le : c ≤ 2 * m := by
      rcases hc_mem 1 with ⟨n, hn1, hpn⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn1
      have hkn : M.priority (M.run w (k + 1)) ≤ 2 * m + 1 := by
        rw [hprio_succ]; exact iarPriority_le_default _ _ _ _
      rw [Nat.add_comm 1 k] at hpn
      rw [hpn] at hkn
      rcases hc_even with ⟨t, ht⟩
      omega
    obtain ⟨N₀, hN₀⟩ := M.toParityGame.eventually_le_priority_of_minInfPriority (play := M.run w)
    have hodd_c : c ≠ 2 * m + 1 := by
      rcases hc_even with ⟨t, ht⟩; omega
    have hitem_c : ∃ p₀ : Fin m, c = 2 * (m - 1 - p₀.1) + 2 := by
      rcases hc_mem (N₀ + 1) with ⟨n, hn_ge, hpn⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ n)
      have hpr := hprio_succ k
      rw [Nat.add_comm 1 k] at hpn
      rw [hpn] at hpr
      rcases iarPriority_eq_or good bad (s (k + 1)) (l k) with hdef | ⟨p, hp⟩
      · rw [← hpr] at hdef; exact absurd hdef hodd_c
      · rw [← hpr, iarItemPrio] at hp
        split_ifs at hp with hb hg
        · rcases hc_even with ⟨t, ht⟩; omega
        · exact ⟨p, hp⟩
        · rw [← hp] at hodd_c; exact absurd rfl hodd_c
    rcases hitem_c with ⟨p₀, hc_eq⟩
    have hno_bad : ∀ n ≥ N₀, ∀ q : Fin m, p₀.1 ≤ q.1 →
        bad ((l n).val[q.1]'(by rw [length_iarPerm]; exact q.2)) (s (n + 1)) = false := by
      intro n hn q hq
      have hge := hN₀ (n + 1) (by omega)
      change c ≤ M.priority (M.run w (n + 1)) at hge
      rw [hprio_succ n] at hge
      have hle_item := iarPriority_le good bad (s (n + 1)) (l n) q
      have hc_le_item := hge.trans hle_item
      by_contra hbt
      have hbq : bad ((l n).val[q.1]'(by rw [length_iarPerm]; exact q.2)) (s (n + 1)) = true :=
        Bool.eq_true_of_not_eq_false hbt
      have hitem_eq : iarItemPrio good bad (s (n + 1)) (l n) q = 2 * (m - 1 - q.1) + 1 := by
        simp [iarItemPrio, hbq]
      rw [hitem_eq, hc_eq] at hc_le_item
      omega
    have hdrop_const : ∀ n ≥ N₀, (l n).val.drop p₀.1 = (l N₀).val.drop p₀.1 := by
      intro n hn
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [← Nat.add_assoc, hl_succ, drop_eq_of_no_bad_suffix _ _ (le_of_lt p₀.2)
          (hno_bad (N₀ + d) (by omega)), ih (by omega)]
    let i₀ : Fin m := (l N₀).val[p₀.1]'(by rw [length_iarPerm]; exact p₀.2)
    have hl_at_p₀ : ∀ n ≥ N₀, (l n).val[p₀.1]'(by rw [length_iarPerm]; exact p₀.2) = i₀ := by
      intro n hn
      have hd := congrArg (fun xs ↦ xs[0]?) (hdrop_const n hn)
      simp only [List.getElem?_drop, Nat.add_zero] at hd
      have h1 : p₀.1 < (l n).val.length := by rw [length_iarPerm]; exact p₀.2
      have h2 : p₀.1 < (l N₀).val.length := by rw [length_iarPerm]; exact p₀.2
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hd
      injection hd
    refine ⟨i₀, ?_, ?_⟩
    · rw [Filter.frequently_atTop]
      intro K
      rcases hc_mem (max K (N₀ + 1)) with ⟨n, hn_ge, hpn⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : N₀ + 1 ≤ n)
      have hnk : N₀ ≤ N₀ + k := by omega
      have hpr := hprio_succ (N₀ + k)
      have hpn' : M.priority (M.run w ((N₀ + k) + 1)) = c := by
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hpn
      rw [hpn'] at hpr
      rcases iarPriority_eq_or good bad (s (N₀ + k + 1)) (l (N₀ + k)) with hdef | ⟨p, hp⟩
      · rw [← hpr] at hdef; exact absurd hdef hodd_c
      · rw [← hpr, iarItemPrio] at hp
        split_ifs at hp with hb hg
        · rcases hc_even with ⟨t, ht⟩; omega
        · have hp_eq : p.1 = p₀.1 := by rw [hc_eq] at hp; omega
          have hp_fin : p = p₀ := Fin.ext hp_eq
          subst hp_fin
          refine ⟨N₀ + k + 1, by omega, ?_⟩
          simpa [hl_at_p₀ (N₀ + k) hnk] using hg
        · rw [← hp] at hodd_c; exact absurd rfl hodd_c
    · rw [Filter.eventually_atTop]
      refine ⟨N₀ + 1, fun n hn ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      have hnb := hno_bad (N₀ + k) (by omega) p₀ le_rfl
      rw [hl_at_p₀ (N₀ + k) (by omega)] at hnb
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using hnb
  · rintro ⟨i, hgood, hbad⟩
    rw [Filter.eventually_atTop] at hbad
    obtain ⟨N₀, hN₀⟩ := hbad
    have hidx_mono : ∀ n ≥ N₀, (l n).val.idxOf i ≤ (l (n + 1)).val.idxOf i := by
      intro n hn
      rw [hl_succ]
      exact (moveToFront_idxOf_spec _ _ (hN₀ (n + 1) (by omega))).1
    have hidx_mono_le : ∀ a b, N₀ ≤ a → a ≤ b → (l a).val.idxOf i ≤ (l b).val.idxOf i := by
      intro a b ha hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => exact le_rfl
      | succ d ih => exact (ih (by omega)).trans (hidx_mono (a + d) (by omega))
    let maxIdx := sSup {k | ∃ n ≥ N₀, (l n).val.idxOf i = k}
    have hne_idx : ({k | ∃ n ≥ N₀, (l n).val.idxOf i = k} : Set ℕ).Nonempty :=
      ⟨(l N₀).val.idxOf i, N₀, le_rfl, rfl⟩
    have hbdd_idx : BddAbove {k | ∃ n ≥ N₀, (l n).val.idxOf i = k} :=
      ⟨m, by rintro _ ⟨n, _, rfl⟩; exact le_of_lt (idxOf_lt_m (l n) i)⟩
    have hmem_max : maxIdx ∈ {k | ∃ n ≥ N₀, (l n).val.idxOf i = k} :=
      Nat.sSup_mem hne_idx hbdd_idx
    rcases hmem_max with ⟨N₁, hN₁_ge, hN₁_eq⟩
    have hidx_const : ∀ n ≥ N₁, (l n).val.idxOf i = maxIdx := by
      intro n hn
      apply le_antisymm
      · exact le_csSup hbdd_idx ⟨n, le_trans hN₁_ge hn, rfl⟩
      · exact hN₁_eq ▸ hidx_mono_le N₁ n hN₁_ge hn
    have hp₀_lt : maxIdx < m := hN₁_eq ▸ idxOf_lt_m (l N₁) i
    let p₀ : Fin m := ⟨maxIdx, hp₀_lt⟩
    have hno_bad : ∀ n ≥ N₁, ∀ q : Fin m, p₀.1 ≤ q.1 →
        bad ((l n).val[q.1]'(by rw [length_iarPerm]; exact q.2)) (s (n + 1)) = false := by
      intro n hn q hq
      have heq_idx : (l (n + 1)).val.idxOf i = (l n).val.idxOf i := by
        rw [hidx_const (n + 1) (by omega), hidx_const n hn]
      rw [hl_succ] at heq_idx
      have hspec := (moveToFront_idxOf_spec (fun x ↦ bad x (s (n + 1))) (l n)
        (hN₀ (n + 1) (by omega))).2 heq_idx
      exact hspec.1 q (by rw [hidx_const n hn]; exact hq)
    have hl_at_p₀ : ∀ n ≥ N₁, (l n).val[p₀.1]'(by rw [length_iarPerm]; exact p₀.2) = i := by
      intro n hn
      have hidx := hidx_const n hn
      have hlen_lt : (l n).val.idxOf i < (l n).val.length :=
        List.idxOf_lt_length_of_mem (mem_iarPerm (l n) i)
      have hget : (l n).val[(l n).val.idxOf i]'hlen_lt = i := List.getElem_idxOf hlen_lt
      simpa [p₀, hidx] using hget
    have heven_le : ∀ d, d ∈ M.infOftenPriorities w → d ≤ 2 * (m - 1 - p₀.1) + 2 → Even d := by
      intro d hd hdle
      rw [M.mem_infOftenPriorities_iff, Filter.frequently_atTop] at hd
      rcases hd (N₁ + 1) with ⟨n, hn_ge, hpn⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn_ge
      have hpr := hprio_succ (N₁ + k)
      have hpn' : M.priority (M.run w ((N₁ + k) + 1)) = d := by
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hpn
      rw [hpn'] at hpr
      rcases iarPriority_eq_or good bad (s (N₁ + k + 1)) (l (N₁ + k)) with hdef | ⟨q, hq⟩
      · rw [← hpr] at hdef; have hpm := p₀.2; omega
      · rw [← hpr, iarItemPrio] at hq
        split_ifs at hq with hb hg
        · by_cases hqp : p₀.1 ≤ q.1
          · have hnb := hno_bad (N₁ + k) (by omega) q hqp
            rw [hnb] at hb; simp at hb
          · have hqm := q.2; have hpm := p₀.2; omega
        · rw [hq]; exact ⟨m - 1 - q.1 + 1, by omega⟩
        · have hpm := p₀.2; omega
    have hle_good : ∃ᶠ n in Filter.atTop, M.priority (M.run w n) ≤ 2 * (m - 1 - p₀.1) + 2 := by
      rw [Filter.frequently_atTop] at hgood ⊢
      intro K
      rcases hgood (max K (N₁ + 1)) with ⟨n, hn_ge, hgn⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : N₁ + 1 ≤ n)
      refine ⟨(N₁ + 1) + k, by omega, ?_⟩
      have hpr := hprio_succ (N₁ + k)
      have hle_p₀ := iarPriority_le good bad (s (N₁ + k + 1)) (l (N₁ + k)) p₀
      have hnb := hno_bad (N₁ + k) (by omega) p₀ le_rfl
      rw [hl_at_p₀ (N₁ + k) (by omega)] at hnb
      have hgn' : good i (s (N₁ + k + 1)) = true := by
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hgn
      have hitem : iarItemPrio good bad (s (N₁ + k + 1)) (l (N₁ + k)) p₀ =
          2 * (m - 1 - p₀.1) + 2 := by
        simp [iarItemPrio, hl_at_p₀ (N₁ + k) (by omega), hnb, hgn']
      rw [show N₁ + 1 + k = N₁ + k + 1 by omega, hpr]
      exact hle_p₀.trans_eq hitem
    have hex_le : ∃ c ∈ M.infOftenPriorities w, c ≤ 2 * (m - 1 - p₀.1) + 2 := by
      have : ∃ c ≤ 2 * (m - 1 - p₀.1) + 2, ∃ᶠ n in Filter.atTop, M.priority (M.run w n) = c := by
        by_contra hall
        push Not at hall
        have hev : ∀ᶠ n in Filter.atTop, 2 * (m - 1 - p₀.1) + 2 < M.priority (M.run w n) := by
          have hall_fin : ∀ t : Finset ℕ, (∀ c ∈ t, c ≤ 2 * (m - 1 - p₀.1) + 2) →
              ∀ᶠ n in Filter.atTop, ∀ c ∈ t, M.priority (M.run w n) ≠ c := by
            intro t
            induction t using Finset.induction with
            | empty => intro _; simp
            | @insert c t hc ih =>
              intro hle
              simp only [Finset.mem_insert, forall_eq_or_imp]
              exact (hall c (hle c (Finset.mem_insert_self _ _))).and
                (ih fun x hx ↦ hle x (Finset.mem_insert_of_mem hx))
          have hfin := hall_fin (Finset.range (2 * (m - 1 - p₀.1) + 3)) (fun c hc ↦ by
            rw [Finset.mem_range] at hc; omega)
          exact hfin.mono fun n hn ↦ by
            by_contra hle; exact hn (M.priority (M.run w n)) (Finset.mem_range.mpr (by omega)) rfl
        exact (hle_good.and_eventually hev).exists.elim fun n ⟨h1, h2⟩ ↦ by omega
      rcases this with ⟨c, hcle, hcinf⟩
      exact ⟨c, hcinf, hcle⟩
    rcases hex_le with ⟨c, hcinf, hcle⟩
    have hmin_le : M.minInfPriority w ≤ 2 * (m - 1 - p₀.1) + 2 :=
      (M.toParityGame.le_of_mem_infOftenPriorities hcinf).trans hcle
    exact heven_le (M.minInfPriority w)
      (M.toParityGame.minInfPriority_mem_infOftenPriorities hfin_rng (M.run w)) hmin_le

attribute [nolint defsWithUnderscore]
  IARPerm.val IARState.base IARState.order IARState.prio iarBaseRun iarDPA iarItemPrio iarPriority
  instDecidableEqIARPerm instFintypeIARPerm instFintypeIARState moveToFront

end Papers.arxiv_2204_06079
