module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Ramanujam, "Reasoning about Emergence of
   Collective Memory", arXiv:2106.11505v1, https://arxiv.org/abs/2106.11505v1, DOI:
   https://doi.org/10.4204/EPTCS.335.26. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11505.Defs

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Decidability of Emergence of Collective Memory (Theorem 2, Part 1)

This module proves the first half of Theorem 2 (`main.tex:583–585`) of R. Ramanujam,
*Reasoning about Emergence of Collective Memory* (`arXiv:2106.11505`): given a memory system `M`,
checking whether `M` supports emergence of collective memory is constructively decidable.

## Main results

- `decidableReflTransGenFin`: constructive decidability of reachability on any finite graph.
- `MemorySystem.supportsCollectiveMemory_iff_bscc`: `M` supports emergence of collective memory
  iff every bottom strongly connected component (BSCC) reachable from `M.init` is monochromatic.
- `MemorySystem.decidableSupportsCollectiveMemory`: constructive `Decidable` instance for
  `M.SupportsCollectiveMemory` (Theorem 2, Part 1).
- `MemorySystem.supportsCollectiveMemoryNbdFair_iff_fairSCC` and
  `MemorySystem.decidableSupportsCollectiveMemoryNbdFair`: decidability under the weaker
  neighbourhood-fairness reading as well.
-/

public section

namespace Papers.arxiv_2106_11505

/-! ### Constructive reachability on finite graphs -/

section FinGraphReach

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Bounded reachability in at most `n` steps of a relation `E`. -/
@[expose] def ReachIn (E : V → V → Prop) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | n + 1, u, v => ReachIn E n u v ∨ ∃ w : V, ReachIn E n u w ∧ E w v

instance instDecidableReachIn (E : V → V → Prop) [DecidableRel E] (n : ℕ) :
    DecidableRel (ReachIn E n) := by
  induction n with
  | zero =>
    intro u v
    exact inferInstanceAs (Decidable (u = v))
  | succ n ih =>
    intro u v
    have := ih
    exact inferInstanceAs (Decidable (ReachIn E n u v ∨ ∃ w : V, ReachIn E n u w ∧ E w v))

omit [Fintype V] [DecidableEq V] in
/-- Bounded reachability implies `ReflTransGen`. -/
theorem reflTransGen_of_reachIn {E : V → V → Prop} {n : ℕ} {u v : V}
    (h : ReachIn E n u v) : Relation.ReflTransGen E u v := by
  induction n generalizing v with
  | zero =>
    dsimp [ReachIn] at h
    subst h
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    rcases h with h | ⟨w, hw, he⟩
    · exact ih h
    · exact Relation.ReflTransGen.tail (ih hw) he

omit [Fintype V] [DecidableEq V] in
/-- `ReachIn` is monotone in the step bound. -/
theorem reachIn_mono {E : V → V → Prop} {m n : ℕ} {u v : V} (hmn : m ≤ n)
    (h : ReachIn E m u v) : ReachIn E n u v := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact Or.inl ih

omit [Fintype V] [DecidableEq V] in
/-- A list walk of length `m + 1` gives `ReachIn E m`. -/
private theorem reachIn_of_list_walk {E : V → V → Prop} :
    ∀ (L : List V) (u v : V), L ≠ [] → L.head? = some u → L.getLast? = some v →
      (∀ i : ℕ, (hi : i + 1 < L.length) → E L[i] L[i + 1]) →
      ReachIn E (L.length - 1) u v := by
  intro L
  induction L using List.reverseRecOn with
  | nil => intro u v hne; exact absurd rfl hne
  | append_singleton as b ih =>
    intro u v _ hhd hlast hstep
    cases as with
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hhd
      simp only [List.nil_append, List.getLast?_singleton, Option.some.injEq] at hlast
      subst hhd; subst hlast
      rfl
    | cons a rest =>
      have hne' : a :: rest ≠ [] := List.cons_ne_nil a rest
      have hhd' : (a :: rest).head? = some u := by simpa using hhd
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b []),
        List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      let w := (a :: rest).getLast hne'
      have hw_last : (a :: rest).getLast? = some w := List.getLast?_eq_some_getLast hne'
      have hreach_w : ReachIn E ((a :: rest).length - 1) u w := by
        apply ih u w hne' hhd' hw_last
        intro i hi
        have hstep_i := hstep i (by rw [List.length_append, List.length_singleton]; omega)
        rwa [List.getElem_append_left (Nat.lt_of_succ_lt hi),
             List.getElem_append_left hi] at hstep_i
      have hlen : ((a :: rest) ++ [b]).length - 1 = ((a :: rest).length - 1) + 1 := by
        simp
      rw [hlen]
      right
      refine ⟨w, hreach_w, ?_⟩
      have hi_lt : (a :: rest).length - 1 + 1 < ((a :: rest) ++ [b]).length := by simp
      have hs := hstep ((a :: rest).length - 1) hi_lt
      have hleft : ((a :: rest) ++ [b])[(a :: rest).length - 1] = w := by
        rw [List.getElem_append_left (by simp)]
        exact (List.getLast_eq_getElem hne').symm
      have hright : ((a :: rest) ++ [b])[(a :: rest).length - 1 + 1] = b := by
        have heq : (a :: rest).length - 1 + 1 = (a :: rest).length := by simp
        simp only [heq]
        rw [List.getElem_append_right le_rfl]
        simp
      rwa [hleft, hright] at hs

omit [Fintype V] [DecidableEq V] in
/-- Every `ReflTransGen` path admits a list walk. -/
theorem exists_list_walk_of_reflTransGen {E : V → V → Prop} {u v : V}
    (h : Relation.ReflTransGen E u v) :
    ∃ L : List V, L ≠ [] ∧ L.head? = some u ∧ L.getLast? = some v ∧
      ∀ i : ℕ, (hi : i + 1 < L.length) → E L[i] L[i + 1] := by
  induction h with
  | refl =>
    exact ⟨[u], List.cons_ne_nil _ _, rfl, rfl, fun i hi ↦ by simp at hi⟩
  | @tail w z _ he ih =>
    rcases ih with ⟨L, hne, hhd, hlast, hstep⟩
    refine ⟨L ++ [z], by simp, ?_, by simp, fun i hi ↦ ?_⟩
    · cases L with
      | nil => exact absurd rfl hne
      | cons a as => simpa using hhd
    · simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i + 1 < L.length
      · rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt), List.getElem_append_left hlt]
        exact hstep i hlt
      · have hi_eq : i + 1 = L.length := by omega
        have hi_lt : i < L.length := by omega
        rw [List.getElem_append_left hi_lt, List.getElem_append_right (by omega)]
        simp only [List.getElem_singleton]
        have hli : L[i] = w := by
          have hl := List.getLast?_eq_some_getLast hne
          rw [hlast] at hl
          injection hl with hl'
          rw [hl', List.getLast_eq_getElem]
          congr 1; omega
        rwa [hli]

omit [DecidableEq V] in
/-- Every `ReflTransGen` path in a finite graph has a simple walk of length `≤ Fintype.card V + 1`,
so `Relation.ReflTransGen E u v` is equivalent to `ReachIn E (Fintype.card V) u v`. -/
theorem reflTransGen_iff_reachIn_card (E : V → V → Prop) (u v : V) :
    Relation.ReflTransGen E u v ↔ ReachIn E (Fintype.card V) u v := by
  constructor
  · intro h
    -- Take a walk of minimum length.
    have hex : ∃ n : ℕ, ∃ L : List V, L.length = n ∧ L ≠ [] ∧ L.head? = some u ∧
        L.getLast? = some v ∧ ∀ i : ℕ, (hi : i + 1 < L.length) → E L[i] L[i + 1] := by
      obtain ⟨L, hne, hhd, hlast, hst⟩ := exists_list_walk_of_reflTransGen h
      exact ⟨L.length, L, rfl, hne, hhd, hlast, hst⟩
    classical
    let n := Nat.find hex
    obtain ⟨L, hlen, hne, hhd, hlast, hst⟩ := Nat.find_spec hex
    have hle_card : L.length ≤ Fintype.card V := by
      by_contra hgt
      push Not at hgt
      -- By pigeonhole, some vertex repeats at `a < b`.
      have hcard_lt : Fintype.card V < Fintype.card (Fin L.length) := by
        simpa [Fintype.card_fin] using hgt
      obtain ⟨p, q, hpq, heq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin L.length ↦ L[i.val]) hcard_lt
      have hlt : p.val < q.val ∨ q.val < p.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hpq)
      -- WLOG `i < j` with `L[i] = L[j]`.
      obtain ⟨i, j, hij, hj_lt, hij_eq⟩ :
          ∃ i j : ℕ, i < j ∧ j < L.length ∧
            ∃ (hi : i < L.length) (hj : j < L.length), L[i]'hi = L[j]'hj := by
        rcases hlt with h1 | h2
        · exact ⟨p.val, q.val, h1, q.isLt, p.isLt, q.isLt, heq⟩
        · exact ⟨q.val, p.val, h2, p.isLt, q.isLt, p.isLt, heq.symm⟩
      rcases hij_eq with ⟨hi_lt, _, hij_eq⟩
      -- Excise the cycle `(i, j]` to get a strictly shorter walk `L' = L.take i ++ L.drop j`.
      let L' := L.take i ++ L.drop j
      have hlen' : L'.length < n := by
        simp only [L', List.length_append, List.length_take, List.length_drop]
        omega
      have hdrop_ne : L.drop j ≠ [] := by
        intro hd
        have := congrArg List.length hd
        simp at this
        omega
      have hne' : L' ≠ [] := by simp [L', hdrop_ne]
      have hhd' : L'.head? = some u := by
        by_cases hi0 : i = 0
        · subst hi0
          simp only [L', List.take_zero, List.nil_append]
          cases hd : L.drop j with
          | nil => exact absurd hd hdrop_ne
          | cons x xs =>
            have hx : x = L[j]'hj_lt := by
              have hget := congrArg (fun l : List V ↦ l[0]?) hd
              simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hj_lt,
                List.getElem?_cons_zero, Option.some.injEq] at hget
              exact hget.symm
            rw [List.head?_cons, hx, ← hij_eq]
            cases L with
            | nil => exact absurd rfl hne
            | cons y ys => simpa using hhd
        · have htake_ne : L.take i ≠ [] := by
            intro ht
            have := congrArg List.length ht
            simp only [List.length_take, List.length_nil] at this
            omega
          cases ht : L.take i with
          | nil => exact absurd ht htake_ne
          | cons x xs =>
            simp only [L', ht, List.cons_append, List.head?_cons]
            have hget := congrArg (fun l : List V ↦ l[0]?) ht
            simp only [List.getElem?_take_of_lt (Nat.pos_of_ne_zero hi0),
              List.getElem?_cons_zero] at hget
            cases L with
            | nil => exact absurd rfl hne
            | cons y ys =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
              simp only [List.head?_cons, Option.some.injEq] at hhd
              rw [← hget, hhd]
      have hlast' : L'.getLast? = some v := by
        simp only [L', List.getLast?_append_of_ne_nil _ hdrop_ne]
        have hdrop_last : (L.drop j).getLast? = L.getLast? := by
          rw [List.getLast?_eq_some_getLast hdrop_ne, List.getLast?_eq_some_getLast hne]
          congr 1
          rw [List.getLast_eq_getElem, List.getLast_eq_getElem, List.getElem_drop]
          congr 1; simp; omega
        rw [hdrop_last, hlast]
      have hst' : ∀ k : ℕ, (hk : k + 1 < L'.length) → E L'[k] L'[k + 1] := by
        intro k hk
        have hlt_take : (L.take i).length = i := List.length_take_of_le (by omega)
        simp only [L', List.length_append, hlt_take, List.length_drop] at hk
        by_cases hk1 : k + 1 < i
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
              List.getElem_take, List.getElem_take]
          exact hst k (by omega)
        · by_cases hk2 : k < i
          · -- `k + 1 = i`: step from `L[i - 1]` to `L[j] = L[i]`!
            have hki : k + 1 = i := by omega
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
                List.getElem_take, List.getElem_drop]
            have hzero : k + 1 - (L.take i).length = 0 := by omega
            simp only [hzero, Nat.add_zero]
            rw [← hij_eq]
            simpa [hki] using hst k (by omega)
          · -- `k ≥ i`: inside `L.drop j`
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
                List.getElem_drop, List.getElem_drop]
            have hidx : j + (k + 1 - (L.take i).length) = (j + (k - (L.take i).length)) + 1 := by
              omega
            simp only [hidx]
            exact hst (j + (k - (L.take i).length)) (by omega)
      exact Nat.find_min hex hlen' ⟨L', rfl, hne', hhd', hlast', hst'⟩
    have hreach := reachIn_of_list_walk L u v hne hhd hlast hst
    exact reachIn_mono (by omega) hreach
  · exact reflTransGen_of_reachIn

/-- Constructive decidability of reachability `Relation.ReflTransGen E` on any finite graph. -/
instance decidableReflTransGenFin (E : V → V → Prop) [DecidableRel E] :
    DecidableRel (Relation.ReflTransGen E) := fun u v ↦
  decidable_of_iff' _ (reflTransGen_iff_reachIn_card E u v)

/-- Constructive decidability of non-empty reachability `Relation.TransGen E` on finite graphs. -/
instance decidableTransGenFin (E : V → V → Prop) [DecidableRel E] :
    DecidableRel (Relation.TransGen E) := fun u v ↦
  decidable_of_iff (∃ w : V, E u w ∧ Relation.ReflTransGen E w v)
    ⟨fun ⟨_, he, hr⟩ ↦ Relation.TransGen.head' he hr,
     fun h ↦ by
       rcases Relation.TransGen.head'_iff.mp h with ⟨w, he, hr⟩
       exact ⟨w, he, hr⟩⟩

end FinGraphReach

/-! ### BSCC characterization and Theorem 2 Part 1 (`main.tex:583–585`) -/

namespace MemorySystem

variable {N Γ Q : Type*}
  [Fintype N] [DecidableEq N] [Fintype Γ] [DecidableEq Γ] [Fintype Q] [DecidableEq Q]
  (M : MemorySystem N Γ Q)

instance instDecidableReach : DecidableRel M.Reach :=
  decidableReflTransGenFin M.UnlabelledStep

/-- A configuration `χ` is monochromatic with signal `γ` if every agent in `N` signals `γ`. -/
@[expose] def IsMonochromatic (γ : Γ) (χ : Config N Q) : Prop :=
  ∀ j : N, M.signal (χ j) = γ

instance instDecidableIsMonochromatic (γ : Γ) (χ : Config N Q) :
    Decidable (M.IsMonochromatic γ χ) :=
  inferInstanceAs (Decidable (∀ j : N, M.signal (χ j) = γ))

/-- A configuration `χ` lies in a bottom strongly connected component (BSCC) of `G_M` if every
configuration reachable from `χ` can reach `χ` back. -/
@[expose] def IsBSCCRoot (χ : Config N Q) : Prop :=
  ∀ χ' : Config N Q, M.Reach χ χ' → M.Reach χ' χ

instance instDecidableIsBSCCRoot (χ : Config N Q) : Decidable (M.IsBSCCRoot χ) :=
  inferInstanceAs (Decidable (∀ χ' : Config N Q, M.Reach χ χ' → M.Reach χ' χ))

/-- Helper: extract a labelled walk from `M.Reach u v`. -/
private theorem exists_labelled_walk {u v : Config N Q} (h : M.Reach u v) :
    ∃ (len : ℕ) (cfg : Fin (len + 1) → Config N Q) (lbl : Fin len → Finset N),
      cfg 0 = u ∧ cfg ⟨len, Nat.lt_succ_self len⟩ = v ∧
      ∀ i : Fin len, M.Step (cfg i.castSucc) (lbl i) (cfg i.succ) := by
  induction h with
  | refl =>
    exact ⟨0, fun _ ↦ u, fun i ↦ Fin.elim0 i, rfl, rfl, fun i ↦ Fin.elim0 i⟩
  | @tail w z _ hstep ih =>
    rcases ih with ⟨len, cfg, lbl, h0, hlast, hok⟩
    rcases hstep with ⟨I, _, hst⟩
    refine ⟨len + 1,
      fun i ↦ if hi : i.val ≤ len then cfg ⟨i.val, Nat.lt_succ_of_le hi⟩ else z,
      fun i ↦ if hi : i.val < len then lbl ⟨i.val, hi⟩ else I,
      ?_, ?_, ?_⟩
    · simp [h0]
    · simp
    · intro i
      by_cases hi : i.val < len
      · have hle1 : i.val ≤ len := Nat.le_of_lt hi
        have hle2 : i.val + 1 ≤ len := hi
        simp only [Fin.val_castSucc, Fin.val_succ, hi, hle1, hle2, ↓reduceDIte]
        exact hok ⟨i.val, hi⟩
      · have hieq : i.val = len := by omega
        have hle1 : i.val ≤ len := by omega
        have hnot2 : ¬ i.val + 1 ≤ len := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, hi, hle1, hnot2, ↓reduceDIte]
        have hcfg : cfg ⟨i.val, Nat.lt_succ_of_le hle1⟩ = w := by
          convert hlast using 2
          ext; exact hieq
        rw [hcfg]
        exact hst

/-- Helper: concatenate two labelled walks, preserving a vertex invariant `Inv`. -/
private theorem concat_labelled_walk {u v w : Config N Q} {Inv : Config N Q → Prop}
    {len₁ len₂ : ℕ}
    {cfg₁ : Fin (len₁ + 1) → Config N Q} {lbl₁ : Fin len₁ → Finset N}
    {cfg₂ : Fin (len₂ + 1) → Config N Q} {lbl₂ : Fin len₂ → Finset N}
    (h0₁ : cfg₁ 0 = u) (hl₁ : cfg₁ ⟨len₁, Nat.lt_succ_self _⟩ = v)
    (hok₁ : ∀ i : Fin len₁, M.Step (cfg₁ i.castSucc) (lbl₁ i) (cfg₁ i.succ))
    (hinv₁ : ∀ i : Fin (len₁ + 1), Inv (cfg₁ i))
    (h0₂ : cfg₂ 0 = v) (hl₂ : cfg₂ ⟨len₂, Nat.lt_succ_self _⟩ = w)
    (hok₂ : ∀ i : Fin len₂, M.Step (cfg₂ i.castSucc) (lbl₂ i) (cfg₂ i.succ))
    (hinv₂ : ∀ i : Fin (len₂ + 1), Inv (cfg₂ i)) :
    ∃ (cfg : Fin (len₁ + len₂ + 1) → Config N Q) (lbl : Fin (len₁ + len₂) → Finset N),
      cfg 0 = u ∧ cfg ⟨len₁ + len₂, Nat.lt_succ_self _⟩ = w ∧
      (∀ i : Fin (len₁ + len₂ + 1), Inv (cfg i)) ∧
      (∀ i : Fin (len₁ + len₂), M.Step (cfg i.castSucc) (lbl i) (cfg i.succ)) ∧
      (∀ i : Fin len₁, ∃ j : Fin (len₁ + len₂),
        cfg j.castSucc = cfg₁ i.castSucc ∧ lbl j = lbl₁ i ∧ cfg j.succ = cfg₁ i.succ) ∧
      (∀ i : Fin len₂, ∃ j : Fin (len₁ + len₂),
        cfg j.castSucc = cfg₂ i.castSucc ∧ lbl j = lbl₂ i ∧ cfg j.succ = cfg₂ i.succ) := by
  let cfg : Fin (len₁ + len₂ + 1) → Config N Q := fun i ↦
    if hi : i.val ≤ len₁ then cfg₁ ⟨i.val, Nat.lt_succ_of_le hi⟩
    else cfg₂ ⟨i.val - len₁, by omega⟩
  let lbl : Fin (len₁ + len₂) → Finset N := fun i ↦
    if hi : i.val < len₁ then lbl₁ ⟨i.val, hi⟩
    else lbl₂ ⟨i.val - len₁, by omega⟩
  refine ⟨cfg, lbl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [cfg, h0₁]
  · by_cases h2 : len₂ = 0
    · subst h2
      have hv : v = w := h0₂.symm.trans (by simpa using hl₂)
      simp [cfg, hl₁, hv]
    · simp only [cfg, show ¬ (len₁ + len₂ ≤ len₁) by omega, ↓reduceDIte]
      convert hl₂ using 2
      ext; simp
  · intro i
    dsimp only [cfg]
    split_ifs with hi
    · exact hinv₁ _
    · exact hinv₂ _
  · intro i
    by_cases hi : i.val < len₁
    · simp only [cfg, lbl, Fin.val_castSucc, Fin.val_succ, hi,
        show i.val ≤ len₁ by omega, show i.val + 1 ≤ len₁ by omega, ↓reduceDIte]
      exact hok₁ ⟨i.val, hi⟩
    · by_cases hieq : i.val = len₁
      · simp only [cfg, lbl, Fin.val_castSucc, Fin.val_succ, hi,
          show i.val ≤ len₁ by omega, show ¬ i.val + 1 ≤ len₁ by omega, ↓reduceDIte]
        have h1 : cfg₁ ⟨i.val, Nat.lt_succ_of_le (by omega)⟩ = v := by
          convert hl₁ using 2; ext; exact hieq
        have h2 : cfg₂ ⟨0, Nat.zero_lt_succ _⟩ = v := h0₂
        have h3 : (⟨i.val - len₁, by omega⟩ : Fin len₂) = ⟨0, by omega⟩ := by ext; simp [hieq]
        have h4 : (⟨i.val + 1 - len₁, by omega⟩ : Fin (len₂ + 1)) =
            (⟨0, by omega⟩ : Fin len₂).succ := by ext; simp [hieq]
        rw [h1, ← h2, h3, h4]
        exact hok₂ ⟨0, by omega⟩
      · simp only [cfg, lbl, Fin.val_castSucc, Fin.val_succ, hi,
          show ¬ i.val ≤ len₁ by omega, show ¬ i.val + 1 ≤ len₁ by omega, ↓reduceDIte]
        have hidx : i.val + 1 - len₁ = (i.val - len₁) + 1 := by omega
        have hok := hok₂ ⟨i.val - len₁, by omega⟩
        have h1 : (⟨i.val - len₁, by omega⟩ : Fin (len₂ + 1)) =
            (⟨i.val - len₁, by omega⟩ : Fin len₂).castSucc := rfl
        have h2 : (⟨i.val + 1 - len₁, by omega⟩ : Fin (len₂ + 1)) =
            (⟨i.val - len₁, by omega⟩ : Fin len₂).succ := by ext; exact hidx
        rw [h1, h2]
        exact hok
  · intro i
    refine ⟨⟨i.val, by omega⟩, ?_, ?_, ?_⟩
    · simp only [cfg, Fin.val_castSucc, show i.val ≤ len₁ by omega, ↓reduceDIte]; rfl
    · simp only [lbl, i.isLt, ↓reduceDIte]
    · simp only [cfg, Fin.val_succ, show i.val + 1 ≤ len₁ by omega, ↓reduceDIte]; rfl
  · intro i
    refine ⟨⟨len₁ + i.val, by omega⟩, ?_, ?_, ?_⟩
    · by_cases hi0 : i.val = 0
      · simp only [cfg, Fin.val_castSucc, hi0, Nat.add_zero, le_rfl, ↓reduceDIte]
        rw [hl₁, ← h0₂]
        congr 1; ext; exact hi0.symm
      · simp only [cfg, Fin.val_castSucc, show ¬ (len₁ + i.val ≤ len₁) by omega, ↓reduceDIte]
        congr 1; ext; simp
    · simp only [lbl, show ¬ (len₁ + i.val < len₁) by omega, ↓reduceDIte]
      congr 1; ext; simp
    · simp only [cfg, Fin.val_succ, show ¬ (len₁ + i.val + 1 ≤ len₁) by omega, ↓reduceDIte]
      congr 1; ext; simp; omega

/-- Helper: build a closed labelled cycle from `χ` traversing a finite list of BSCC edges. -/
private theorem build_bscc_edge_cycle {χ : Config N Q} (hbscc : M.IsBSCCRoot χ) :
    ∀ (es : List (Config N Q × Finset N × Config N Q)),
      (∀ e ∈ es, M.Reach χ e.1 ∧ M.Step e.1 e.2.1 e.2.2) →
      ∃ (len : ℕ) (cfg : Fin (len + 1) → Config N Q) (lbl : Fin len → Finset N),
        cfg 0 = χ ∧ cfg ⟨len, Nat.lt_succ_self _⟩ = χ ∧
        (∀ i : Fin len, M.Step (cfg i.castSucc) (lbl i) (cfg i.succ)) ∧
        (∀ e ∈ es, ∃ i : Fin len, cfg i.castSucc = e.1 ∧ lbl i = e.2.1 ∧ cfg i.succ = e.2.2) := by
  intro es
  induction es with
  | nil =>
    intro _
    exact ⟨0, fun _ ↦ χ, fun i ↦ Fin.elim0 i, rfl, rfl, fun i ↦ Fin.elim0 i, by simp⟩
  | cons e rest ih =>
    intro hmem
    obtain ⟨lenR, cfgR, lblR, h0R, hlR, hokR, hcovR⟩ :=
      ih (fun x hx ↦ hmem x (List.mem_cons_of_mem e hx))
    obtain ⟨hχe1, hstep_e⟩ := hmem e (List.mem_cons_self ..)
    have he2χ : M.Reach e.2.2 χ :=
      hbscc e.2.2 (M.reach_trans hχe1 (M.reach_of_step hstep_e))
    obtain ⟨len1, cfg1, lbl1, h01, hl1, hok1⟩ := M.exists_labelled_walk hχe1
    obtain ⟨len2, cfg2, lbl2, h02, hl2, hok2⟩ := M.exists_labelled_walk he2χ
    -- Single-step walk for `e`
    let cfgE : Fin 2 → Config N Q := fun i ↦ if i.val = 0 then e.1 else e.2.2
    let lblE : Fin 1 → Finset N := fun _ ↦ e.2.1
    have hokE : ∀ i : Fin 1, M.Step (cfgE i.castSucc) (lblE i) (cfgE i.succ) := fun i ↦ by
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      simpa [cfgE, lblE] using hstep_e
    obtain ⟨cfgA, lblA, h0A, hlA, _, hokA, _, hcovAE⟩ :=
      M.concat_labelled_walk (Inv := fun _ ↦ True) h01 hl1 hok1 (fun _ ↦ trivial)
        (show cfgE 0 = e.1 by rfl) (show cfgE ⟨1, by decide⟩ = e.2.2 by rfl) hokE (fun _ ↦ trivial)
    obtain ⟨cfgB, lblB, h0B, hlB, _, hokB, hcovBA, _⟩ :=
      M.concat_labelled_walk (Inv := fun _ ↦ True) h0A hlA hokA (fun _ ↦ trivial)
        h02 hl2 hok2 (fun _ ↦ trivial)
    obtain ⟨cfgC, lblC, h0C, hlC, _, hokC, hcovCR, hcovCB⟩ :=
      M.concat_labelled_walk (Inv := fun _ ↦ True) h0R hlR hokR (fun _ ↦ trivial)
        h0B hlB hokB (fun _ ↦ trivial)
    refine ⟨_, cfgC, lblC, h0C, hlC, hokC, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · obtain ⟨j1, hj1⟩ := hcovAE ⟨0, Nat.zero_lt_one⟩
      obtain ⟨j2, hj2⟩ := hcovBA j1
      obtain ⟨j3, hj3⟩ := hcovCB j2
      refine ⟨j3, ?_, ?_, ?_⟩
      · rw [hj3.1, hj2.1, hj1.1]; simp [cfgE]
      · rw [hj3.2.1, hj2.2.1, hj1.2.1]
      · rw [hj3.2.2, hj2.2.2, hj1.2.2]; simp [cfgE]
    · obtain ⟨j1, hj1⟩ := hcovR x hx'
      obtain ⟨j2, hj2⟩ := hcovCR j1
      exact ⟨j2, hj2.1.trans hj1.1, hj2.2.1.trans hj1.2.1, hj2.2.2.trans hj1.2.2⟩

/-- **BSCC Characterization of Emergence of Collective Memory**:
`M` supports emergence of collective memory iff every reachable bottom strongly connected
component (BSCC) of the configuration graph `G_M` is monochromatic. -/
theorem supportsCollectiveMemory_iff_bscc :
    M.SupportsCollectiveMemory ↔
      ∀ χ : Config N Q, M.Reach M.init χ → M.IsBSCCRoot χ →
        ∃ γ : Γ, ∀ χ' : Config N Q, M.Reach χ χ' → M.IsMonochromatic γ χ' := by
  constructor
  · intro hsup χ hreach hbscc
    by_cases hterm : M.configLTS.IsTerminal χ
    · -- Finite maximal history ending at deadlock `χ`.
      obtain ⟨len, cfg, lbl, h0, hlast, hok⟩ := M.exists_labelled_walk hreach
      let ρ : M.MaximalHistory := .finite len cfg lbl h0 hok (hlast.symm ▸ hterm)
      obtain ⟨γ, k, hvk, hstab⟩ := hsup ρ trivial
      refine ⟨γ, fun χ' hχ' ↦ ?_⟩
      have heq : χ' = χ := by
        cases hχ' using Relation.ReflTransGen.head_induction_on with
        | refl => rfl
        | head hst _ =>
          rcases hst with ⟨I, _, hstep⟩
          exact absurd hstep (hterm I _)
      subst heq
      have hkle : k ≤ len := by
        simpa only [ρ, MaximalHistory.validIdx_finite_iff] using hvk
      have hlast_st : ρ.stateAt len = some χ' := by
        simp only [ρ]
        rw [MaximalHistory.stateAt_finite_of_le _ _ _ _ _ _ le_rfl, hlast]
      intro j
      exact hstab len hkle χ' hlast_st j (Finset.mem_univ j)
    · -- Non-terminal BSCC: collect all edges in the BSCC and build a spanning infinite history.
      have hex_edge : ∃ I χ₁, M.Step χ I χ₁ := by
        by_contra hnone
        push Not at hnone
        exact hterm (fun I χ₁ ↦ hnone I χ₁)
      let allEdges : Finset (Config N Q × Finset N × Config N Q) :=
        Finset.univ.filter fun e ↦ M.Reach χ e.1 ∧ M.Step e.1 e.2.1 e.2.2
      obtain ⟨lenC, cfgC, lblC, h0C, hlC, hokC, hcovC⟩ :=
        M.build_bscc_edge_cycle hbscc allEdges.toList (fun e he ↦ by
          have := Finset.mem_toList.mp he
          exact (Finset.mem_filter.mp this).2)
      have hlenC_pos : 0 < lenC := by
        rcases hex_edge with ⟨I, χ₁, hst⟩
        have hmem : (χ, I, χ₁) ∈ allEdges.toList := by
          rw [Finset.mem_toList]
          simp [allEdges, M.reach_refl, hst]
        obtain ⟨i, _⟩ := hcovC (χ, I, χ₁) hmem
        exact Nat.pos_of_ne_zero (fun h0 ↦ Fin.elim0 (h0 ▸ i))
      obtain ⟨len0, cfg0, lbl0, h00, hl0, hok0⟩ := M.exists_labelled_walk hreach
      let cfg : ℕ → Config N Q := fun t ↦
        if ht : t < len0 then cfg0 ⟨t, by omega⟩
        else cfgC ⟨(t - len0) % lenC, by have := Nat.mod_lt (t - len0) hlenC_pos; omega⟩
      let lbl : ℕ → Finset N := fun t ↦
        if ht : t < len0 then lbl0 ⟨t, ht⟩
        else lblC ⟨(t - len0) % lenC, Nat.mod_lt (t - len0) hlenC_pos⟩
      have hcfg_init : cfg 0 = M.init := by
        by_cases h0 : 0 < len0
        · simp [cfg, h0, h00]
        · have hl0z : len0 = 0 := by omega
          have hinit_eq : χ = M.init := hl0.symm.trans (by convert h00 using 2; ext; exact hl0z)
          simp [cfg, h0, h0C, hinit_eq]
      have hcfg_step : ∀ t : ℕ, M.Step (cfg t) (lbl t) (cfg (t + 1)) := by
        intro t
        by_cases ht1 : t + 1 < len0
        · have ht0 : t < len0 := by omega
          simp only [cfg, lbl, ht0, ht1, ↓reduceDIte]
          exact hok0 ⟨t, ht0⟩
        · by_cases ht0 : t < len0
          · have hteq : t + 1 = len0 := by omega
            simp only [cfg, lbl, ht0, ht1, ↓reduceDIte]
            have h0mod : (t + 1 - len0) % lenC = 0 := by simp [hteq]
            have hlast_eq : cfg0 ⟨t + 1, by omega⟩ = cfgC ⟨(t + 1 - len0) % lenC, by omega⟩ := by
              simp only [h0mod]
              have : (⟨t + 1, by omega⟩ : Fin (len0 + 1)) = ⟨len0, Nat.lt_succ_self _⟩ := by
                ext; exact hteq
              rw [this, hl0, ← h0C]
              rfl
            rw [← hlast_eq]
            exact hok0 ⟨t, ht0⟩
          · simp only [cfg, lbl, ht0, ht1, ↓reduceDIte]
            let r := (t - len0) % lenC
            have hr_lt : r < lenC := Nat.mod_lt _ hlenC_pos
            have hnext_mod : (t + 1 - len0) % lenC = (r + 1) % lenC := by
              have hsub : t + 1 - len0 = (t - len0) + 1 := by omega
              rw [hsub, Nat.add_mod, Nat.add_mod r 1 lenC]; simp [r]
            by_cases hr1 : r + 1 < lenC
            · have hmod : (t + 1 - len0) % lenC = r + 1 := by
                rw [hnext_mod, Nat.mod_eq_of_lt hr1]
              have hst := hokC ⟨r, hr_lt⟩
              have h1 : (⟨(t - len0) % lenC, by omega⟩ : Fin (lenC + 1)) =
                  (⟨r, hr_lt⟩ : Fin lenC).castSucc := rfl
              have h2 : (⟨(t + 1 - len0) % lenC, by omega⟩ : Fin (lenC + 1)) =
                  (⟨r, hr_lt⟩ : Fin lenC).succ := by ext; exact hmod
              rw [h1, h2]
              exact hst
            · have hreq : r + 1 = lenC := by omega
              have hmod : (t + 1 - len0) % lenC = 0 := by rw [hnext_mod, hreq, Nat.mod_self]
              have hst := hokC ⟨r, hr_lt⟩
              have hclose : cfgC ⟨(t + 1 - len0) % lenC, by omega⟩ =
                  cfgC (⟨r, hr_lt⟩ : Fin lenC).succ := by
                simp only [hmod]
                have hzero : (⟨0, by omega⟩ : Fin (lenC + 1)) = 0 := rfl
                have hsucc : (⟨r, hr_lt⟩ : Fin lenC).succ = ⟨lenC, Nat.lt_succ_self _⟩ := by
                  ext; exact hreq
                rw [hzero, h0C, hsucc, hlC]
              rw [hclose]
              exact hst
      let ρ : M.MaximalHistory := .infinite cfg lbl hcfg_init hcfg_step
      have hC_reach : ∀ i : Fin (lenC + 1), M.Reach χ (cfgC i) := by
        intro i
        obtain ⟨k, hk⟩ := i
        induction k with
        | zero =>
          have : (⟨0, hk⟩ : Fin (lenC + 1)) = 0 := rfl
          rw [this, h0C]
          exact M.reach_refl _
        | succ k ih =>
          have hst := hokC ⟨k, by omega⟩
          exact M.reach_trans (ih (by omega)) (M.reach_of_step hst)
      have hsp : M.IsSpanning ρ := by
        intro u v I hst hu_inf t₀
        obtain ⟨t₁, ht₁, hu_eq⟩ := hu_inf len0
        have hu_reach : M.Reach χ u := by
          have hnot : ¬ t₁ < len0 := by omega
          simp only [cfg, hnot, ↓reduceDIte] at hu_eq
          rw [← hu_eq]
          exact hC_reach _
        have hmem : (u, I, v) ∈ allEdges.toList := by
          rw [Finset.mem_toList]
          simp [allEdges, hu_reach, hst]
        obtain ⟨i, hi1, hi2, hi3⟩ := hcovC (u, I, v) hmem
        let t := len0 + (t₀ + 1) * lenC + i.val
        have hmul_ge : t₀ + 1 ≤ (t₀ + 1) * lenC := Nat.le_mul_of_pos_right _ hlenC_pos
        have ht_ge : t ≥ t₀ := by dsimp only [t]; omega
        have ht_not : ¬ t < len0 := by omega
        have ht1_not : ¬ t + 1 < len0 := by omega
        have hmod : (t - len0) % lenC = i.val := by
          have hsub : t - len0 = i.val + (t₀ + 1) * lenC := by omega
          rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
        refine ⟨t, ht_ge, ?_, ?_, ?_⟩
        · simp only [cfg, ht_not, ↓reduceDIte]
          have : (⟨(t - len0) % lenC, by omega⟩ : Fin (lenC + 1)) = i.castSucc := by
            ext; exact hmod
          rw [this, hi1]
        · simp only [lbl, ht_not, ↓reduceDIte]
          have : (⟨(t - len0) % lenC, Nat.mod_lt _ hlenC_pos⟩ : Fin lenC) = i := by
            ext; exact hmod
          rw [this, hi2]
        · simp only [cfg, ht1_not, ↓reduceDIte]
          have hnext : (t + 1 - len0) % lenC = (i.val + 1) % lenC := by
            have hsub : t + 1 - len0 = (i.val + 1) + (t₀ + 1) * lenC := by omega
            rw [hsub, Nat.add_mul_mod_self_right]
          by_cases hi1_lt : i.val + 1 < lenC
          · have hmod' : (t + 1 - len0) % lenC = i.val + 1 := by
              rw [hnext, Nat.mod_eq_of_lt hi1_lt]
            have : (⟨(t + 1 - len0) % lenC, by omega⟩ : Fin (lenC + 1)) = i.succ := by
              ext; exact hmod'
            rw [this, hi3]
          · have hieq : i.val + 1 = lenC := by omega
            have hmod' : (t + 1 - len0) % lenC = 0 := by rw [hnext, hieq, Nat.mod_self]
            have h0' : (⟨(t + 1 - len0) % lenC, by omega⟩ : Fin (lenC + 1)) = 0 := by
              ext; exact hmod'
            have hs' : i.succ = ⟨lenC, Nat.lt_succ_self _⟩ := by ext; exact hieq
            rw [h0', h0C, ← hlC, ← hs', hi3]
      obtain ⟨γ, k, _, hstab⟩ := hsup ρ hsp
      refine ⟨γ, fun χ' hχ' j ↦ ?_⟩
      -- Every `χ'` reachable from `χ` has an outgoing edge in `allEdges`, hence occurs in `cfgC`.
      have hχ'_in : ∃ i : Fin lenC, cfgC i.castSucc = χ' := by
        obtain ⟨I, χ₁, hst⟩ := hex_edge
        -- Since `χ'` reaches `χ` and `χ` steps to `χ₁`, `χ'` has an outgoing step!
        have hback : M.Reach χ' χ := hbscc χ' hχ'
        cases hback using Relation.ReflTransGen.head_induction_on with
        | refl =>
          have hmem : (χ, I, χ₁) ∈ allEdges.toList := by
            rw [Finset.mem_toList]; simp [allEdges, M.reach_refl, hst]
          obtain ⟨i, hi1, _, _⟩ := hcovC (χ, I, χ₁) hmem
          exact ⟨i, hi1⟩
        | @head _ b hstep_ab _ =>
          rcases hstep_ab with ⟨Ia, _, hsta⟩
          have hmem : (χ', Ia, b) ∈ allEdges.toList := by
            rw [Finset.mem_toList]; simp [allEdges, hχ', hsta]
          obtain ⟨i, hi1, _, _⟩ := hcovC (χ', Ia, b) hmem
          exact ⟨i, hi1⟩
      obtain ⟨i, hi⟩ := hχ'_in
      let l := len0 + (k + 1) * lenC + i.val
      have hmul_ge : k + 1 ≤ (k + 1) * lenC := Nat.le_mul_of_pos_right _ hlenC_pos
      have hlk : k ≤ l := by dsimp only [l]; omega
      have hl_not : ¬ l < len0 := by omega
      have hmod : (l - len0) % lenC = i.val := by
        have hsub : l - len0 = i.val + (k + 1) * lenC := by omega
        rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
      have hst_l : ρ.stateAt l = some χ' := by
        simp only [ρ, MaximalHistory.stateAt_infinite, cfg, hl_not, ↓reduceDIte, Option.some.injEq]
        have : (⟨(l - len0) % lenC, by omega⟩ : Fin (lenC + 1)) = i.castSucc := by
          ext; exact hmod
        rw [this, hi]
      exact hstab l hlk χ' hst_l j (Finset.mem_univ j)
  · intro hbscc_mono ρ hsp
    cases ρ with
    | finite len cfg lbl hinit hstep hdead =>
      let χ := cfg ⟨len, Nat.lt_succ_self len⟩
      have hst_end :
          (MaximalHistory.finite len cfg lbl hinit hstep hdead).stateAt len = some χ :=
        MaximalHistory.stateAt_finite_of_le len cfg lbl hinit hstep hdead le_rfl
      have hreach : M.Reach M.init χ := MaximalHistory.reach_of_stateAt hst_end
      have hbscc : M.IsBSCCRoot χ := by
        intro χ' hχ'
        cases hχ' using Relation.ReflTransGen.head_induction_on with
        | refl => exact M.reach_refl _
        | head hst _ =>
          rcases hst with ⟨I, _, hst'⟩
          exact absurd hst' (hdead I _)
      obtain ⟨γ, hmono⟩ := hbscc_mono χ hreach hbscc
      refine ⟨γ, len, by simp only [MaximalHistory.validIdx_finite_iff, le_rfl],
        fun l hl χ' hχ' j _ ↦ ?_⟩
      have hle : l ≤ len := by
        by_contra hgt
        rw [MaximalHistory.stateAt_finite_of_gt _ _ _ _ _ _ (Nat.lt_of_not_ge hgt)] at hχ'
        cases hχ'
      have hleq : l = len := le_antisymm hle hl
      subst hleq
      rw [MaximalHistory.stateAt_finite_of_le _ _ _ _ _ _ le_rfl, Option.some.injEq] at hχ'
      subst hχ'
      exact hmono χ (M.reach_refl χ) j
    | infinite cfg lbl hinit hstep =>
      -- Pick a configuration `χ₀` occurring infinitely often in `cfg`.
      have hinf_exists : ∃ χ₀ : Config N Q, ∀ t₀ : ℕ, ∃ t ≥ t₀, cfg t = χ₀ := by
        by_contra hnone
        push Not at hnone
        choose f hf using hnone
        let N0 := Finset.univ.sup f
        exact hf (cfg N0) N0 (Finset.le_sup (f := f) (Finset.mem_univ (cfg N0))) rfl
      obtain ⟨χ₀, hχ₀_inf⟩ := hinf_exists
      obtain ⟨t₀, _, ht₀⟩ := hχ₀_inf 0
      have hreach_run : ∀ a b : ℕ, a ≤ b → M.Reach (cfg a) (cfg b) := by
        intro a b hab
        induction hab with
        | refl => exact M.reach_refl _
        | step _ ih => exact M.reach_trans ih (M.reach_of_step (hstep _))
      have hreach0 : M.Reach M.init χ₀ := by
        rw [← hinit, ← ht₀]
        exact hreach_run 0 t₀ (Nat.zero_le t₀)
      -- By spanning fairness, every configuration reachable from `χ₀` occurs infinitely often.
      have hall_inf : ∀ χ' : Config N Q, M.Reach χ₀ χ' → ∀ n : ℕ, ∃ t ≥ n, cfg t = χ' := by
        intro χ' hr
        induction hr with
        | refl => exact hχ₀_inf
        | tail _ hst ih =>
          rcases hst with ⟨I, _, hstep'⟩
          intro n
          obtain ⟨t, ht, _, _, hnext⟩ := hsp _ _ I hstep' ih n
          exact ⟨t + 1, by omega, hnext⟩
      have hbscc : M.IsBSCCRoot χ₀ := by
        intro χ' hχ'
        obtain ⟨t₁, _, ht₁⟩ := hall_inf χ' hχ' 0
        obtain ⟨t₂, ht₂, ht₂_eq⟩ := hχ₀_inf t₁
        rw [← ht₁, ← ht₂_eq]
        exact hreach_run t₁ t₂ ht₂
      obtain ⟨γ, hmono⟩ := hbscc_mono χ₀ hreach0 hbscc
      refine ⟨γ, t₀, MaximalHistory.validIdx_infinite cfg lbl hinit hstep t₀,
        fun l hl χ' hχ' j _ ↦ ?_⟩
      rw [MaximalHistory.stateAt_infinite, Option.some.injEq] at hχ'
      subst hχ'
      exact hmono (cfg l) (ht₀ ▸ hreach_run t₀ l hl) j

/-- **Theorem 2, Part 1 (`main.tex:583–585`)**: Given a memory system `M`, checking whether `M`
supports emergence of collective memory is constructively decidable. -/
instance decidableSupportsCollectiveMemory : Decidable M.SupportsCollectiveMemory :=
  decidable_of_iff' _ M.supportsCollectiveMemory_iff_bscc

/-! ### Neighbourhood-fairness decidability variant -/

/-- A subset `S ⊆ Config N Q` is a reachable neighbourhood-fair SCC if it is nonempty, reachable
from `M.init`, strongly connected via edges inside `S`, and every neighbourhood `I ∈ C` enabled
at some `χ ∈ S` has an `I`-transition inside `S`. -/
@[expose] def IsReachableNbdFairSCC (S : Finset (Config N Q)) : Prop :=
  S.Nonempty ∧
    (∀ χ ∈ S, M.Reach M.init χ) ∧
    (∀ u ∈ S, ∀ v ∈ S,
      Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ M.UnlabelledStep a b) u v) ∧
    (∀ u ∈ S, ∃ v ∈ S, M.UnlabelledStep u v) ∧
    (∀ I ∈ M.neighbourhoods, (∃ χ ∈ S, M.EnabledAt I χ) →
      ∃ u ∈ S, ∃ v ∈ S, M.Step u I v)

instance instDecidableIsReachableNbdFairSCC (S : Finset (Config N Q)) :
    Decidable (M.IsReachableNbdFairSCC S) := by
  let _ : Decidable S.Nonempty := decidable_of_iff' (S ≠ ∅) Finset.nonempty_iff_ne_empty
  let _ : DecidableRel (fun a b : Config N Q ↦ a ∈ S ∧ b ∈ S ∧ M.UnlabelledStep a b) :=
    fun a b ↦ inferInstanceAs (Decidable (a ∈ S ∧ b ∈ S ∧ M.UnlabelledStep a b))
  let _ : DecidableRel (Relation.ReflTransGen
      (fun a b : Config N Q ↦ a ∈ S ∧ b ∈ S ∧ M.UnlabelledStep a b)) :=
    decidableReflTransGenFin _
  let _ : Decidable (∀ χ ∈ S, M.Reach M.init χ) := inferInstance
  let _ : Decidable (∀ u ∈ S, ∀ v ∈ S,
      Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ M.UnlabelledStep a b) u v) :=
    inferInstance
  let _ : Decidable (∀ u ∈ S, ∃ v ∈ S, M.UnlabelledStep u v) := inferInstance
  let _ : Decidable (∀ I ∈ M.neighbourhoods, (∃ χ ∈ S, M.EnabledAt I χ) →
      ∃ u ∈ S, ∃ v ∈ S, M.Step u I v) := inferInstance
  exact inferInstanceAs (Decidable
    (S.Nonempty ∧
      (∀ χ ∈ S, M.Reach M.init χ) ∧
      (∀ u ∈ S, ∀ v ∈ S,
        Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ M.UnlabelledStep a b) u v) ∧
      (∀ u ∈ S, ∃ v ∈ S, M.UnlabelledStep u v) ∧
      (∀ I ∈ M.neighbourhoods, (∃ χ ∈ S, M.EnabledAt I χ) →
        ∃ u ∈ S, ∃ v ∈ S, M.Step u I v)))

/-- Helper: extract a walk inside `S` from `ReflTransGen` restricted to `S`. -/
private theorem exists_walk_in_set {S : Finset (Config N Q)} {u v : Config N Q}
    (h : Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ M.UnlabelledStep a b) u v) :
    ∃ (len : ℕ) (cfg : Fin (len + 1) → Config N Q) (lbl : Fin len → Finset N),
      cfg 0 = u ∧ cfg ⟨len, Nat.lt_succ_self _⟩ = v ∧
      (∀ i : Fin len, M.Step (cfg i.castSucc) (lbl i) (cfg i.succ)) ∧
      (∀ i : Fin (len + 1), i.val > 0 → cfg i ∈ S) := by
  induction h with
  | refl =>
    exact ⟨0, fun _ ↦ u, fun i ↦ Fin.elim0 i, rfl, rfl, fun i ↦ Fin.elim0 i,
      fun i hi ↦ by omega⟩
  | @tail w z _ hstep ih =>
    rcases ih with ⟨len, cfg, lbl, h0, hlast, hok, hin⟩
    rcases hstep with ⟨_, hzS, I, _, hst⟩
    refine ⟨len + 1,
      fun i ↦ if hi : i.val ≤ len then cfg ⟨i.val, Nat.lt_succ_of_le hi⟩ else z,
      fun i ↦ if hi : i.val < len then lbl ⟨i.val, hi⟩ else I,
      by simp [h0], by simp, ?_, ?_⟩
    · intro i
      by_cases hi : i.val < len
      · simp only [Fin.val_castSucc, Fin.val_succ, hi,
          show i.val ≤ len by omega, show i.val + 1 ≤ len by omega, ↓reduceDIte]
        exact hok ⟨i.val, hi⟩
      · have hieq : i.val = len := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, hi,
          show i.val ≤ len by omega, show ¬ i.val + 1 ≤ len by omega, ↓reduceDIte]
        have hcfg : cfg ⟨i.val, Nat.lt_succ_of_le (by omega)⟩ = w := by
          convert hlast using 2; ext; exact hieq
        rw [hcfg]; exact hst
    · intro i hi
      by_cases hle : i.val ≤ len
      · simp only [hle, ↓reduceDIte]
        exact hin ⟨i.val, Nat.lt_succ_of_le hle⟩ hi
      · simp only [hle, ↓reduceDIte]
        exact hzS

/-- Characterization of `SupportsCollectiveMemoryNbdFair` via deadlocks and reachable
neighbourhood-fair SCCs. -/
theorem supportsCollectiveMemoryNbdFair_iff_fairSCC :
    M.SupportsCollectiveMemoryNbdFair ↔
      (∀ χ : Config N Q, M.Reach M.init χ → M.configLTS.IsTerminal χ →
        ∃ γ : Γ, M.IsMonochromatic γ χ) ∧
      (∀ S : Finset (Config N Q), M.IsReachableNbdFairSCC S →
        ∃ γ : Γ, ∀ χ ∈ S, M.IsMonochromatic γ χ) := by
  constructor
  · intro hsup
    refine ⟨?_, ?_⟩
    · intro χ hreach hterm
      obtain ⟨len, cfg, lbl, h0, hlast, hok⟩ := M.exists_labelled_walk hreach
      let ρ : M.MaximalHistory := .finite len cfg lbl h0 hok (hlast.symm ▸ hterm)
      obtain ⟨γ, k, hvk, hstab⟩ := hsup ρ trivial
      have hkle : k ≤ len := by
        simpa only [ρ, MaximalHistory.validIdx_finite_iff] using hvk
      have hst_end : ρ.stateAt len = some χ := by
        simp only [ρ]
        rw [MaximalHistory.stateAt_finite_of_le _ _ _ _ _ _ le_rfl, hlast]
      exact ⟨γ, fun j ↦ hstab len hkle χ hst_end j (Finset.mem_univ j)⟩
    · intro S ⟨⟨χ₀, hχ₀S⟩, hreachS, hsccS, htotalS, hfairS⟩
      -- Build a closed cycle inside `S` starting at `χ₀` traversing every edge inside `S`.
      let edgesS : Finset (Config N Q × Finset N × Config N Q) :=
        Finset.univ.filter fun e ↦ e.1 ∈ S ∧ e.2.2 ∈ S ∧ M.Step e.1 e.2.1 e.2.2
      have hbuild : ∀ (es : List (Config N Q × Finset N × Config N Q)),
          (∀ e ∈ es, e.1 ∈ S ∧ e.2.2 ∈ S ∧ M.Step e.1 e.2.1 e.2.2) →
          ∃ (len : ℕ) (cfg : Fin (len + 1) → Config N Q) (lbl : Fin len → Finset N),
            cfg 0 = χ₀ ∧ cfg ⟨len, Nat.lt_succ_self _⟩ = χ₀ ∧
            (∀ i : Fin (len + 1), cfg i ∈ S) ∧
            (∀ i : Fin len, M.Step (cfg i.castSucc) (lbl i) (cfg i.succ)) ∧
            (∀ e ∈ es, ∃ i : Fin len,
              cfg i.castSucc = e.1 ∧ lbl i = e.2.1 ∧ cfg i.succ = e.2.2) := by
        intro es
        induction es with
        | nil =>
          intro _
          exact ⟨0, fun _ ↦ χ₀, fun i ↦ Fin.elim0 i, rfl, rfl, fun _ ↦ hχ₀S,
            fun i ↦ Fin.elim0 i, by simp⟩
        | cons e rest ih =>
          intro hmem
          obtain ⟨lenR, cfgR, lblR, h0R, hlR, hinR, hokR, hcovR⟩ :=
            ih (fun x hx ↦ hmem x (List.mem_cons_of_mem e hx))
          obtain ⟨he1S, he2S, hste⟩ := hmem e (List.mem_cons_self ..)
          obtain ⟨len1, cfg1, lbl1, h01, hl1, hok1, hin1⟩ :=
            M.exists_walk_in_set (hsccS χ₀ hχ₀S e.1 he1S)
          obtain ⟨len2, cfg2, lbl2, h02, hl2, hok2, hin2⟩ :=
            M.exists_walk_in_set (hsccS e.2.2 he2S χ₀ hχ₀S)
          have hin1_all : ∀ i : Fin (len1 + 1), cfg1 i ∈ S := fun i ↦ by
            by_cases hi : i.val = 0
            · have : i = 0 := Fin.ext hi; rw [this, h01]; exact hχ₀S
            · exact hin1 i (Nat.pos_of_ne_zero hi)
          have hin2_all : ∀ i : Fin (len2 + 1), cfg2 i ∈ S := fun i ↦ by
            by_cases hi : i.val = 0
            · have : i = 0 := Fin.ext hi; rw [this, h02]; exact he2S
            · exact hin2 i (Nat.pos_of_ne_zero hi)
          let cfgE : Fin 2 → Config N Q := fun i ↦ if i.val = 0 then e.1 else e.2.2
          let lblE : Fin 1 → Finset N := fun _ ↦ e.2.1
          have hokE : ∀ i : Fin 1, M.Step (cfgE i.castSucc) (lblE i) (cfgE i.succ) := fun i ↦ by
            have hi : i = 0 := Fin.eq_zero i
            subst hi
            simpa [cfgE, lblE] using hste
          have hinvE : ∀ i : Fin 2, cfgE i ∈ S := fun i ↦ by
            dsimp only [cfgE]
            split_ifs
            · exact he1S
            · exact he2S
          obtain ⟨cfgA, lblA, h0A, hlA, hinvA, hokA, _, hcovAE⟩ :=
            M.concat_labelled_walk (Inv := fun x ↦ x ∈ S) h01 hl1 hok1 hin1_all
              (show cfgE 0 = e.1 by rfl) (show cfgE ⟨1, by decide⟩ = e.2.2 by rfl) hokE hinvE
          obtain ⟨cfgB, lblB, h0B, hlB, hinvB, hokB, hcovBA, _⟩ :=
            M.concat_labelled_walk (Inv := fun x ↦ x ∈ S) h0A hlA hokA hinvA
              h02 hl2 hok2 hin2_all
          obtain ⟨cfgC, lblC, h0C, hlC, hinvC, hokC, hcovCR, hcovCB⟩ :=
            M.concat_labelled_walk (Inv := fun x ↦ x ∈ S) h0R hlR hokR hinR
              h0B hlB hokB hinvB
          refine ⟨_, cfgC, lblC, h0C, hlC, hinvC, hokC, fun x hx ↦ ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · obtain ⟨j1, hj1⟩ := hcovAE ⟨0, Nat.zero_lt_one⟩
            obtain ⟨j2, hj2⟩ := hcovBA j1
            obtain ⟨j3, hj3⟩ := hcovCB j2
            refine ⟨j3, ?_, ?_, ?_⟩
            · rw [hj3.1, hj2.1, hj1.1]; simp [cfgE]
            · rw [hj3.2.1, hj2.2.1, hj1.2.1]
            · rw [hj3.2.2, hj2.2.2, hj1.2.2]; simp [cfgE]
          · obtain ⟨j1, hj1⟩ := hcovR x hx'
            obtain ⟨j2, hj2⟩ := hcovCR j1
            exact ⟨j2, hj2.1.trans hj1.1, hj2.2.1.trans hj1.2.1, hj2.2.2.trans hj1.2.2⟩
      obtain ⟨lenC, cfgC, lblC, h0C, hlC, hinvC, hokC, hcovC⟩ :=
        hbuild edgesS.toList (fun e he ↦ (Finset.mem_filter.mp (Finset.mem_toList.mp he)).2)
      have hlenC_pos : 0 < lenC := by
        obtain ⟨v0, hv0S, I0, _, hst0⟩ := htotalS χ₀ hχ₀S
        have hmem : (χ₀, I0, v0) ∈ edgesS.toList := by
          rw [Finset.mem_toList]; simp [edgesS, hχ₀S, hv0S, hst0]
        obtain ⟨i, _⟩ := hcovC (χ₀, I0, v0) hmem
        exact Nat.pos_of_ne_zero (fun h0 ↦ Fin.elim0 (h0 ▸ i))
      obtain ⟨len0, cfg0, lbl0, h00, hl0, hok0⟩ := M.exists_labelled_walk (hreachS χ₀ hχ₀S)
      let cfg : ℕ → Config N Q := fun t ↦
        if ht : t < len0 then cfg0 ⟨t, by omega⟩
        else cfgC ⟨(t - len0) % lenC, by have := Nat.mod_lt (t - len0) hlenC_pos; omega⟩
      let lbl : ℕ → Finset N := fun t ↦
        if ht : t < len0 then lbl0 ⟨t, ht⟩
        else lblC ⟨(t - len0) % lenC, Nat.mod_lt (t - len0) hlenC_pos⟩
      have hcfg_init : cfg 0 = M.init := by
        by_cases h0 : 0 < len0
        · simp [cfg, h0, h00]
        · have hl0z : len0 = 0 := by omega
          have hinit_eq : χ₀ = M.init := hl0.symm.trans (by convert h00 using 2; ext; exact hl0z)
          simp [cfg, h0, h0C, hinit_eq]
      have hcfg_step : ∀ t : ℕ, M.Step (cfg t) (lbl t) (cfg (t + 1)) := by
        intro t
        by_cases ht1 : t + 1 < len0
        · have ht0 : t < len0 := by omega
          simp only [cfg, lbl, ht0, ht1, ↓reduceDIte]
          exact hok0 ⟨t, ht0⟩
        · by_cases ht0 : t < len0
          · have hteq : t + 1 = len0 := by omega
            simp only [cfg, lbl, ht0, ht1, ↓reduceDIte]
            have h0mod : (t + 1 - len0) % lenC = 0 := by simp [hteq]
            have hlast_eq : cfg0 ⟨t + 1, by omega⟩ = cfgC ⟨(t + 1 - len0) % lenC, by omega⟩ := by
              simp only [h0mod]
              have : (⟨t + 1, by omega⟩ : Fin (len0 + 1)) = ⟨len0, Nat.lt_succ_self _⟩ := by
                ext; exact hteq
              rw [this, hl0, ← h0C]
              rfl
            rw [← hlast_eq]
            exact hok0 ⟨t, ht0⟩
          · simp only [cfg, lbl, ht0, ht1, ↓reduceDIte]
            let r := (t - len0) % lenC
            have hr_lt : r < lenC := Nat.mod_lt _ hlenC_pos
            have hnext_mod : (t + 1 - len0) % lenC = (r + 1) % lenC := by
              have hsub : t + 1 - len0 = (t - len0) + 1 := by omega
              rw [hsub, Nat.add_mod, Nat.add_mod r 1 lenC]; simp [r]
            by_cases hr1 : r + 1 < lenC
            · have hmod : (t + 1 - len0) % lenC = r + 1 := by
                rw [hnext_mod, Nat.mod_eq_of_lt hr1]
              have hst := hokC ⟨r, hr_lt⟩
              have h1 : (⟨(t - len0) % lenC, by omega⟩ : Fin (lenC + 1)) =
                  (⟨r, hr_lt⟩ : Fin lenC).castSucc := rfl
              have h2 : (⟨(t + 1 - len0) % lenC, by omega⟩ : Fin (lenC + 1)) =
                  (⟨r, hr_lt⟩ : Fin lenC).succ := by ext; exact hmod
              rw [h1, h2]
              exact hst
            · have hreq : r + 1 = lenC := by omega
              have hmod : (t + 1 - len0) % lenC = 0 := by rw [hnext_mod, hreq, Nat.mod_self]
              have hst := hokC ⟨r, hr_lt⟩
              have hclose : cfgC ⟨(t + 1 - len0) % lenC, by omega⟩ =
                  cfgC (⟨r, hr_lt⟩ : Fin lenC).succ := by
                simp only [hmod]
                have hzero : (⟨0, by omega⟩ : Fin (lenC + 1)) = 0 := rfl
                have hsucc : (⟨r, hr_lt⟩ : Fin lenC).succ = ⟨lenC, Nat.lt_succ_self _⟩ := by
                  ext; exact hreq
                rw [hzero, h0C, hsucc, hlC]
              rw [hclose]
              exact hst
      let ρ : M.MaximalHistory := .infinite cfg lbl hcfg_init hcfg_step
      have hnf : M.IsNeighbourhoodFair ρ := by
        intro I hI hinf_en t₀
        obtain ⟨t₁, ht₁, hen⟩ := hinf_en len0
        have hnot1 : ¬ t₁ < len0 := by omega
        have hχ₁S : cfg t₁ ∈ S := by
          simp only [cfg, hnot1, ↓reduceDIte]
          exact hinvC _
        obtain ⟨u, huS, v, hvS, hst⟩ := hfairS I hI ⟨cfg t₁, hχ₁S, hen⟩
        have hmem : (u, I, v) ∈ edgesS.toList := by
          rw [Finset.mem_toList]; simp [edgesS, huS, hvS, hst]
        obtain ⟨i, _, hi2, _⟩ := hcovC (u, I, v) hmem
        let t := len0 + (t₀ + 1) * lenC + i.val
        have hmul_ge : t₀ + 1 ≤ (t₀ + 1) * lenC := Nat.le_mul_of_pos_right _ hlenC_pos
        have ht_ge : t ≥ t₀ := by dsimp only [t]; omega
        have ht_not : ¬ t < len0 := by omega
        have hmod : (t - len0) % lenC = i.val := by
          have hsub : t - len0 = i.val + (t₀ + 1) * lenC := by omega
          rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
        refine ⟨t, ht_ge, ?_⟩
        simp only [lbl, ht_not, ↓reduceDIte]
        have : (⟨(t - len0) % lenC, Nat.mod_lt _ hlenC_pos⟩ : Fin lenC) = i := by
          ext; exact hmod
        rw [this, hi2]
      obtain ⟨γ, k, _, hstab⟩ := hsup ρ hnf
      refine ⟨γ, fun χ hχS j ↦ ?_⟩
      obtain ⟨v, hvS, I, _, hst⟩ := htotalS χ hχS
      have hmem : (χ, I, v) ∈ edgesS.toList := by
        rw [Finset.mem_toList]; simp [edgesS, hχS, hvS, hst]
      obtain ⟨i, hi1, _, _⟩ := hcovC (χ, I, v) hmem
      let l := len0 + (k + 1) * lenC + i.val
      have hmul_ge : k + 1 ≤ (k + 1) * lenC := Nat.le_mul_of_pos_right _ hlenC_pos
      have hlk : k ≤ l := by dsimp only [l]; omega
      have hl_not : ¬ l < len0 := by omega
      have hmod : (l - len0) % lenC = i.val := by
        have hsub : l - len0 = i.val + (k + 1) * lenC := by omega
        rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
      have hst_l : ρ.stateAt l = some χ := by
        simp only [ρ, MaximalHistory.stateAt_infinite, cfg, hl_not, ↓reduceDIte, Option.some.injEq]
        have : (⟨(l - len0) % lenC, by omega⟩ : Fin (lenC + 1)) = i.castSucc := by
          ext; exact hmod
        rw [this, hi1]
      exact hstab l hlk χ hst_l j (Finset.mem_univ j)
  · intro ⟨hdead_mono, hscc_mono⟩ ρ hfair
    cases ρ with
    | finite len cfg lbl hinit hstep hdead =>
      let χ := cfg ⟨len, Nat.lt_succ_self len⟩
      have hst_end :
          (MaximalHistory.finite len cfg lbl hinit hstep hdead).stateAt len = some χ :=
        MaximalHistory.stateAt_finite_of_le len cfg lbl hinit hstep hdead le_rfl
      obtain ⟨γ, hmono⟩ := hdead_mono χ (MaximalHistory.reach_of_stateAt hst_end) hdead
      refine ⟨γ, len, by simp only [MaximalHistory.validIdx_finite_iff, le_rfl],
        fun l hl χ' hχ' j _ ↦ ?_⟩
      have hle : l ≤ len := by
        by_contra hgt
        rw [MaximalHistory.stateAt_finite_of_gt _ _ _ _ _ _ (Nat.lt_of_not_ge hgt)] at hχ'
        cases hχ'
      have hleq : l = len := le_antisymm hle hl
      subst hleq
      rw [MaximalHistory.stateAt_finite_of_le _ _ _ _ _ _ le_rfl, Option.some.injEq] at hχ'
      subst hχ'
      exact hmono j
    | infinite cfg lbl hinit hstep =>
      classical
      let S : Finset (Config N Q) :=
        Finset.univ.filter fun χ ↦ ∀ t₀ : ℕ, ∃ t ≥ t₀, cfg t = χ
      have hbound : ∃ K : ℕ, ∀ t ≥ K, cfg t ∈ S := by
        have hfin_not : ∀ χ : Config N Q, χ ∉ S → ∃ n : ℕ, ∀ t ≥ n, cfg t ≠ χ := by
          intro χ hχ
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_exists,
            not_and] at hχ
          exact hχ
        have hex : ∀ χ : Config N Q, ∃ n : ℕ, χ ∉ S → ∀ t ≥ n, cfg t ≠ χ := by
          intro χ
          by_cases h : χ ∈ S
          · exact ⟨0, fun h' ↦ absurd h h'⟩
          · obtain ⟨n, hn⟩ := hfin_not χ h
            exact ⟨n, fun _ ↦ hn⟩
        choose f hf using hex
        refine ⟨Finset.univ.sup f, fun t ht ↦ ?_⟩
        by_contra hnot
        exact hf (cfg t) hnot t (le_trans (Finset.le_sup (f := f) (Finset.mem_univ _)) ht) rfl
      obtain ⟨K, hK⟩ := hbound
      have hS_ne : S.Nonempty := ⟨cfg K, hK K le_rfl⟩
      have hreach_run : ∀ a b : ℕ, a ≤ b → M.Reach (cfg a) (cfg b) := by
        intro a b hab
        induction hab with
        | refl => exact M.reach_refl _
        | step _ ih => exact M.reach_trans ih (M.reach_of_step (hstep _))
      have hS_scc : M.IsReachableNbdFairSCC S := by
        refine ⟨hS_ne, ?_, ?_, ?_, ?_⟩
        · intro χ hχ
          obtain ⟨t, _, ht⟩ := (Finset.mem_filter.mp hχ).2 0
          rw [← hinit, ← ht]
          exact hreach_run 0 t (Nat.zero_le t)
        · intro u hu v hv
          obtain ⟨t₁, ht₁, hu_eq⟩ := (Finset.mem_filter.mp hu).2 K
          obtain ⟨t₂, ht₂, hv_eq⟩ := (Finset.mem_filter.mp hv).2 t₁
          rw [← hu_eq, ← hv_eq]
          clear hv_eq
          induction ht₂ with
          | refl => exact Relation.ReflTransGen.refl
          | @step m hle ih =>
            have hKm : K ≤ m := le_trans ht₁ hle
            refine Relation.ReflTransGen.tail ih ⟨hK m hKm,
              hK (m + 1) (by omega), lbl m, (hstep m).1, hstep m⟩
        · intro u hu
          obtain ⟨t, ht, hu_eq⟩ := (Finset.mem_filter.mp hu).2 K
          refine ⟨cfg (t + 1), hK (t + 1) (by omega), lbl t, (hstep t).1, ?_⟩
          rw [← hu_eq]
          exact hstep t
        · intro I hI ⟨χ, hχS, hen⟩
          have hinf_en : ∀ t₀ : ℕ, ∃ t ≥ t₀, M.EnabledAt I (cfg t) := by
            intro t₀
            obtain ⟨t, ht, hteq⟩ := (Finset.mem_filter.mp hχS).2 t₀
            exact ⟨t, ht, hteq.symm ▸ hen⟩
          obtain ⟨t, ht, hlbl⟩ := hfair I hI hinf_en K
          exact ⟨cfg t, hK t ht, cfg (t + 1), hK (t + 1) (by omega), hlbl ▸ hstep t⟩
      obtain ⟨γ, hmono⟩ := hscc_mono S hS_scc
      refine ⟨γ, K, MaximalHistory.validIdx_infinite cfg lbl hinit hstep K,
        fun l hl χ' hχ' j _ ↦ ?_⟩
      rw [MaximalHistory.stateAt_infinite, Option.some.injEq] at hχ'
      subst hχ'
      exact hmono (cfg l) (hK l hl) j

/-- Constructive decidability of `M.SupportsCollectiveMemoryNbdFair` (Theorem 2, Part 1 under
the weaker neighbourhood-fairness reading). -/
instance decidableSupportsCollectiveMemoryNbdFair :
    Decidable M.SupportsCollectiveMemoryNbdFair :=
  decidable_of_iff' _ M.supportsCollectiveMemoryNbdFair_iff_fairSCC

end MemorySystem

end Papers.arxiv_2106_11505
