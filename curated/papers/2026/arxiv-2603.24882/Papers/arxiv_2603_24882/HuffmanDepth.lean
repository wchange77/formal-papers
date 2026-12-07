module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Torres Ramos, Vihan Lakshman, Chen
   Luo, Todd Treangen, Benjamin Coleman, "AutoCSF: Provably Space-Efficient Indexing of Skewed
   Key-Value Workloads via Filter-Augmented Compressed Static Functions", arXiv:2603.24882,
   https://arxiv.org/abs/2603.24882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24882.Defs

import Papers.arxiv_2603_24882.WeightInterlacing
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Two-Queue Huffman Depth Coupling and Codebook Bounds

Establishes symmetric factor-2 maximum-depth bounds for van Leeuwen's two-queue canonical Huffman
construction (`Cslib.Algorithms.Lean.Huffman.huffman`) under a single-symbol frequency update
`f' = Function.update f v₀ f'₀` with `f'₀ ≤ f v₀`:
* `huffmanMaxDepth f' syms ≤ 2 * huffmanMaxDepth f syms`
* `huffmanMaxDepth f syms ≤ 2 * huffmanMaxDepth f' syms`

Consequently, the canonical Huffman codebook cost `D_e = n * ⌈log₂ l_max⌉` changes by at most `n`
bits in either direction (`|D_e - D_{e'}| ≤ n`), supplying the codebook bounds needed by Theorems
4.2 and 4.4 of `arXiv:2603.24882` (`main.tex:320, 375`).

We also commit a concrete 6-symbol witness (`huffman_depth_drop_gt_one_witness`) showing that the
intermediate claim in the proof of Theorem 4.4 (`main.tex:375`) that replacing `f₀` with `f'₀`
decreases the Huffman tree depth by at most `1` does not hold in general (depth drops from `5` to
`3` on `[100, 49, 30, 18, 11, 10]` when `100` drops to `14`); the factor-2 theorem above repairs
this step while preserving the exact codebook bound `D_e - D_{e'} ≤ n`.

## Proof outline

1. Weight-queue interlacing (`WeightInterlacing.lean`): for sorted weight lists `u` (from `f`) and
   `v` (from `f'`) differing in one entry (`f'₀ ≤ f v₀`), repeated two-smallest merges preserve
   `s_v(t) ≤ s_u(t) ≤ s_v(t+1)` and `v[i] ≤ u[i] ≤ v[i+1]`.
2. Two-queue head coupling: in two-queue Huffman (`q₁` sorted leaves, `q₂` FIFO internal nodes),
   the internal-node pop counts `P_u(t), P_v(t)` satisfy `|P_u(t) - P_v(t)| ≤ 1` at every step `t`.
3. Running-maximum recurrence: `M(t) = if P(t) = 0 then 1 else M(P(t) - 1) + 1`, from which
   `P₁(t) ≤ P₂(t) + 1` implies `M₁(t) ≤ 2 * M₂(t)` by strong induction.
-/

public section

namespace Papers.arxiv_2603_24882

open Cslib.Algorithms.Lean.Huffman

/-! ### Part 1: Two-Queue State Machine, Exact Recurrence, and Head Coupling -/

private structure TQState where
  l : ℕ
  p : ℕ
  qs : List (ℕ × ℕ)

private def tqPop (ws : List ℕ) (l : ℕ) (qs : List (ℕ × ℕ)) (p : ℕ) :
    Option ((ℕ × ℕ) × ℕ × ℕ) :=
  match ws[l]?, qs[p]? with
  | none, none => none
  | none, some q => some (q, l, p + 1)
  | some w, none => some ((w, 0), l + 1, p)
  | some w, some q =>
    if w ≤ q.1 then some ((w, 0), l + 1, p)
    else some (q, l, p + 1)

private def tqStep (ws : List ℕ) (st : TQState) : TQState :=
  match tqPop ws st.l st.qs st.p with
  | none => st
  | some (a, l₁, p₁) =>
    match tqPop ws l₁ st.qs p₁ with
    | none => st
    | some (b, l₂, p₂) =>
      ⟨l₂, p₂, st.qs ++ [(a.1 + b.1, max a.2 b.2 + 1)]⟩

private def tqRun (ws : List ℕ) (t : ℕ) : TQState :=
  (tqStep ws)^[t] ⟨0, 0, []⟩

private def tqRunMax (qs : List (ℕ × ℕ)) (k : ℕ) : ℕ :=
  ((qs.take (k + 1)).map Prod.snd).foldl max 0

private def mergeSorted : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x ≤ y then x :: mergeSorted xs (y :: ys)
    else y :: mergeSorted (x :: xs) ys

private lemma mergeSorted_nil_left (ys : List ℕ) : mergeSorted [] ys = ys := by
  simp [mergeSorted]

private lemma mergeSorted_nil_right (xs : List ℕ) : mergeSorted xs [] = xs := by
  cases xs <;> simp [mergeSorted]

private lemma mergeSorted_perm (xs ys : List ℕ) :
    (mergeSorted xs ys).Perm (xs ++ ys) := by
  induction xs generalizing ys with
  | nil => simp [mergeSorted]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [mergeSorted]
    | cons y ys ihy =>
      simp only [mergeSorted]
      split_ifs
      · exact (ihx (y :: ys)).cons x
      · exact (ihy.cons y).trans List.perm_middle.symm

private lemma mergeSorted_pairwise {xs ys : List ℕ}
    (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· ≤ ·)) :
    (mergeSorted xs ys).Pairwise (· ≤ ·) := by
  induction xs generalizing ys with
  | nil => simpa [mergeSorted] using hy
  | cons x xs ihx =>
    induction ys with
    | nil => simpa [mergeSorted] using hx
    | cons y ys ihy =>
      simp only [mergeSorted]
      split_ifs with hxy
      · refine List.pairwise_cons.mpr ⟨?_, ihx (List.pairwise_cons.mp hx).2 hy⟩
        intro z hz
        have hmem := (mergeSorted_perm xs (y :: ys)).subset hz
        rcases List.mem_append.mp hmem with hzx | hzy
        · exact (List.pairwise_cons.mp hx).1 z hzx
        · rcases List.mem_cons.mp hzy with rfl | hzy'
          · exact hxy
          · exact le_trans hxy ((List.pairwise_cons.mp hy).1 z hzy')
      · refine List.pairwise_cons.mpr ⟨?_, ihy (List.pairwise_cons.mp hy).2⟩
        intro z hz
        have hmem := (mergeSorted_perm (x :: xs) ys).subset hz
        rcases List.mem_append.mp hmem with hzx | hzy
        · rcases List.mem_cons.mp hzx with rfl | hzx'
          · omega
          · exact le_trans (by omega) ((List.pairwise_cons.mp hx).1 z hzx')
        · exact (List.pairwise_cons.mp hy).1 z hzy

private lemma eq_of_perm_of_pairwise {l₁ l₂ : List ℕ}
    (hp : l₁.Perm l₂) (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·)) :
    l₁ = l₂ :=
  hp.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) h₁ h₂

private lemma mergeSorted_append_singleton {xs ys : List ℕ} {z : ℕ}
    (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· ≤ ·)) (hz : ∀ y ∈ ys, y ≤ z) :
    mergeSorted xs (ys ++ [z]) = insertSorted z (mergeSorted xs ys) := by
  have hyz : (ys ++ [z]).Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    exact ⟨hy, List.pairwise_singleton _ _, fun y hy' _ hmem ↦ by
      simp only [List.mem_singleton] at hmem; subst hmem; exact hz y hy'⟩
  apply eq_of_perm_of_pairwise _ (mergeSorted_pairwise hx hyz)
    (insertSorted_pairwise (mergeSorted_pairwise hx hy))
  calc (mergeSorted xs (ys ++ [z])).Perm (xs ++ (ys ++ [z])) := mergeSorted_perm _ _
    _ ≈ z :: (xs ++ ys) := by
      rw [← List.append_assoc]
      exact List.perm_append_singleton z (xs ++ ys)
    _ ≈ z :: mergeSorted xs ys := (mergeSorted_perm xs ys).symm.cons z
    _ ≈ insertSorted z (mergeSorted xs ys) := (insertSorted_perm z _).symm

private lemma pairwise_le_getElem {l : List ℕ} (hl : l.Pairwise (· ≤ ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < l.length) : l[i] ≤ l[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_refl _
  · exact List.pairwise_iff_getElem.mp hl i j (by omega) hj hlt

private lemma tqPop_spec {ws : List ℕ} {l p : ℕ} {qs : List (ℕ × ℕ)}
    (hws : ws.Pairwise (· ≤ ·)) (hqs : (qs.map Prod.fst).Pairwise (· ≤ ·))
    (hl : l ≤ ws.length) (hp : p ≤ qs.length)
    (hne : l < ws.length ∨ p < qs.length) :
    ∃ a l' p',
      tqPop ws l qs p = some (a, l', p') ∧
      l' ≤ ws.length ∧ p' ≤ qs.length ∧ l' + p' = l + p + 1 ∧
      mergeSorted (ws.drop l) ((qs.drop p).map Prod.fst) =
        a.1 :: mergeSorted (ws.drop l') ((qs.drop p').map Prod.fst) ∧
      (∀ i, l' ≤ i → ∀ hi : i < ws.length, a.1 ≤ ws[i]) ∧
      (∀ j, p' ≤ j → ∀ hj : j < qs.length, a.1 ≤ qs[j].1) ∧
      ((l' = l + 1 ∧ p' = p ∧ ∃ hlw : l < ws.length, a = (ws[l], 0) ∧
          ∀ j, p ≤ j → ∀ hj : j < qs.length, ws[l] ≤ qs[j].1) ∨
       (l' = l ∧ p' = p + 1 ∧ ∃ hpq : p < qs.length, a = qs[p] ∧
          ∀ i, l ≤ i → ∀ hi : i < ws.length, qs[p].1 < ws[i])) := by
  by_cases hlw : l < ws.length
  · by_cases hpq : p < qs.length
    · simp only [tqPop, List.getElem?_eq_getElem hlw, List.getElem?_eq_getElem hpq]
      have hdw : ws.drop l = ws[l] :: ws.drop (l + 1) := List.drop_eq_getElem_cons hlw
      have hdq : qs.drop p = qs[p] :: qs.drop (p + 1) := List.drop_eq_getElem_cons hpq
      split_ifs with hle
      · refine ⟨(ws[l], 0), l + 1, p, rfl, by omega, hp, by omega, ?_, ?_, ?_,
          Or.inl ⟨rfl, rfl, hlw, rfl, ?_⟩⟩
        · rw [hdw, hdq, List.map_cons]
          simp only [mergeSorted, hle, ↓reduceIte]
        · intro i hi hilen
          exact pairwise_le_getElem hws (by omega) hilen
        · intro j hj hjlen
          have hqp : qs[p].1 ≤ qs[j].1 := by
            have := pairwise_le_getElem hqs (i := p) (j := j) hj (by simpa using hjlen)
            simpa using this
          exact le_trans hle hqp
        · intro j hj hjlen
          have hqp : qs[p].1 ≤ qs[j].1 := by
            have := pairwise_le_getElem hqs (i := p) (j := j) hj (by simpa using hjlen)
            simpa using this
          exact le_trans hle hqp
      · refine ⟨qs[p], l, p + 1, rfl, hl, by omega, by omega, ?_, ?_, ?_,
          Or.inr ⟨rfl, rfl, hpq, rfl, ?_⟩⟩
        · rw [hdw, hdq, List.map_cons]
          simp only [mergeSorted, hle, ↓reduceIte]
        · intro i hi hilen
          have hwl : ws[l] ≤ ws[i] := pairwise_le_getElem hws hi hilen
          omega
        · intro j hj hjlen
          have := pairwise_le_getElem hqs (i := p) (j := j) (by omega) (by simpa using hjlen)
          simpa using this
        · intro i hi hilen
          have hwl : ws[l] ≤ ws[i] := pairwise_le_getElem hws hi hilen
          omega
    · have hp_eq : p = qs.length := by omega
      simp only [tqPop, List.getElem?_eq_getElem hlw,
        List.getElem?_eq_none (by omega : qs.length ≤ p)]
      have hdw : ws.drop l = ws[l] :: ws.drop (l + 1) := List.drop_eq_getElem_cons hlw
      have hdq : qs.drop p = [] := List.drop_eq_nil_of_le (by omega)
      refine ⟨(ws[l], 0), l + 1, p, rfl, by omega, hp, by omega, ?_, ?_, ?_,
        Or.inl ⟨rfl, rfl, hlw, rfl, fun j hj hjlen ↦ by omega⟩⟩
      · rw [hdw, hdq, List.map_nil, mergeSorted_nil_right, mergeSorted_nil_right]
      · intro i hi hilen; exact pairwise_le_getElem hws (by omega) hilen
      · intro j hj hjlen; omega
  · have hpq : p < qs.length := by omega
    simp only [tqPop, List.getElem?_eq_none (by omega : ws.length ≤ l),
      List.getElem?_eq_getElem hpq]
    have hdw : ws.drop l = [] := List.drop_eq_nil_of_le (by omega)
    have hdq : qs.drop p = qs[p] :: qs.drop (p + 1) := List.drop_eq_getElem_cons hpq
    refine ⟨qs[p], l, p + 1, rfl, hl, by omega, by omega, ?_, ?_, ?_,
      Or.inr ⟨rfl, rfl, hpq, rfl, fun i hi hilen ↦ by omega⟩⟩
    · rw [hdw, hdq, List.map_cons, mergeSorted_nil_left, mergeSorted_nil_left]
    · intro i hi hilen; omega
    · intro j hj hjlen
      have := pairwise_le_getElem hqs (i := p) (j := j) (by omega) (by simpa using hjlen)
      simpa using this

private lemma foldl_max_ge (init : ℕ) (l : List ℕ) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact le_refl _
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left init x) (ih (max init x))

private lemma foldl_max_mem_le {init : ℕ} {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_trans (le_max_right init x) (foldl_max_ge _ ys)
    · exact ih hmem

private lemma foldl_max_le_iff {init b : ℕ} {l : List ℕ} :
    l.foldl max init ≤ b ↔ init ≤ b ∧ ∀ x ∈ l, x ≤ b := by
  induction l generalizing init with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
    tauto

private lemma tqRunMax_zero (qs : List (ℕ × ℕ)) (h : 0 < qs.length) :
    tqRunMax qs 0 = qs[0].2 := by
  rcases qs with _ | ⟨q, rest⟩
  · simp at h
  · simp [tqRunMax]

private lemma tqRunMax_succ (qs : List (ℕ × ℕ)) {k : ℕ} (hk : k + 1 < qs.length) :
    tqRunMax qs (k + 1) = max (tqRunMax qs k) qs[k + 1].2 := by
  simp only [tqRunMax, List.take_succ_eq_append_getElem hk, List.map_append, List.map_singleton,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

private lemma tqRunMax_append_left (qs : List (ℕ × ℕ)) (c : ℕ × ℕ) {k : ℕ} (hk : k < qs.length) :
    tqRunMax (qs ++ [c]) k = tqRunMax qs k := by
  simp only [tqRunMax]
  rw [List.take_append_of_le_length (by omega)]

private lemma tqRunMax_mono (qs : List (ℕ × ℕ)) {i j : ℕ} (hij : i ≤ j) (hj : j < qs.length) :
    tqRunMax qs i ≤ tqRunMax qs j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact le_refl _
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_refl _
    · rw [tqRunMax_succ qs hj]
      exact le_trans (ih (by omega) (by omega)) (le_max_left _ _)

private lemma tqRunMax_ge_getElem (qs : List (ℕ × ℕ)) {j k : ℕ}
    (hjk : j ≤ k) (hk : k < qs.length) :
    qs[j].2 ≤ tqRunMax qs k := by
  have hmem : qs[j].2 ∈ (qs.take (k + 1)).map Prod.snd := by
    refine List.mem_map.mpr ⟨qs[j], ?_, rfl⟩
    have hj1 : j < (qs.take (k + 1)).length := by rw [List.length_take]; omega
    have hget : (qs.take (k + 1))[j] = qs[j] := List.getElem_take
    rw [← hget]
    exact List.getElem_mem hj1
  exact foldl_max_mem_le hmem

private lemma tqRunMax_le_of_forall (qs : List (ℕ × ℕ)) {k b : ℕ} (hk : k < qs.length)
    (h : ∀ (j : ℕ) (hj : j ≤ k), (qs[j]'(by omega)).2 ≤ b) :
    tqRunMax qs k ≤ b := by
  simp only [tqRunMax, foldl_max_le_iff]
  refine ⟨Nat.zero_le b, fun x hx ↦ ?_⟩
  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
  rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
  have hjk : j ≤ k := by rw [List.length_take] at hj; omega
  simpa [List.getElem_take] using h j hjk

private structure TQInv (ws : List ℕ) (t : ℕ) (st : TQState) : Prop where
  hl : st.l ≤ ws.length
  hqs_len : st.qs.length = t
  hp : st.p ≤ t
  hp_lt : 1 ≤ t → st.p < t
  hlp : st.l + st.p = 2 * t
  hqs_sorted : (st.qs.map Prod.fst).Pairwise (· ≤ ·)
  hrem : mergeSorted (ws.drop st.l) ((st.qs.drop st.p).map Prod.fst) = weightStep^[t] ws
  hleaf_le : ∀ (i : ℕ) (hi : i < st.l) (j : ℕ), st.p ≤ j → ∀ (hj : j < st.qs.length),
    ws[i]'(by omega) ≤ st.qs[j].1
  hint_lt : ∀ (j : ℕ) (hj : j < st.p) (i : ℕ), st.l ≤ i → ∀ (hi : i < ws.length),
    (st.qs[j]'(by omega)).1 < ws[i]
  hpair_bound : ∀ (k : ℕ) (hk : k < st.qs.length),
    ∃ x y, st.qs[k].1 = x + y ∧
      (∀ (i : ℕ), st.l ≤ i → ∀ (hi : i < ws.length), x ≤ ws[i] ∧ y ≤ ws[i]) ∧
      (∀ (j : ℕ), st.p ≤ j → ∀ (hj : j < st.qs.length), x ≤ st.qs[j].1 ∧ y ≤ st.qs[j].1)
  hqs_wt : ∀ (k : ℕ) (hk : k < st.qs.length), st.qs[k].1 = mergeSum (weightStep^[k] ws)
  hheight_pos : ∀ (k : ℕ) (hk : k < st.qs.length), 1 ≤ st.qs[k].2
  hmax_rec : ∀ k, k < st.qs.length →
    tqRunMax st.qs k =
      if (tqRun ws (k + 1)).p = 0 then 1
      else tqRunMax st.qs ((tqRun ws (k + 1)).p - 1) + 1
  hpop_lt_unpop : ∀ (j : ℕ) (hj : j < st.p),
    ∃ (k : ℕ) (hk : k < st.qs.length), st.p ≤ k ∧ (st.qs[j]'(by omega)).2 < st.qs[k].2
  hp_lt_all : ∀ k, 1 ≤ k → k ≤ t → (tqRun ws k).p < k

private lemma tqRun_succ (ws : List ℕ) (t : ℕ) :
    tqRun ws (t + 1) = tqStep ws (tqRun ws t) := by
  simp only [tqRun, Function.iterate_succ_apply']

private lemma tqStep_max_rec_last {ws : List ℕ} {t : ℕ} {st : TQState}
    (hst : st = tqRun ws t) (ih : TQInv ws t st)
    {a b : ℕ × ℕ} {l₁ p₁ l₂ p₂ : ℕ}
    (hp₂ : p₂ ≤ st.qs.length)
    (ha_case : (l₁ = st.l + 1 ∧ p₁ = st.p ∧ ∃ _ : st.l < ws.length, a = (ws[st.l]'(by omega), 0)) ∨
      (l₁ = st.l ∧ p₁ = st.p + 1 ∧ ∃ hpq : st.p < st.qs.length, a = st.qs[st.p]))
    (hb_case : (l₂ = l₁ + 1 ∧ p₂ = p₁ ∧ ∃ _ : l₁ < ws.length, b = (ws[l₁]'(by omega), 0)) ∨
      (l₂ = l₁ ∧ p₂ = p₁ + 1 ∧ ∃ hpq : p₁ < st.qs.length, b = st.qs[p₁])) :
    let qs' := st.qs ++ [(a.1 + b.1, max a.2 b.2 + 1)]
    tqRunMax qs' t = if p₂ = 0 then 1 else tqRunMax qs' (p₂ - 1) + 1 := by
  intro qs'
  have hc_get : qs'[t]'(by simp [qs', ih.hqs_len]) = (a.1 + b.1, max a.2 b.2 + 1) := by
    simp [qs', ih.hqs_len]
  cases t with
  | zero =>
    have hst_p0 : st.p = 0 := by have := ih.hp; omega
    have hst_len0 : st.qs.length = 0 := ih.hqs_len
    have hp2_0 : p₂ = 0 := by omega
    have ha2 : a.2 = 0 := by
      rcases ha_case with ⟨_, _, _, rfl⟩ | ⟨_, _, hpq', _⟩ <;> [rfl; omega]
    have hb2 : b.2 = 0 := by
      rcases hb_case with ⟨_, _, _, rfl⟩ | ⟨_, _, hpq', _⟩ <;> [rfl; omega]
    rw [tqRunMax_zero qs' (by simp [qs']), hc_get]
    simp [hp2_0, ha2, hb2]
  | succ t' =>
    have hqs_lt : t' < st.qs.length := by rw [ih.hqs_len]; omega
    have hprev : tqRunMax st.qs t' =
        if st.p = 0 then 1 else tqRunMax st.qs (st.p - 1) + 1 := by
      simpa [← hst] using ih.hmax_rec t' hqs_lt
    have hmerge_one : ∀ (hpq : st.p < st.qs.length),
        max (tqRunMax st.qs t') (st.qs[st.p].2 + 1) = tqRunMax st.qs st.p + 1 := by
      intro hpq
      by_cases hp0 : st.p = 0
      · simp only [hp0, ↓reduceIte] at hprev hpq ⊢
        have h1 := ih.hheight_pos 0 hpq
        rw [hprev, tqRunMax_zero st.qs hpq]; omega
      · simp only [hp0, ↓reduceIte] at hprev
        have hstep_max : tqRunMax st.qs st.p =
            max (tqRunMax st.qs (st.p - 1)) st.qs[st.p].2 := by
          have hst_eq : st.p = (st.p - 1) + 1 := by omega
          conv_lhs => rw [hst_eq]
          simpa [← hst_eq] using tqRunMax_succ st.qs (k := st.p - 1) (by omega)
        rw [hprev, hstep_max]; omega
    rw [tqRunMax_succ qs' (by simp [qs', ih.hqs_len]),
      tqRunMax_append_left st.qs _ hqs_lt, hc_get]
    dsimp only
    rcases ha_case with ⟨_, hp1_eq, _, rfl⟩ | ⟨_, hp1_eq, hpq1, rfl⟩ <;>
    rcases hb_case with ⟨_, hp2_eq, _, rfl⟩ | ⟨_, hp2_eq, hpq2, rfl⟩
    · have hp2_eq' : p₂ = st.p := by omega
      rw [hp2_eq', hprev]
      split_ifs with hp0
      · simp
      · rw [tqRunMax_append_left st.qs _ (by omega)]
        omega
    · have hp2_eq' : p₂ = st.p + 1 := by omega
      have hp1_eq' : p₁ = st.p := by omega
      rw [hp2_eq']
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [tqRunMax_append_left st.qs _ (by omega)]
      simp only [hp1_eq'] at hpq2 ⊢
      simpa using hmerge_one hpq2
    · have hp2_eq' : p₂ = st.p + 1 := by omega
      rw [hp2_eq']
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [tqRunMax_append_left st.qs _ (by omega)]
      simpa using hmerge_one hpq1
    · have hp2_eq' : p₂ = st.p + 2 := by omega
      have hp1_eq' : p₁ = st.p + 1 := by omega
      rw [hp2_eq']
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
      rw [tqRunMax_append_left st.qs _ (by omega)]
      simp only [hp1_eq'] at hpq2 ⊢
      have hsub : st.p + 2 - 1 = st.p + 1 := by omega
      rw [hsub, tqRunMax_succ st.qs hpq2]
      have hm1 := hmerge_one hpq1
      omega

private lemma tqRun_inv_step {ws : List ℕ} (hws : ws.Pairwise (· ≤ ·))
    {t : ℕ} (ht : t + 1 < ws.length) (ih : TQInv ws t (tqRun ws t)) :
    TQInv ws (t + 1) (tqRun ws (t + 1)) := by
  set st := tqRun ws t
  have hrem_sum_len : (ws.length - st.l) + (st.qs.length - st.p) = ws.length - t := by
    have h1 := (mergeSorted_perm (ws.drop st.l) ((st.qs.drop st.p).map Prod.fst)).length_eq
    rw [ih.hrem, weightStep_iter_length t (by omega)] at h1
    simp only [List.length_append, List.length_drop, List.length_map] at h1
    omega
  have hne1 : st.l < ws.length ∨ st.p < st.qs.length := by omega
  rcases tqPop_spec hws ih.hqs_sorted ih.hl (p := st.p) (by rw [ih.hqs_len]; exact ih.hp) hne1
    with ⟨a, l₁, p₁, hpop1, hl₁, hp₁, hlp₁, hrem₁, ha_w, ha_q, ha_case⟩
  have hne2 : l₁ < ws.length ∨ p₁ < st.qs.length := by
    have := ih.hlp; have := ih.hqs_len; omega
  rcases tqPop_spec hws ih.hqs_sorted hl₁ hp₁ hne2 with
    ⟨b, l₂, p₂, hpop2, hl₂, hp₂, hlp₂, hrem₂, hb_w, hb_q, hb_case⟩
  set qs' := st.qs ++ [(a.1 + b.1, max a.2 b.2 + 1)]
  have hstep_eq : tqRun ws (t + 1) = ⟨l₂, p₂, qs'⟩ := by
    rw [tqRun_succ]
    change tqStep ws st = _
    dsimp only [tqStep]
    rw [hpop1]
    dsimp only
    rw [hpop2]
  have ha_le_b : a.1 ≤ b.1 := by
    rcases hb_case with ⟨_, _, hlw', rfl, _⟩ | ⟨_, _, hpq', rfl, _⟩
    · exact ha_w l₁ (le_refl l₁) hlw'
    · exact ha_q p₁ (le_refl p₁) hpq'
  have hrem_head : weightStep^[t] ws =
      a.1 :: b.1 :: mergeSorted (ws.drop l₂) ((st.qs.drop p₂).map Prod.fst) := by
    rw [← ih.hrem, hrem₁, hrem₂]
  have hmerge_sum : mergeSum (weightStep^[t] ws) = a.1 + b.1 := by
    rw [hrem_head, mergeSum_cons_cons]
  have hqs_le_ab : ∀ (k : ℕ) (hk : k < st.qs.length), st.qs[k].1 ≤ a.1 + b.1 := by
    intro k hk
    rcases ih.hpair_bound k hk with ⟨x, y, hxy, hxw, hxq⟩
    have hx_le_a : x ≤ a.1 := by
      rcases ha_case with ⟨_, _, hlw', rfl, _⟩ | ⟨_, _, hpq', rfl, _⟩
      · exact (hxw st.l (le_refl _) hlw').1
      · exact (hxq st.p (le_refl _) hpq').1
    have hy_le_b : y ≤ b.1 := by
      rcases hb_case with ⟨_, _, hlw', rfl, _⟩ | ⟨_, _, hpq', rfl, _⟩
      · exact (hxw l₁ (by rcases ha_case with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) hlw').2
      · exact (hxq p₁ (by rcases ha_case with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega) hpq').2
    omega
  have hqs_sorted' : (qs'.map Prod.fst).Pairwise (· ≤ ·) := by
    rw [List.map_append, List.map_singleton, List.pairwise_append]
    refine ⟨ih.hqs_sorted, List.pairwise_singleton _ _, fun y hy _ hz ↦ ?_⟩
    simp only [List.mem_singleton] at hz; subst hz
    rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
    rcases List.mem_iff_getElem.mp hq with ⟨k, hk, rfl⟩
    exact hqs_le_ab k hk
  have hrem' : mergeSorted (ws.drop l₂) ((qs'.drop p₂).map Prod.fst) = weightStep^[t + 1] ws := by
    have hdrop : qs'.drop p₂ = st.qs.drop p₂ ++ [(a.1 + b.1, max a.2 b.2 + 1)] :=
      List.drop_append_of_le_length hp₂
    have hqs_drop_pw : ((st.qs.drop p₂).map Prod.fst).Pairwise (· ≤ ·) := by
      rw [List.map_drop]
      exact ih.hqs_sorted.drop
    rw [hdrop, List.map_append, List.map_singleton]
    rw [mergeSorted_append_singleton hws.drop hqs_drop_pw]
    · rw [Function.iterate_succ_apply', hrem_head, weightStep_cons_cons]
    · intro y hy
      rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
      rcases List.mem_iff_getElem.mp hq with ⟨j, hj, rfl⟩
      have hlen_j : p₂ + j < st.qs.length := by rw [List.length_drop] at hj; omega
      simpa [List.getElem_drop] using hqs_le_ab (p₂ + j) hlen_j
  have hqs_len' : qs'.length = t + 1 := by simp [qs', ih.hqs_len]
  have hlp_eq : l₂ + p₂ = 2 * (t + 1) := by have := ih.hlp; omega
  have hp_lt' : p₂ < t + 1 := by omega
  have hl_mono : st.l ≤ l₁ ∧ l₁ ≤ l₂ := by
    constructor
    · rcases ha_case with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    · rcases hb_case with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hp_mono : st.p ≤ p₁ ∧ p₁ ≤ p₂ := by
    constructor
    · rcases ha_case with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
    · rcases hb_case with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
  have hleaf_le' : ∀ (i : ℕ) (hi : i < l₂) (j : ℕ), p₂ ≤ j → ∀ (hj : j < qs'.length),
      ws[i]'(by omega) ≤ qs'[j].1 := by
    intro i hi j hj hjlen
    by_cases hjold : j < st.qs.length
    · rw [List.getElem_append_left hjold]
      by_cases hi0 : i < st.l
      · exact ih.hleaf_le i hi0 j (by omega) hjold
      · by_cases hi1 : i < l₁
        · rcases ha_case with ⟨rfl, rfl, hlw', _, hle_q⟩ | ⟨rfl, _⟩
          · have : i = st.l := by omega
            subst this; exact hle_q j (by omega) hjold
          · omega
        · rcases hb_case with ⟨rfl, rfl, hlw', _, hle_q⟩ | ⟨rfl, _⟩
          · have : i = l₁ := by omega
            subst this; exact hle_q j (by omega) hjold
          · omega
    · have hjeq : j = st.qs.length := by simp [qs'] at hjlen; omega
      subst hjeq
      simp only [qs', List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
      by_cases hi0 : i < st.l
      · have hle_a : ws[i]'(by omega) ≤ a.1 := by
          rcases ha_case with ⟨_, _, hlw', rfl, _⟩ | ⟨_, _, hpq', rfl, _⟩
          · exact pairwise_le_getElem hws (by omega) hlw'
          · exact ih.hleaf_le i hi0 st.p (le_refl _) hpq'
        omega
      · by_cases hi1 : i < l₁
        · rcases ha_case with ⟨rfl, _, hlw', rfl, _⟩ | ⟨rfl, _⟩
          · have : i = st.l := by omega
            subst this; dsimp only; omega
          · omega
        · rcases hb_case with ⟨rfl, _, hlw', rfl, _⟩ | ⟨rfl, _⟩
          · have : i = l₁ := by omega
            subst this; dsimp only; omega
          · omega
  have hint_lt' : ∀ (j : ℕ) (hj : j < p₂) (i : ℕ), l₂ ≤ i → ∀ (hi : i < ws.length),
      (qs'[j]'(by omega)).1 < ws[i] := by
    intro j hj i hi hilen
    have hjold : j < st.qs.length := by omega
    rw [List.getElem_append_left hjold]
    by_cases hj0 : j < st.p
    · exact ih.hint_lt j hj0 i (by omega) hilen
    · by_cases hj1 : j < p₁
      · rcases ha_case with ⟨_, rfl, _⟩ | ⟨rfl, rfl, hpq', _, hlt_w⟩
        · omega
        · have : j = st.p := by omega
          subst this; exact hlt_w i (by omega) hilen
      · rcases hb_case with ⟨_, rfl, _⟩ | ⟨rfl, rfl, hpq', _, hlt_w⟩
        · omega
        · have : j = p₁ := by omega
          subst this; exact hlt_w i (by omega) hilen
  have hpair_bound' : ∀ (k : ℕ) (hk : k < qs'.length),
      ∃ x y, qs'[k].1 = x + y ∧
        (∀ (i : ℕ), l₂ ≤ i → ∀ (hi : i < ws.length), x ≤ ws[i] ∧ y ≤ ws[i]) ∧
        (∀ (j : ℕ), p₂ ≤ j → ∀ (hj : j < qs'.length), x ≤ qs'[j].1 ∧ y ≤ qs'[j].1) := by
    intro k hk
    by_cases hkold : k < st.qs.length
    · rw [List.getElem_append_left hkold]
      rcases ih.hpair_bound k hkold with ⟨x, y, hxy, hxw, hxq⟩
      refine ⟨x, y, hxy, fun i hi hilen ↦ hxw i (by omega) hilen, fun j hj hjlen ↦ ?_⟩
      by_cases hjold : j < st.qs.length
      · rw [List.getElem_append_left hjold]
        exact hxq j (by omega) hjold
      · have hjeq : j = st.qs.length := by simp [qs'] at hjlen; omega
        subst hjeq
        simp only [qs', List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
        have hx_le : x ≤ a.1 := by
          rcases ha_case with ⟨_, _, hlw', rfl, _⟩ | ⟨_, _, hpq', rfl, _⟩
          · exact (hxw st.l (le_refl _) hlw').1
          · exact (hxq st.p (le_refl _) hpq').1
        have hy_le : y ≤ b.1 := by
          rcases hb_case with ⟨_, _, hlw', rfl, _⟩ | ⟨_, _, hpq', rfl, _⟩
          · exact (hxw l₁ (by omega) hlw').2
          · exact (hxq p₁ (by omega) hpq').2
        omega
    · have hkeq : k = st.qs.length := by simp [qs'] at hk; omega
      subst hkeq
      simp only [qs', List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
      refine ⟨a.1, b.1, rfl, fun i hi hilen ↦ ⟨le_trans ha_le_b (hb_w i hi hilen),
        hb_w i hi hilen⟩, fun j hj hjlen ↦ ?_⟩
      by_cases hjold : j < st.qs.length
      · rw [List.getElem_append_left hjold]
        exact ⟨le_trans ha_le_b (hb_q j hj hjold), hb_q j hj hjold⟩
      · have hjeq : j = st.qs.length := by simp at hjlen; omega
        subst hjeq
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
        omega
  have hqs_wt' : ∀ (k : ℕ) (hk : k < qs'.length), qs'[k].1 = mergeSum (weightStep^[k] ws) := by
    intro k hk
    by_cases hkold : k < st.qs.length
    · rw [List.getElem_append_left hkold]; exact ih.hqs_wt k hkold
    · have hkeq : k = t := by omega
      subst k
      have hkeq' : t = st.qs.length := ih.hqs_len.symm
      simp only [qs', hkeq', List.getElem_append_right (le_refl _), Nat.sub_self,
        List.getElem_cons_zero]
      rw [← hkeq', hmerge_sum]
  have hheight_pos' : ∀ (k : ℕ) (hk : k < qs'.length), 1 ≤ qs'[k].2 := by
    intro k hk
    by_cases hkold : k < st.qs.length
    · rw [List.getElem_append_left hkold]; exact ih.hheight_pos k hkold
    · have hkeq : k = st.qs.length := by simp [qs'] at hk; omega
      subst hkeq
      simp only [qs', List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
      omega
  have hmax_rec' : ∀ k, k < qs'.length →
      tqRunMax qs' k =
        if (tqRun ws (k + 1)).p = 0 then 1
        else tqRunMax qs' ((tqRun ws (k + 1)).p - 1) + 1 := by
    intro k hk
    by_cases hkold : k < st.qs.length
    · rw [tqRunMax_append_left st.qs _ hkold, ih.hmax_rec k hkold]
      split_ifs with hp0
      · rfl
      · have hpk : (tqRun ws (k + 1)).p < k + 1 :=
          ih.hp_lt_all (k + 1) (by omega) (by rw [← ih.hqs_len]; omega)
        rw [tqRunMax_append_left st.qs _ (by omega)]
    · have hkeq : k = t := by omega
      subst k
      have hp_eq : (tqRun ws (t + 1)).p = p₂ := by rw [hstep_eq]
      rw [hp_eq]
      exact tqStep_max_rec_last rfl ih hp₂
        (ha_case.imp (fun ⟨h1, h2, h3, h4, _⟩ ↦ ⟨h1, h2, h3, h4⟩)
          (fun ⟨h1, h2, h3, h4, _⟩ ↦ ⟨h1, h2, h3, h4⟩))
        (hb_case.imp (fun ⟨h1, h2, h3, h4, _⟩ ↦ ⟨h1, h2, h3, h4⟩)
          (fun ⟨h1, h2, h3, h4, _⟩ ↦ ⟨h1, h2, h3, h4⟩))
  have hpop_lt_unpop' : ∀ (j : ℕ) (hj : j < p₂),
      ∃ (k : ℕ) (hk : k < qs'.length), p₂ ≤ k ∧ (qs'[j]'(by omega)).2 < qs'[k].2 := by
    intro j hj
    have hjold : j < st.qs.length := by omega
    have hnew_gt : ∀ (m : ℕ) (hm : m < st.qs.length), st.p ≤ m → m < p₂ →
        st.qs[m].2 < max a.2 b.2 + 1 := by
      intro m hm hpm hmp2
      rcases ha_case with ⟨_, hp1_eq, _⟩ | ⟨_, hp1_eq, hpq1, rfl, _⟩ <;>
      rcases hb_case with ⟨_, hp2_eq, _⟩ | ⟨_, hp2_eq, hpq2, rfl, _⟩
      · omega
      · have : m = p₁ := by omega
        subst this; omega
      · have : m = st.p := by omega
        subst this; omega
      · have : m = st.p ∨ m = p₁ := by omega
        rcases this with rfl | rfl <;> omega
    by_cases hj0 : j < st.p
    · rcases ih.hpop_lt_unpop j hj0 with ⟨k, hk, hpk, hlt⟩
      by_cases hkp2 : p₂ ≤ k
      · refine ⟨k, by simp [qs']; omega, hkp2, ?_⟩
        rw [List.getElem_append_left hjold, List.getElem_append_left hk]
        exact hlt
      · refine ⟨st.qs.length, by simp [qs'], hp₂, ?_⟩
        rw [List.getElem_append_left hjold]
        simp only [qs', List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
        exact lt_trans hlt (hnew_gt k hk hpk (by omega))
    · refine ⟨st.qs.length, by simp [qs'], hp₂, ?_⟩
      rw [List.getElem_append_left hjold]
      simp only [qs', List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
      exact hnew_gt j hjold (by omega) hj
  have hp_lt_all' : ∀ k, 1 ≤ k → k ≤ t + 1 → (tqRun ws k).p < k := by
    intro k hk1 hkt
    rcases eq_or_lt_of_le hkt with rfl | hlt
    · rw [hstep_eq]; exact hp_lt'
    · exact ih.hp_lt_all k hk1 (by omega)
  have hp_le' : p₂ ≤ t + 1 := by omega
  rw [hstep_eq]
  exact ⟨hl₂, hqs_len', hp_le', fun _ ↦ hp_lt', hlp_eq, hqs_sorted', hrem', hleaf_le',
    hint_lt', hpair_bound', hqs_wt', hheight_pos', hmax_rec', hpop_lt_unpop', hp_lt_all'⟩

private lemma tqRun_inv {ws : List ℕ} (hws : ws.Pairwise (· ≤ ·)) :
    ∀ t, t < ws.length → TQInv ws t (tqRun ws t)
  | 0, _ => by
    refine ⟨Nat.zero_le _, rfl, le_refl 0, fun h ↦ by omega, rfl, List.Pairwise.nil, ?_,
      fun _ h ↦ by simp [tqRun] at h, fun _ h ↦ by simp [tqRun] at h,
      fun _ h ↦ by simp [tqRun] at h, fun _ h ↦ by simp [tqRun] at h,
      fun _ h ↦ by simp [tqRun] at h, fun _ h ↦ by simp [tqRun] at h,
      fun _ h ↦ by simp [tqRun] at h, fun _ h1 h0 ↦ by omega⟩
    simp only [tqRun, Function.iterate_zero, id_eq, List.drop_zero, List.drop_nil, List.map_nil]
    exact mergeSorted_nil_right ws
  | t + 1, ht => tqRun_inv_step hws ht (tqRun_inv hws t (by omega))

/-- Core queue-head coupling: for `u = insertSorted f w` and `v = insertSorted f' w` with
`f' ≤ f`, at every step `t < w.length` we have `|P_u(t) - P_v(t)| ≤ 1`. -/
private lemma tqRun_p_diff_le_one {w : List ℕ} (hw : w.Pairwise (· ≤ ·)) (hw1 : 1 ≤ w.length)
    {f' f : ℕ} (hff : f' ≤ f) {t : ℕ} (ht : t < w.length) :
    let u := insertSorted f w
    let v := insertSorted f' w
    (tqRun v (t + 1)).p ≤ (tqRun u (t + 1)).p + 1 ∧
    (tqRun u (t + 1)).p ≤ (tqRun v (t + 1)).p + 1 := by
  intro u v
  have hu_pw : u.Pairwise (· ≤ ·) := insertSorted_pairwise hw
  have hv_pw : v.Pairwise (· ≤ ·) := insertSorted_pairwise hw
  have hu_len : u.length = w.length + 1 := insertSorted_length f w
  have hv_len : v.length = w.length + 1 := insertSorted_length f' w
  have hiu := tqRun_inv hu_pw (t + 1) (by omega)
  have hiv := tqRun_inv hv_pw (t + 1) (by omega)
  rcases mergeSum_interlace hw hw1 hff with ⟨hsum_vu, hsum_uv⟩
  rcases leaf_interlace hw hff with ⟨hleaf_vu, hleaf_uv⟩
  constructor
  · by_contra hgt
    push Not at hgt
    set P := (tqRun u (t + 1)).p
    set L := (tqRun u (t + 1)).l
    set Pv := (tqRun v (t + 1)).p
    set Lv := (tqRun v (t + 1)).l
    have hPv_ge : P + 2 ≤ Pv := by omega
    have hLv_le : Lv + 2 ≤ L := by have := hiu.hlp; have := hiv.hlp; omega
    have hP_lt_t : P < t + 1 := hiu.hp_lt (by omega)
    have hPv_lt_t : Pv < t + 1 := hiv.hp_lt (by omega)
    have hLv_lt : Lv < v.length := by have := hiu.hl; omega
    have h1 : ((tqRun u (t + 1)).qs[P]'(by rw [hiu.hqs_len]; omega)).1 ≤
        ((tqRun v (t + 1)).qs[P + 1]'(by rw [hiv.hqs_len]; omega)).1 := by
      rw [hiu.hqs_wt P (by rw [hiu.hqs_len]; omega),
        hiv.hqs_wt (P + 1) (by rw [hiv.hqs_len]; omega)]
      exact hsum_uv P (by omega)
    have h2 : ((tqRun v (t + 1)).qs[P + 1]'(by rw [hiv.hqs_len]; omega)).1 ≤
        ((tqRun v (t + 1)).qs[Pv - 1]'(by rw [hiv.hqs_len]; omega)).1 := by
      have := pairwise_le_getElem hiv.hqs_sorted (i := P + 1) (j := Pv - 1) (by omega)
        (by rw [List.length_map, hiv.hqs_len]; omega)
      simpa using this
    have h3 : ((tqRun v (t + 1)).qs[Pv - 1]'(by rw [hiv.hqs_len]; omega)).1 <
        v[Lv]'hLv_lt :=
      hiv.hint_lt (Pv - 1) (by omega) Lv (le_refl _) hLv_lt
    have h4 : v[Lv]'hLv_lt ≤ v[L - 2]'(by have := hiu.hl; omega) :=
      pairwise_le_getElem hv_pw (by omega) (by have := hiu.hl; omega)
    have h5 : v[L - 2]'(by have := hiu.hl; omega) ≤ u[L - 2]'(by have := hiu.hl; omega) :=
      hleaf_vu (L - 2) (by
        have := hiu.hl
        have : v.length = (insertSorted f' w).length := rfl
        omega)
    have h6 : u[L - 2]'(by have := hiu.hl; omega) ≤ u[L - 1]'(by have := hiu.hl; omega) :=
      pairwise_le_getElem hu_pw (by omega) (by have := hiu.hl; omega)
    have h7 : u[L - 1]'(by have := hiu.hl; omega) ≤
        ((tqRun u (t + 1)).qs[P]'(by rw [hiu.hqs_len]; omega)).1 :=
      hiu.hleaf_le (L - 1) (by omega) P (le_refl _) (by rw [hiu.hqs_len]; omega)
    omega
  · by_contra hgt
    push Not at hgt
    set P := (tqRun v (t + 1)).p
    set L := (tqRun v (t + 1)).l
    set Pu := (tqRun u (t + 1)).p
    set Lu := (tqRun u (t + 1)).l
    have hPu_ge : P + 2 ≤ Pu := by omega
    have hLu_le : Lu + 2 ≤ L := by have := hiu.hlp; have := hiv.hlp; omega
    have hP_lt_t : P < t + 1 := hiv.hp_lt (by omega)
    have hPu_lt_t : Pu < t + 1 := hiu.hp_lt (by omega)
    have hLu_lt : Lu < u.length := by have := hiv.hl; omega
    have h1 : ((tqRun v (t + 1)).qs[P]'(by rw [hiv.hqs_len]; omega)).1 ≤
        ((tqRun u (t + 1)).qs[P]'(by rw [hiu.hqs_len]; omega)).1 := by
      rw [hiv.hqs_wt P (by rw [hiv.hqs_len]; omega),
        hiu.hqs_wt P (by rw [hiu.hqs_len]; omega)]
      exact hsum_vu P
    have h2 : ((tqRun u (t + 1)).qs[P]'(by rw [hiu.hqs_len]; omega)).1 ≤
        ((tqRun u (t + 1)).qs[Pu - 1]'(by rw [hiu.hqs_len]; omega)).1 := by
      have := pairwise_le_getElem hiu.hqs_sorted (i := P) (j := Pu - 1) (by omega)
        (by rw [List.length_map, hiu.hqs_len]; omega)
      simpa using this
    have h3 : ((tqRun u (t + 1)).qs[Pu - 1]'(by rw [hiu.hqs_len]; omega)).1 <
        u[Lu]'hLu_lt :=
      hiu.hint_lt (Pu - 1) (by omega) Lu (le_refl _) hLu_lt
    have h4 : u[Lu]'hLu_lt ≤ u[L - 2]'(by have := hiv.hl; omega) :=
      pairwise_le_getElem hu_pw (by omega) (by have := hiv.hl; omega)
    have h5 : u[L - 2]'(by have := hiv.hl; omega) ≤ v[L - 1]'(by have := hiv.hl; omega) := by
      have hL2 : (L - 2) + 1 = L - 1 := by omega
      have := hleaf_uv (L - 2) (by
        have := hiv.hl
        have : v.length = (insertSorted f' w).length := rfl
        omega)
      simpa [hL2] using this
    have h6 : v[L - 1]'(by have := hiv.hl; omega) ≤
        ((tqRun v (t + 1)).qs[P]'(by rw [hiv.hqs_len]; omega)).1 :=
      hiv.hleaf_le (L - 1) (by omega) P (le_refl _) (by rw [hiv.hqs_len]; omega)
    omega

/-! ### Part 2: The 2-Factor Recurrence Lemma and Simulation of `twoQueueLoop` -/

/-- Six-line strong induction: if two monotone running-maximum height sequences `M₁, M₂` satisfy
`Mᵢ(t) = if Pᵢ(t) = 0 then 1 else Mᵢ(Pᵢ(t) - 1) + 1` with `Pᵢ(t) ≤ t` and `P₁(t) ≤ P₂(t) + 1`,
then `M₁(t) ≤ 2 * M₂(t)` for all `t < N`. -/
private lemma two_factor_recurrence {N : ℕ} {P₁ P₂ M₁ M₂ : ℕ → ℕ}
    (hP₁_le : ∀ t < N, P₁ t ≤ t)
    (hP₂_le : ∀ t < N, P₂ t ≤ t)
    (hP₁_le_P₂ : ∀ t < N, P₁ t ≤ P₂ t + 1)
    (hM₁_mono : ∀ i j, i ≤ j → j < N → M₁ i ≤ M₁ j)
    (hM₂_pos : ∀ t < N, 1 ≤ M₂ t)
    (hM₁_rec : ∀ t < N, M₁ t = if P₁ t = 0 then 1 else M₁ (P₁ t - 1) + 1)
    (hM₂_rec : ∀ t < N, M₂ t = if P₂ t = 0 then 1 else M₂ (P₂ t - 1) + 1) :
    ∀ t < N, M₁ t ≤ 2 * M₂ t := by
  have hM₁_step : ∀ s, 1 ≤ s → s < N → M₁ s ≤ M₁ (s - 1) + 1 := by
    intro s hs1 hsN
    rw [hM₁_rec s hsN]
    split_ifs with h0
    · omega
    · have hle : P₁ s - 1 ≤ s - 1 := by have := hP₁_le s hsN; omega
      exact Nat.add_le_add_right (hM₁_mono _ _ hle (by omega)) 1
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    rw [hM₁_rec t ht]
    by_cases h0 : P₁ t = 0
    · simp only [h0, ↓reduceIte]; have := hM₂_pos t ht; omega
    · simp only [h0, ↓reduceIte]
      by_cases h1 : P₁ t = 1
      · rw [h1, Nat.sub_self, hM₁_rec 0 (by omega)]
        have hP0 : P₁ 0 = 0 := Nat.eq_zero_of_le_zero (hP₁_le 0 (by omega))
        simp only [hP0, ↓reduceIte]
        have := hM₂_pos t ht
        omega
      · have hP₂_pos : P₂ t ≠ 0 := by have := hP₁_le_P₂ t ht; omega
        have hP₁_lt : P₁ t - 1 < N := by have := hP₁_le t ht; omega
        have hP₂_lt_t : P₂ t - 1 < t := by have := hP₂_le t ht; omega
        have hstep := hM₁_step (P₁ t - 1) (by omega) hP₁_lt
        have hmono := hM₁_mono (P₁ t - 1 - 1) (P₂ t - 1)
          (by have := hP₁_le_P₂ t ht; omega) (by omega)
        have hih := ih (P₂ t - 1) hP₂_lt_t (by omega)
        have hM₂_eq := hM₂_rec t ht
        simp only [hP₂_pos, ↓reduceIte] at hM₂_eq
        omega

private lemma tqRun_last_height_eq_runMax {ws : List ℕ} (hws : ws.Pairwise (· ≤ ·))
    (h2 : 2 ≤ ws.length) :
    let st := tqRun ws (ws.length - 1)
    (st.qs[ws.length - 2]'(by
      rw [(tqRun_inv hws (ws.length - 1) (by omega)).hqs_len]; omega)).2 =
      tqRunMax st.qs (ws.length - 2) := by
  intro st
  have hinv := tqRun_inv hws (ws.length - 1) (by omega)
  have hlen : st.qs.length = ws.length - 1 := hinv.hqs_len
  have hp_eq : st.p = ws.length - 2 := by
    have h1 : st.l ≤ ws.length := hinv.hl
    have h2' : st.l + st.p = 2 * (ws.length - 1) := hinv.hlp
    have h3 : st.p < ws.length - 1 := hinv.hp_lt (by omega)
    omega
  apply le_antisymm
  · exact tqRunMax_ge_getElem st.qs (le_refl _) (by omega)
  · apply tqRunMax_le_of_forall st.qs (by omega)
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact le_refl _
    · rcases hinv.hpop_lt_unpop j (by dsimp only [st] at hp_eq; omega) with ⟨k, hk, hpk, hlt_h⟩
      have hkeq : k = ws.length - 2 := by dsimp only [st] at hp_eq hlen; omega
      subst hkeq
      exact le_of_lt hlt_h

private def tqFinalHeight (ws : List ℕ) : ℕ :=
  tqRunMax (tqRun ws (ws.length - 1)).qs (ws.length - 2)

private lemma tqRun_final_height_le_two_mul {w : List ℕ} (hw : w.Pairwise (· ≤ ·))
    (hw1 : 1 ≤ w.length) {f' f : ℕ} (hff : f' ≤ f) :
    tqFinalHeight (insertSorted f' w) ≤ 2 * tqFinalHeight (insertSorted f w) ∧
    tqFinalHeight (insertSorted f w) ≤ 2 * tqFinalHeight (insertSorted f' w) := by
  set u := insertSorted f w
  set v := insertSorted f' w
  set su := tqRun u (u.length - 1)
  set sv := tqRun v (v.length - 1)
  have hu_pw : u.Pairwise (· ≤ ·) := insertSorted_pairwise hw
  have hv_pw : v.Pairwise (· ≤ ·) := insertSorted_pairwise hw
  have hu_len : u.length = w.length + 1 := insertSorted_length f w
  have hv_len : v.length = w.length + 1 := insertSorted_length f' w
  have hiu := tqRun_inv hu_pw (u.length - 1) (by omega)
  have hiv := tqRun_inv hv_pw (v.length - 1) (by omega)
  dsimp only [tqFinalHeight]
  set N := w.length
  set Pu : ℕ → ℕ := fun t ↦ (tqRun u (t + 1)).p
  set Pv : ℕ → ℕ := fun t ↦ (tqRun v (t + 1)).p
  set Mu : ℕ → ℕ := fun t ↦ tqRunMax su.qs t
  set Mv : ℕ → ℕ := fun t ↦ tqRunMax sv.qs t
  have hPu_le : ∀ t < N, Pu t ≤ t := fun t ht ↦ by
    have hlt := (tqRun_inv hu_pw (t + 1) (by omega)).hp_lt (by omega)
    dsimp only [Pu]; omega
  have hPv_le : ∀ t < N, Pv t ≤ t := fun t ht ↦ by
    have hlt := (tqRun_inv hv_pw (t + 1) (by omega)).hp_lt (by omega)
    dsimp only [Pv]; omega
  have hMu_pos : ∀ t < N, 1 ≤ Mu t := fun t ht ↦ by
    have h1 := hiu.hheight_pos t (by rw [hiu.hqs_len]; omega)
    exact le_trans h1 (tqRunMax_ge_getElem su.qs (le_refl t) (by rw [hiu.hqs_len]; omega))
  have hMv_pos : ∀ t < N, 1 ≤ Mv t := fun t ht ↦ by
    have h1 := hiv.hheight_pos t (by rw [hiv.hqs_len]; omega)
    exact le_trans h1 (tqRunMax_ge_getElem sv.qs (le_refl t) (by rw [hiv.hqs_len]; omega))
  have hMu_mono : ∀ i j, i ≤ j → j < N → Mu i ≤ Mu j := fun i j hij hj ↦
    tqRunMax_mono su.qs hij (by rw [hiu.hqs_len]; omega)
  have hMv_mono : ∀ i j, i ≤ j → j < N → Mv i ≤ Mv j := fun i j hij hj ↦
    tqRunMax_mono sv.qs hij (by rw [hiv.hqs_len]; omega)
  have hMu_rec : ∀ t < N, Mu t = if Pu t = 0 then 1 else Mu (Pu t - 1) + 1 := fun t ht ↦
    hiu.hmax_rec t (by rw [hiu.hqs_len]; omega)
  have hMv_rec : ∀ t < N, Mv t = if Pv t = 0 then 1 else Mv (Pv t - 1) + 1 := fun t ht ↦
    hiv.hmax_rec t (by rw [hiv.hqs_len]; omega)
  have hPvu : ∀ t < N, Pv t ≤ Pu t + 1 := fun t ht ↦ (tqRun_p_diff_le_one hw hw1 hff ht).1
  have hPuv : ∀ t < N, Pu t ≤ Pv t + 1 := fun t ht ↦ (tqRun_p_diff_le_one hw hw1 hff ht).2
  have hidx_u : u.length - 2 = N - 1 := by omega
  have hidx_v : v.length - 2 = N - 1 := by omega
  rw [hidx_u, hidx_v]
  exact ⟨two_factor_recurrence hPv_le hPu_le hPvu hMv_mono hMu_pos hMv_rec hMu_rec
      (N - 1) (by omega),
    two_factor_recurrence hPu_le hPv_le hPuv hMu_mono hMv_pos hMu_rec hMv_rec
      (N - 1) (by omega)⟩

/-- Helper matching one `popMin` call on `(q₁, q₂)` with one `tqPop` call on `(ws, l, qs, p)`. -/
private lemma popMin_sim_tqPop {α : Type} {ws : List ℕ} {l p : ℕ} {qs : List (ℕ × ℕ)}
    {q₁ : List (WeightedTree α ℕ)} {q₂ : FifoQueue (WeightedTree α ℕ)}
    (hwf : q₂.WF)
    (h1 : q₁.map (fun e ↦ (e.wt, e.tree.maxDepth)) = (ws.drop l).map (·, 0))
    (h2 : q₂.toList.map (fun e ↦ (e.wt, e.tree.maxDepth)) = qs.drop p)
    {a : ℕ × ℕ} {l' p' : ℕ} (hpop : tqPop ws l qs p = some (a, l', p')) :
    ∃ (u : WeightedTree α ℕ) (q₁' : List (WeightedTree α ℕ)) (q₂' : FifoQueue (WeightedTree α ℕ)),
      popMin q₁ q₂ = some (u, q₁', q₂') ∧
      q₂'.WF ∧
      (u.wt, u.tree.maxDepth) = a ∧
      q₁'.map (fun e ↦ (e.wt, e.tree.maxDepth)) = (ws.drop l').map (·, 0) ∧
      q₂'.toList.map (fun e ↦ (e.wt, e.tree.maxDepth)) = qs.drop p' := by
  have hspec := popMin_spec_toList q₁ hwf
  unfold tqPop at hpop
  cases hwl : ws[l]? with
  | none =>
    have hl_ge : ws.length ≤ l := List.getElem?_eq_none_iff.mp hwl
    have hq1_nil : q₁ = [] := by
      have : q₁.map (fun e ↦ (e.wt, e.tree.maxDepth)) = [] := by
        rw [h1, List.drop_eq_nil_of_le hl_ge, List.map_nil]
      exact List.map_eq_nil_iff.mp this
    cases hqp : qs[p]? with
    | none => simp [hwl, hqp] at hpop
    | some q =>
      simp only [hwl, hqp, Option.some.injEq, Prod.mk.injEq] at hpop
      rcases hpop with ⟨rfl, rfl, rfl⟩
      have hp_lt : p < qs.length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at hqp; cases hqp
      have hqp_val : qs[p] = q :=
        Option.some.inj ((List.getElem?_eq_getElem hp_lt).symm.trans hqp)
      have hdq : qs.drop p = q :: qs.drop (p + 1) := by
        rw [← hqp_val]; exact List.drop_eq_getElem_cons hp_lt
      rcases hq2_cons : q₂.toList with _ | ⟨y, ys⟩
      · rw [hq2_cons, List.map_nil, hdq] at h2; cases h2
      · rw [hq2_cons, List.map_cons, hdq, List.cons.injEq] at h2
        rw [hq1_nil, hq2_cons] at hspec
        rcases hspec with ⟨q₂', hpm, hwf', hto'⟩
        rw [hq1_nil]
        exact ⟨y, [], q₂', hpm, hwf', h2.1, by simp [List.drop_eq_nil_of_le hl_ge],
          by rw [hto', h2.2]⟩
  | some w =>
    have hl_lt : l < ws.length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hwl; cases hwl
    have hwl_val : ws[l] = w :=
      Option.some.inj ((List.getElem?_eq_getElem hl_lt).symm.trans hwl)
    have hdw : ws.drop l = w :: ws.drop (l + 1) := by
      rw [← hwl_val]; exact List.drop_eq_getElem_cons hl_lt
    rcases hq1_cons : q₁ with _ | ⟨x, xs⟩
    · rw [hq1_cons, List.map_nil, hdw, List.map_cons] at h1; cases h1
    · rw [hq1_cons, List.map_cons, hdw, List.map_cons, List.cons.injEq] at h1
      cases hqp : qs[p]? with
      | none =>
        have hp_ge : qs.length ≤ p := List.getElem?_eq_none_iff.mp hqp
        have hq2_nil : q₂.toList = [] := by
          have : q₂.toList.map (fun e ↦ (e.wt, e.tree.maxDepth)) = [] := by
            rw [h2, List.drop_eq_nil_of_le hp_ge]
          exact List.map_eq_nil_iff.mp this
        simp only [hwl, hqp, Option.some.injEq, Prod.mk.injEq] at hpop
        rcases hpop with ⟨rfl, rfl, rfl⟩
        rw [hq1_cons, hq2_nil] at hspec
        exact ⟨x, xs, q₂, hspec, hwf, h1.1, h1.2, h2⟩
      | some q =>
        have hp_lt : p < qs.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hqp; cases hqp
        have hqp_val : qs[p] = q :=
          Option.some.inj ((List.getElem?_eq_getElem hp_lt).symm.trans hqp)
        have hdq : qs.drop p = q :: qs.drop (p + 1) := by
          rw [← hqp_val]; exact List.drop_eq_getElem_cons hp_lt
        rcases hq2_cons : q₂.toList with _ | ⟨y, ys⟩
        · rw [hq2_cons, List.map_nil, hdq] at h2; cases h2
        · rw [hq2_cons, List.map_cons, hdq, List.cons.injEq] at h2
          have hxwt : x.wt = w := (Prod.mk.inj h1.1).1
          have hywt : y.wt = q.1 := (Prod.mk.inj h2.1).1
          rw [hq1_cons, hq2_cons] at hspec
          dsimp only at hspec
          simp only [hwl, hqp] at hpop
          by_cases hle : w ≤ q.1
          · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpop
            rcases hpop with ⟨rfl, rfl, rfl⟩
            have hxle : x.wt ≤ y.wt := by omega
            simp only [hxle, ↓reduceIte] at hspec
            exact ⟨x, xs, q₂, hspec, hwf, h1.1, h1.2,
              by rw [hq2_cons, List.map_cons, h2.1, h2.2, ← hdq]⟩
          · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpop
            rcases hpop with ⟨rfl, rfl, rfl⟩
            have hxnle : ¬ x.wt ≤ y.wt := by omega
            simp only [hxnle, ↓reduceIte] at hspec
            rcases hspec with ⟨q₂', hpm, hwf', hto'⟩
            exact ⟨y, x :: xs, q₂', hpm, hwf', h2.1,
              by rw [List.map_cons, h1.1, h1.2, hdw, List.map_cons],
              by rw [hto', h2.2]⟩

/-- Simulation theorem: `twoQueueLoop` from a state matching `tqRun ws t` produces `some T` whose
`T.maxDepth` equals the final height of `tqRun ws (ws.length - 1)`. -/
private lemma twoQueueLoop_sim_tqRun {α : Type} {ws : List ℕ}
    (hws : ws.Pairwise (· ≤ ·)) (h2 : 2 ≤ ws.length) :
    ∀ k t, t + k = ws.length - 1 →
      ∀ (q₁ : List (WeightedTree α ℕ)) (q₂ : FifoQueue (WeightedTree α ℕ)),
        q₂.WF →
        q₁.map (fun e ↦ (e.wt, e.tree.maxDepth)) = (ws.drop (tqRun ws t).l).map (·, 0) →
        q₂.toList.map (fun e ↦ (e.wt, e.tree.maxDepth)) = (tqRun ws t).qs.drop (tqRun ws t).p →
        ∃ T, twoQueueLoop q₁ q₂ = some T ∧
          T.maxDepth = ((tqRun ws (ws.length - 1)).qs[ws.length - 2]'(by
            rw [(tqRun_inv hws (ws.length - 1) (by omega)).hqs_len]; omega)).2
  | 0, t, htk, q₁, q₂, hwf, h1, h2' => by
    have ht_eq : t = ws.length - 1 := by omega
    subst ht_eq
    have hinv := tqRun_inv hws (ws.length - 1) (by omega)
    have hl_eq : (tqRun ws (ws.length - 1)).l = ws.length := by
      have := hinv.hl; have := hinv.hlp; have := hinv.hp_lt (by omega); omega
    have hp_eq : (tqRun ws (ws.length - 1)).p = ws.length - 2 := by
      have := hinv.hlp; omega
    have hq1_nil : q₁ = [] := by
      have : q₁.map (fun e ↦ (e.wt, e.tree.maxDepth)) = [] := by
        rw [h1, hl_eq, List.drop_length, List.map_nil]
      exact List.map_eq_nil_iff.mp this
    have hqs_drop : (tqRun ws (ws.length - 1)).qs.drop (ws.length - 2) =
        [(tqRun ws (ws.length - 1)).qs[ws.length - 2]'(by rw [hinv.hqs_len]; omega)] := by
      rw [List.drop_eq_getElem_cons (by rw [hinv.hqs_len]; omega),
        List.drop_eq_nil_of_le (by rw [hinv.hqs_len]; omega)]
    rcases hq2_cons : q₂.toList with _ | ⟨u, us⟩
    · rw [hq2_cons, List.map_nil, hp_eq, hqs_drop] at h2'; cases h2'
    · rw [hq2_cons, List.map_cons, hp_eq, hqs_drop, List.cons.injEq] at h2'
      have hus_nil : us = [] := List.map_eq_nil_iff.mp h2'.2
      subst hus_nil
      have hspec1 := popMin_spec_toList q₁ hwf
      rw [hq1_nil, hq2_cons] at hspec1
      rcases hspec1 with ⟨q₂', hpm1, hwf', hto'⟩
      have hspec2 := popMin_spec_toList ([] : List (WeightedTree α ℕ)) hwf'
      rw [hto'] at hspec2
      dsimp only at hspec2
      refine ⟨u.tree, ?_, (Prod.mk.inj h2'.1).2⟩
      rw [hq1_nil, twoQueueLoop_step, hpm1]
      dsimp only
      rw [hspec2]
  | k + 1, t, htk, q₁, q₂, hwf, h1, h2' => by
    have hinv := tqRun_inv hws t (by omega)
    set st := tqRun ws t
    have hrem_sum_len : (ws.length - st.l) + (st.qs.length - st.p) = ws.length - t := by
      have hm := (mergeSorted_perm (ws.drop st.l) ((st.qs.drop st.p).map Prod.fst)).length_eq
      rw [hinv.hrem, weightStep_iter_length t (by omega)] at hm
      simp only [List.length_append, List.length_drop, List.length_map] at hm
      omega
    rcases tqPop_spec hws hinv.hqs_sorted hinv.hl (p := st.p)
        (by rw [hinv.hqs_len]; exact hinv.hp) (by omega) with
        ⟨a, l₁, p₁, hpop1, hl₁, hp₁, hlp₁, _, _, _, _⟩
    rcases tqPop_spec hws hinv.hqs_sorted hl₁ hp₁
        (by have := hinv.hlp; have := hinv.hqs_len; omega) with
        ⟨b, l₂, p₂, hpop2, _, hp₂, _, _, _, _, _⟩
    rcases popMin_sim_tqPop hwf h1 h2' hpop1 with ⟨u, q₁', q₂', hpm1, hwf1, hu_eq, h1', h2''⟩
    rcases popMin_sim_tqPop hwf1 h1' h2'' hpop2 with ⟨v, q₁'', q₂'', hpm2, hwf2, hv_eq, h1'', h2'''⟩
    have hstep_eq : tqRun ws (t + 1) = ⟨l₂, p₂, st.qs ++ [(a.1 + b.1, max a.2 b.2 + 1)]⟩ := by
      rw [tqRun_succ]
      change tqStep ws st = _
      dsimp only [tqStep]
      rw [hpop1]
      dsimp only
      rw [hpop2]
    have hq2_enq_map :
        (q₂''.enqueue ⟨.branch u.tree v.tree, u.wt + v.wt⟩).toList.map
          (fun e ↦ (e.wt, e.tree.maxDepth)) =
        (tqRun ws (t + 1)).qs.drop (tqRun ws (t + 1)).p := by
      rw [FifoQueue.toList_enqueue, List.map_append, List.map_singleton, h2''', hstep_eq]
      dsimp only
      rw [List.drop_append_of_le_length hp₂]
      have hwt : u.wt + v.wt = a.1 + b.1 := by
        have h1u : u.wt = a.1 := (Prod.mk.inj hu_eq).1
        have h1v : v.wt = b.1 := (Prod.mk.inj hv_eq).1
        omega
      have hdep : (CodeTree.branch u.tree v.tree).maxDepth = max a.2 b.2 + 1 := by
        simp only [CodeTree.maxDepth]
        have h2u : u.tree.maxDepth = a.2 := (Prod.mk.inj hu_eq).2
        have h2v : v.tree.maxDepth = b.2 := (Prod.mk.inj hv_eq).2
        omega
      rw [hwt, hdep]
    have hrec := twoQueueLoop_sim_tqRun hws h2 k (t + 1) (by omega) q₁''
      (q₂''.enqueue ⟨.branch u.tree v.tree, u.wt + v.wt⟩) (FifoQueue.wf_enqueue _ _)
      (by rw [hstep_eq]; exact h1'') hq2_enq_map
    rcases hrec with ⟨T, hloop, hdep⟩
    refine ⟨T, ?_, hdep⟩
    rw [twoQueueLoop_step, hpm1]
    dsimp only
    rw [hpm2]
    exact hloop

/-- Connects `huffmanMaxDepth f syms` to the final height of `tqRun ws (ws.length - 1)` for any
sorted permutation `ws` of `syms.map f`. -/
private lemma huffmanMaxDepth_eq_tqFinalHeight {α : Type} (f : α → ℕ) {syms : List α}
    (h2 : 2 ≤ syms.length) {ws : List ℕ} (hws_pw : ws.Pairwise (· ≤ ·))
    (hws_perm : ws.Perm (syms.map f)) :
    huffmanMaxDepth f syms = tqFinalHeight ws := by
  let sorted := syms.mergeSort fun a b ↦ decide (f a ≤ f b)
  have hsorted_perm : sorted.Perm syms := List.mergeSort_perm syms _
  have hsorted_pw : sorted.Pairwise (fun a b ↦ f a ≤ f b) := by
    simpa [decide_eq_true_eq] using
      List.pairwise_mergeSort (le := fun a b ↦ decide (f a ≤ f b)) (by grind) (by grind) syms
  have hmap_pw : (sorted.map f).Pairwise (· ≤ ·) := List.pairwise_map.mpr hsorted_pw
  have hmap_eq : sorted.map f = ws :=
    eq_of_perm_of_pairwise ((hsorted_perm.map f).trans hws_perm.symm) hmap_pw hws_pw
  have hws_len : ws.length = syms.length := by simpa using hws_perm.length_eq
  have h1 : (sorted.map fun a ↦ (⟨.leaf a, f a⟩ : WeightedTree α ℕ)).map
      (fun e ↦ (e.wt, e.tree.maxDepth)) = (ws.drop (tqRun ws 0).l).map (·, 0) := by
    simp only [tqRun, Function.iterate_zero, id_eq, List.drop_zero, List.map_map, ← hmap_eq]
    rfl
  have h2' : (FifoQueue.empty : FifoQueue (WeightedTree α ℕ)).toList.map
      (fun e ↦ (e.wt, e.tree.maxDepth)) = (tqRun ws 0).qs.drop (tqRun ws 0).p := by
    simp [tqRun, FifoQueue.toList_empty]
  rcases twoQueueLoop_sim_tqRun hws_pw (by omega) (ws.length - 1) 0 (by omega)
      (sorted.map fun a ↦ ⟨.leaf a, f a⟩) FifoQueue.empty FifoQueue.wf_empty h1 h2' with
    ⟨T, hloop, hdep⟩
  have hhuf : huffman f syms = some T := by
    simpa [huffman, huffmanFromSorted, sorted] using hloop
  rw [huffmanMaxDepth_eq_of_huffman hhuf, hdep, tqRun_last_height_eq_runMax hws_pw (by omega)]
  rfl

private lemma perm_map_update_erase {α : Type} [DecidableEq α] (f : α → ℕ)
    {syms : List α} (hnodup : syms.Nodup) {v₀ : α} (hv₀ : v₀ ∈ syms) (x : ℕ) :
    (syms.map (Function.update f v₀ x)).Perm (x :: (syms.erase v₀).map f) := by
  have hperm : syms.Perm (v₀ :: syms.erase v₀) := List.perm_cons_erase hv₀
  have hmap_erase : (syms.erase v₀).map (Function.update f v₀ x) = (syms.erase v₀).map f := by
    refine List.map_congr_left fun a ha ↦ ?_
    have hne : a ≠ v₀ := fun h ↦ by
      subst h
      exact (List.nodup_cons.mp (hperm.nodup_iff.mp hnodup)).1 ha
    exact Function.update_of_ne hne x f
  have h1 := hperm.map (Function.update f v₀ x)
  simpa [hmap_erase] using h1

/-! ### Part 3: Main Public Depth and Codebook Theorems -/

/-- **Symmetric Factor-2 Maximum-Depth Bound (Two-Queue Huffman)**: updating a single symbol `v₀`
from frequency `f v₀` to `f'₀ ≤ f v₀` changes the maximum codeword length of `huffman` by at most
a factor of `2` in both directions: `l'_max ≤ 2 * l_max` and `l_max ≤ 2 * l'_max`. -/
theorem huffmanMaxDepth_factor_two {α : Type} [DecidableEq α] (f : α → ℕ) {syms : List α}
    (hnodup : syms.Nodup) (h2 : 2 ≤ syms.length) {v₀ : α} (hv₀ : v₀ ∈ syms)
    {f'₀ : ℕ} (hle : f'₀ ≤ f v₀) :
    huffmanMaxDepth (Function.update f v₀ f'₀) syms ≤ 2 * huffmanMaxDepth f syms ∧
    huffmanMaxDepth f syms ≤ 2 * huffmanMaxDepth (Function.update f v₀ f'₀) syms := by
  let rest := (syms.erase v₀).map f
  let w := rest.mergeSort (· ≤ ·)
  have hw_pw : w.Pairwise (· ≤ ·) := by
    simpa [decide_eq_true_eq] using
      List.pairwise_mergeSort (le := fun a b : ℕ ↦ decide (a ≤ b)) (by grind) (by grind) rest
  have hw_perm : w.Perm rest := List.mergeSort_perm rest _
  have hw_len : w.length = syms.length - 1 := by
    rw [hw_perm.length_eq, List.length_map, List.length_erase_of_mem hv₀]
  have hu_perm : (insertSorted (f v₀) w).Perm (syms.map f) := by
    have hf_perm : (syms.map f).Perm (f v₀ :: rest) := by
      simpa [Function.update_eq_self] using perm_map_update_erase f hnodup hv₀ (f v₀)
    exact (insertSorted_perm (f v₀) w).trans ((hw_perm.cons (f v₀)).trans hf_perm.symm)
  have hv_perm : (insertSorted f'₀ w).Perm (syms.map (Function.update f v₀ f'₀)) :=
    (insertSorted_perm f'₀ w).trans
      ((hw_perm.cons f'₀).trans (perm_map_update_erase f hnodup hv₀ f'₀).symm)
  rw [huffmanMaxDepth_eq_tqFinalHeight f h2 (insertSorted_pairwise hw_pw) hu_perm,
    huffmanMaxDepth_eq_tqFinalHeight (Function.update f v₀ f'₀) h2
      (insertSorted_pairwise hw_pw) hv_perm]
  exact tqRun_final_height_le_two_mul hw_pw (by omega) hle

/-- **Codebook Difference Upper Bound for Filtered CSF** (`main.tex:320`):
`D_{e'} - D_e ≤ n` whenever `f'₀ ≤ f v₀` on `n ≥ 2` distinct symbols. -/
theorem codebookCost_update_sub_le {α : Type} [DecidableEq α] (f : α → ℕ) {syms : List α}
    (hnodup : syms.Nodup) (h2 : 2 ≤ syms.length) {v₀ : α} (hv₀ : v₀ ∈ syms)
    {f'₀ : ℕ} (hle : f'₀ ≤ f v₀) :
    codebookCost syms.length (huffmanMaxDepth (Function.update f v₀ f'₀) syms) -
      codebookCost syms.length (huffmanMaxDepth f syms) ≤ (syms.length : ℝ) :=
  codebookCost_sub_le_of_le_two_mul syms.length
    (huffmanMaxDepth_factor_two f hnodup h2 hv₀ hle).1

/-- **Codebook Difference Lower Bound for Filtered CSF** (`main.tex:375`):
`D_e - D_{e'} ≤ n` whenever `f'₀ ≤ f v₀` on `n ≥ 2` distinct symbols. -/
theorem codebookCost_sub_update_le {α : Type} [DecidableEq α] (f : α → ℕ) {syms : List α}
    (hnodup : syms.Nodup) (h2 : 2 ≤ syms.length) {v₀ : α} (hv₀ : v₀ ∈ syms)
    {f'₀ : ℕ} (hle : f'₀ ≤ f v₀) :
    codebookCost syms.length (huffmanMaxDepth f syms) -
      codebookCost syms.length (huffmanMaxDepth (Function.update f v₀ f'₀) syms) ≤
      (syms.length : ℝ) :=
  codebookCost_sub_le_of_le_two_mul syms.length
    (huffmanMaxDepth_factor_two f hnodup h2 hv₀ hle).2

/-- **Formalization-Note Counterexample (`main.tex:375`)**: the intermediate claim in the proof of
Theorem 4.4 that replacing the majority frequency `f₀` with `f'₀ ≤ f₀` decreases the Huffman tree
maximum depth by at most `1` does not hold in general. On the 6-symbol distribution
`f = [100, 49, 30, 18, 11, 10]` (strictly decreasing, unique optimal Huffman tree), reducing
`f 0 = 100` to `f'₀ = 14` reduces the maximum depth from `5` to `3` (a drop of `2 > 1`). -/
theorem huffman_depth_drop_gt_one_witness :
    let f : Fin 6 → ℕ := ![100, 49, 30, 18, 11, 10]
    let syms : List (Fin 6) := List.finRange 6
    (∀ i : Fin 6, f i ≤ f 0) ∧ 14 ≤ f 0 ∧
      huffmanMaxDepth f syms = 5 ∧
      huffmanMaxDepth (Function.update f 0 14) syms = 3 ∧
      huffmanMaxDepth (Function.update f 0 14) syms + 1 < huffmanMaxDepth f syms := by
  intro f syms
  have hmap₁ : syms.map f = [100, 49, 30, 18, 11, 10] := by decide
  have hmap₂ : syms.map (Function.update f 0 14) = [14, 49, 30, 18, 11, 10] := by decide
  have hperm₁ : ([10, 11, 18, 30, 49, 100] : List ℕ).Perm (syms.map f) := by
    rw [hmap₁]
    exact List.reverse_perm [100, 49, 30, 18, 11, 10]
  have hperm₂ : ([10, 11, 14, 18, 30, 49] : List ℕ).Perm
      (syms.map (Function.update f 0 14)) := by
    rw [hmap₂]
    have hrev : ([10, 11, 18, 30, 49] : List ℕ).Perm [49, 30, 18, 11, 10] :=
      List.reverse_perm [49, 30, 18, 11, 10]
    have hmid : ([10, 11] ++ 14 :: [18, 30, 49] : List ℕ).Perm
        (14 :: ([10, 11] ++ [18, 30, 49])) := List.perm_middle
    exact hmid.trans (hrev.cons 14)
  have htq₁ : tqFinalHeight [10, 11, 18, 30, 49, 100] = 5 := by decide
  have htq₂ : tqFinalHeight [10, 11, 14, 18, 30, 49] = 3 := by decide
  have hd₁ : huffmanMaxDepth f syms = 5 := by
    rw [huffmanMaxDepth_eq_tqFinalHeight f (by decide) (by decide) hperm₁]
    exact htq₁
  have hd₂ : huffmanMaxDepth (Function.update f 0 14) syms = 3 := by
    rw [huffmanMaxDepth_eq_tqFinalHeight (Function.update f 0 14) (by decide) (by decide) hperm₂]
    exact htq₂
  exact ⟨by decide, by decide, hd₁, hd₂, by omega⟩

end Papers.arxiv_2603_24882
