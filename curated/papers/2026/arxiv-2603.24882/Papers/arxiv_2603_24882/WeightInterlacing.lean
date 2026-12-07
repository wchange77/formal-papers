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

public import Mathlib.Logic.Function.Iterate

import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Sorted Weight-Step Interlacing for Huffman Merge Sequences

Helper module proving weight-queue interlacing under a single-entry frequency decrease `f' ≤ f`:
for a sorted list `w` of remaining weights, letting `u = insertSorted f w` and
`v = insertSorted f' w`, repeated two-smallest Huffman merges (`weightStep`) satisfy
* `mergeSum (weightStep^[t] v) ≤ mergeSum (weightStep^[t] u)` for all `t`, and
* `mergeSum (weightStep^[t] u) ≤ mergeSum (weightStep^[t + 1] v)` for all `t + 1 < w.length`,

together with leaf interlacing `v[i] ≤ u[i] ≤ v[i + 1]`. These inequalities drive the two-queue
head-coupling proof in `Papers.arxiv_2603_24882.HuffmanDepth`.
-/

public section

namespace Papers.arxiv_2603_24882

/-- Inserts `x` into a sorted list of natural numbers preserving nondecreasing order. -/
def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

/-- One Huffman merge step on a sorted list of weights: replace the two smallest entries by their
sum, re-inserted in sorted order. -/
def weightStep : List ℕ → List ℕ
  | a :: b :: rest => insertSorted (a + b) rest
  | l => l

/-- The sum of the two smallest entries of a weight list (or `0` if fewer than two entries). -/
def mergeSum : List ℕ → ℕ
  | a :: b :: _ => a + b
  | _ => 0

theorem weightStep_cons_cons (a b : ℕ) (rest : List ℕ) :
    weightStep (a :: b :: rest) = insertSorted (a + b) rest := by rfl

theorem mergeSum_cons_cons (a b : ℕ) (rest : List ℕ) :
    mergeSum (a :: b :: rest) = a + b := by rfl

private lemma forall₂_refl {l : List ℕ} : List.Forall₂ (· ≤ ·) l l := by
  induction l with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (le_refl _) ih

private lemma forall₂_trans {l₁ l₂ l₃ : List ℕ}
    (h₁ : List.Forall₂ (· ≤ ·) l₁ l₂) (h₂ : List.Forall₂ (· ≤ ·) l₂ l₃) :
    List.Forall₂ (· ≤ ·) l₁ l₃ := by
  induction h₁ generalizing l₃ with
  | nil => cases h₂; exact .nil
  | cons hab _ ih =>
    cases h₂ with
    | cons hbc hrest => exact .cons (le_trans hab hbc) (ih hrest)

private lemma forall₂_getElem {l₁ l₂ : List ℕ} (h : List.Forall₂ (· ≤ ·) l₁ l₂) :
    ∀ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length), l₁[i] ≤ l₂[i] := by
  induction h with
  | nil => intro i h₁; simp at h₁
  | cons hab _ ih =>
    intro i h₁ h₂
    cases i with
    | zero => exact hab
    | succ i' => exact ih i' (by simpa using h₁) (by simpa using h₂)

theorem insertSorted_perm (x : ℕ) (l : List ℕ) : (insertSorted x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [insertSorted]
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

theorem insertSorted_length (x : ℕ) (l : List ℕ) :
    (insertSorted x l).length = l.length + 1 := by
  simpa using (insertSorted_perm x l).length_eq

theorem insertSorted_pairwise {x : ℕ} {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    (insertSorted x l).Pairwise (· ≤ ·) := by
  induction hl with
  | nil => simp [insertSorted]
  | @cons y ys hy hys ih =>
    simp only [insertSorted]
    split_ifs with hxy
    · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hy, hys⟩⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact hxy
      · exact le_trans hxy (hy z hzs)
    · refine List.pairwise_cons.mpr ⟨?_, ih⟩
      intro z hz
      have hmem := (insertSorted_perm x ys).subset hz
      rcases List.mem_cons.mp hmem with rfl | hzs
      · omega
      · exact hy z hzs

private lemma forall₂_insertSorted_right {a b x : ℕ} {as bs : List ℕ}
    (h : List.Forall₂ (· ≤ ·) (a :: as) (b :: bs))
    (ha : (a :: as).Pairwise (· ≤ ·)) (hbx : b ≤ x) :
    List.Forall₂ (· ≤ ·) (a :: as) (insertSorted x bs) := by
  induction bs generalizing a b as with
  | nil =>
    cases h with
    | cons hab hnil =>
      cases hnil
      exact List.Forall₂.cons (le_trans hab hbx) List.Forall₂.nil
  | cons b' bs' ih =>
    cases h with
    | cons hab htail =>
      cases htail with
      | cons ha'b' hrest =>
        rename_i a' as'
        simp only [insertSorted]
        split_ifs with hxb'
        · exact List.Forall₂.cons (le_trans hab hbx) (List.Forall₂.cons ha'b' hrest)
        · have ha_le_a' : a ≤ a' := (List.pairwise_cons.mp ha).1 a' List.mem_cons_self
          have ha'_pw : (a' :: as').Pairwise (· ≤ ·) := (List.pairwise_cons.mp ha).2
          exact List.Forall₂.cons (le_trans ha_le_a' ha'b')
            (ih (List.Forall₂.cons ha'b' hrest) ha'_pw (by omega))

private lemma forall₂_insertSorted_left {a b x : ℕ} {as bs : List ℕ}
    (h : List.Forall₂ (· ≤ ·) (a :: as) (b :: bs))
    (hb : (b :: bs).Pairwise (· ≤ ·)) (hxb : x ≤ b) :
    List.Forall₂ (· ≤ ·) (insertSorted x as) (b :: bs) := by
  induction as generalizing a b bs with
  | nil =>
    cases h with
    | cons _ hnil =>
      cases hnil
      exact List.Forall₂.cons hxb List.Forall₂.nil
  | cons a' as' ih =>
    cases h with
    | cons _ htail =>
      cases htail with
      | cons ha'b' hrest =>
        rename_i b' bs'
        simp only [insertSorted]
        split_ifs with hxa'
        · exact List.Forall₂.cons hxb (List.Forall₂.cons ha'b' hrest)
        · have hb_le_b' : b ≤ b' := (List.pairwise_cons.mp hb).1 b' List.mem_cons_self
          have hb'_pw : (b' :: bs').Pairwise (· ≤ ·) := (List.pairwise_cons.mp hb).2
          exact List.Forall₂.cons (by omega)
            (ih (List.Forall₂.cons ha'b' hrest) hb'_pw (le_trans hxb hb_le_b'))

private lemma insertSorted_pointwise_le {l₁ l₂ : List ℕ} {x₁ x₂ : ℕ}
    (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·))
    (hle : List.Forall₂ (· ≤ ·) l₁ l₂) (hx : x₁ ≤ x₂) :
    List.Forall₂ (· ≤ ·) (insertSorted x₁ l₁) (insertSorted x₂ l₂) := by
  induction hle with
  | nil => exact List.Forall₂.cons hx List.Forall₂.nil
  | @cons a b as bs hab hrest ih =>
    simp only [insertSorted]
    split_ifs with h1 h2 h2
    · exact List.Forall₂.cons hx (List.Forall₂.cons hab hrest)
    · exact List.Forall₂.cons (le_trans h1 hab)
        (forall₂_insertSorted_right (List.Forall₂.cons hab hrest) h₁ (by omega))
    · exact List.Forall₂.cons (by omega)
        (forall₂_insertSorted_left (List.Forall₂.cons hab hrest) h₂ (le_trans hx h2))
    · exact List.Forall₂.cons hab (ih (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2)

private lemma weightStep_pairwise {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    (weightStep l).Pairwise (· ≤ ·) := by
  cases l with
  | nil => exact hl
  | cons a rest =>
    cases rest with
    | nil => exact hl
    | cons b tail =>
      exact insertSorted_pairwise (List.pairwise_cons.mp (List.pairwise_cons.mp hl).2).2

private lemma weightStep_length {l : List ℕ} (hl : 2 ≤ l.length) :
    (weightStep l).length = l.length - 1 := by
  rcases l with _ | ⟨a, _ | ⟨b, tail⟩⟩
  · simp at hl
  · simp at hl
  · simp [weightStep, insertSorted_length]

theorem weightStep_iter_length (t : ℕ) {l : List ℕ} (ht : t < l.length) :
    (weightStep^[t] l).length = l.length - t := by
  induction t generalizing l with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    have h2 : 2 ≤ l.length := by omega
    have hlen : (weightStep l).length = l.length - 1 := weightStep_length h2
    rw [ih (by omega), hlen]
    omega

private lemma weightStep_pointwise_le {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·))
    (hle : List.Forall₂ (· ≤ ·) l₁ l₂) :
    List.Forall₂ (· ≤ ·) (weightStep l₁) (weightStep l₂) := by
  cases hle with
  | nil => exact List.Forall₂.nil
  | cons ha htail =>
    cases htail with
    | nil => exact List.Forall₂.cons ha List.Forall₂.nil
    | cons hb hrest =>
      exact insertSorted_pointwise_le
        (List.pairwise_cons.mp (List.pairwise_cons.mp h₁).2).2
        (List.pairwise_cons.mp (List.pairwise_cons.mp h₂).2).2
        hrest (Nat.add_le_add ha hb)

private lemma weightStep_iter_pointwise_le (t : ℕ) {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·))
    (hle : List.Forall₂ (· ≤ ·) l₁ l₂) :
    List.Forall₂ (· ≤ ·) (weightStep^[t] l₁) (weightStep^[t] l₂) := by
  induction t generalizing l₁ l₂ with
  | zero => exact hle
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (weightStep_pairwise h₁) (weightStep_pairwise h₂)
      (weightStep_pointwise_le h₁ h₂ hle)

private lemma mergeSum_le_of_forall₂ {l₁ l₂ : List ℕ} (h : List.Forall₂ (· ≤ ·) l₁ l₂) :
    mergeSum l₁ ≤ mergeSum l₂ := by
  cases h with
  | nil => exact le_refl 0
  | cons ha htail =>
    cases htail with
    | nil => exact le_refl 0
    | cons hb _ => exact Nat.add_le_add ha hb

private lemma insertSorted_take_pointwise_le {x : ℕ} {l : List ℕ}
    (hl : l.Pairwise (· ≤ ·)) {m : ℕ} (hm : m < l.length) :
    List.Forall₂ (· ≤ ·) ((insertSorted x l).take (m + 1)) (insertSorted x (l.take m)) := by
  induction l generalizing m with
  | nil => simp at hm
  | cons a rest ih =>
    cases m with
    | zero =>
      simp only [List.take_zero]
      rw [insertSorted, insertSorted]
      split_ifs with hxa
      · exact List.Forall₂.cons (le_refl x) List.Forall₂.nil
      · exact List.Forall₂.cons (by omega) List.Forall₂.nil
    | succ m' =>
      simp only [List.take_succ_cons]
      by_cases hxa : x ≤ a
      · have hlhs : insertSorted x (a :: rest) = x :: a :: rest := by simp [insertSorted, hxa]
        have hrhs : insertSorted x (a :: rest.take m') = x :: a :: rest.take m' := by
          simp [insertSorted, hxa]
        rw [hlhs, hrhs]
        simp only [List.take_succ_cons]
        exact forall₂_refl
      · have hlhs : insertSorted x (a :: rest) = a :: insertSorted x rest := by
          simp [insertSorted, hxa]
        have hrhs : insertSorted x (a :: rest.take m') = a :: insertSorted x (rest.take m') := by
          simp [insertSorted, hxa]
        rw [hlhs, hrhs]
        simp only [List.take_succ_cons]
        exact List.Forall₂.cons (le_refl a) (ih (List.pairwise_cons.mp hl).2 (by simpa using hm))

private lemma forall₂_take_tail_of_pairwise {a : ℕ} {as : List ℕ}
    (h : (a :: as).Pairwise (· ≤ ·)) :
    List.Forall₂ (· ≤ ·) ((a :: as).take as.length) as := by
  induction as generalizing a with
  | nil => exact List.Forall₂.nil
  | cons b bs ih =>
    have hab : a ≤ b := (List.pairwise_cons.mp h).1 b List.mem_cons_self
    exact List.Forall₂.cons hab (ih (List.pairwise_cons.mp h).2)

private lemma forall₂_take_insertSorted {x : ℕ} {w : List ℕ} (hw : w.Pairwise (· ≤ ·)) :
    List.Forall₂ (· ≤ ·) ((insertSorted x w).take w.length) w := by
  induction hw with
  | nil => simp [insertSorted]
  | @cons a as ha has ih =>
    simp only [List.length_cons]
    by_cases hxa : x ≤ a
    · have hlhs : insertSorted x (a :: as) = x :: a :: as := by simp [insertSorted, hxa]
      rw [hlhs, List.take_succ_cons]
      exact List.Forall₂.cons hxa (forall₂_take_tail_of_pairwise (List.pairwise_cons.mpr ⟨ha, has⟩))
    · have hlhs : insertSorted x (a :: as) = a :: insertSorted x as := by simp [insertSorted, hxa]
      rw [hlhs, List.take_succ_cons]
      exact List.Forall₂.cons (le_refl a) ih

private lemma forall₂_insertSorted_tail_of_le {x : ℕ} {w : List ℕ} (hw : w.Pairwise (· ≤ ·)) :
    List.Forall₂ (· ≤ ·) w ((insertSorted x w).tail) := by
  induction hw with
  | nil => simp [insertSorted]
  | @cons a as ha has ih =>
    by_cases hxa : x ≤ a
    · have hlhs : insertSorted x (a :: as) = x :: a :: as := by simp [insertSorted, hxa]
      rw [hlhs, List.tail_cons]
      exact forall₂_refl
    · have hlhs : insertSorted x (a :: as) = a :: insertSorted x as := by simp [insertSorted, hxa]
      rw [hlhs, List.tail_cons]
      cases as with
      | nil =>
        simp only [insertSorted]
        exact List.Forall₂.cons (by omega) List.Forall₂.nil
      | cons b bs =>
        have hba : a ≤ b := ha b List.mem_cons_self
        by_cases hxb : x ≤ b
        · have hlhs' : insertSorted x (b :: bs) = x :: b :: bs := by simp [insertSorted, hxb]
          rw [hlhs']
          exact List.Forall₂.cons (by omega) forall₂_refl
        · have hlhs' : insertSorted x (b :: bs) = b :: insertSorted x bs := by
            simp [insertSorted, hxb]
          rw [hlhs']
          exact List.Forall₂.cons hba (by simpa [hlhs'] using ih)

private lemma weightStep_prefix_le {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·))
    (hlen : l₁.length = l₂.length + 1) (h2 : 2 ≤ l₂.length)
    (hpre : List.Forall₂ (· ≤ ·) (l₁.take l₂.length) l₂) :
    List.Forall₂ (· ≤ ·) ((weightStep l₁).take (weightStep l₂).length) (weightStep l₂) := by
  rcases l₂ with _ | ⟨a₂, _ | ⟨b₂, rest₂⟩⟩
  · simp at h2
  · simp at h2
  · rcases l₁ with _ | ⟨a₁, _ | ⟨b₁, rest₁⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.length_cons, List.take_succ_cons] at hpre hlen
      cases hpre with
      | cons ha hpre' =>
        cases hpre' with
        | cons hb hrest =>
          have hr1_pw : rest₁.Pairwise (· ≤ ·) :=
            (List.pairwise_cons.mp (List.pairwise_cons.mp h₁).2).2
          have hr2_pw : rest₂.Pairwise (· ≤ ·) :=
            (List.pairwise_cons.mp (List.pairwise_cons.mp h₂).2).2
          have hr1_len : rest₂.length < rest₁.length := by omega
          have hstep1 := insertSorted_take_pointwise_le (x := a₁ + b₁) hr1_pw hr1_len
          have hstep2 := insertSorted_pointwise_le
            hr1_pw.take hr2_pw hrest (Nat.add_le_add ha hb)
          simpa [weightStep, insertSorted_length] using forall₂_trans hstep1 hstep2

private lemma weightStep_iter_prefix_le (t : ℕ) {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·))
    (hlen : l₁.length = l₂.length + 1) (ht : t < l₂.length)
    (hpre : List.Forall₂ (· ≤ ·) (l₁.take l₂.length) l₂) :
    List.Forall₂ (· ≤ ·) ((weightStep^[t] l₁).take (weightStep^[t] l₂).length)
      (weightStep^[t] l₂) := by
  induction t generalizing l₁ l₂ with
  | zero => exact hpre
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h2 : 2 ≤ l₂.length := by omega
    have h2' : 2 ≤ l₁.length := by omega
    have hlen' : (weightStep l₁).length = (weightStep l₂).length + 1 := by
      rw [weightStep_length h2', weightStep_length h2]; omega
    exact ih (weightStep_pairwise h₁) (weightStep_pairwise h₂) hlen'
      (by rw [weightStep_length h2]; omega) (weightStep_prefix_le h₁ h₂ hlen h2 hpre)

private lemma forall₂_self_weightStep_insertSorted {x : ℕ} {w : List ℕ}
    (hw : w.Pairwise (· ≤ ·)) (h1 : 1 ≤ w.length) :
    List.Forall₂ (· ≤ ·) w (weightStep (insertSorted x w)) := by
  rcases w with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at h1
  · by_cases hxa : x ≤ a
    · have h : insertSorted x [a] = [x, a] := by simp [insertSorted, hxa]
      rw [h, weightStep, insertSorted]
      exact List.Forall₂.cons (by omega) List.Forall₂.nil
    · have h : insertSorted x [a] = [a, x] := by simp [insertSorted, hxa]
      rw [h, weightStep, insertSorted]
      exact List.Forall₂.cons (by omega) List.Forall₂.nil
  · by_cases hxa : x ≤ a
    · have h : insertSorted x (a :: b :: rest) = x :: a :: b :: rest := by
        simp [insertSorted, hxa]
      rw [h, weightStep]
      exact forall₂_insertSorted_right forall₂_refl hw (by omega)
    · by_cases hxb : x ≤ b
      · have h : insertSorted x (a :: b :: rest) = a :: x :: b :: rest := by
          simp [insertSorted, hxa, hxb]
        rw [h, weightStep]
        exact forall₂_insertSorted_right forall₂_refl hw (by omega)
      · have h : insertSorted x (a :: b :: rest) = a :: b :: insertSorted x rest := by
          simp [insertSorted, hxa, hxb]
        rw [h, weightStep]
        have hbr_pw : (b :: rest).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hw).2
        have hbr : List.Forall₂ (· ≤ ·) (b :: rest) (insertSorted x rest) :=
          forall₂_insertSorted_right forall₂_refl hbr_pw (by omega)
        have habr : List.Forall₂ (· ≤ ·) (a :: b :: rest) (a :: insertSorted x rest) :=
          List.Forall₂.cons (le_refl a) hbr
        exact forall₂_insertSorted_right habr hw (by omega)

private lemma mergeSum_take_eq {l : List ℕ} {m : ℕ} (hm : 2 ≤ m) :
    mergeSum (l.take m) = mergeSum l := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp [mergeSum]

/-- Interlacing of consecutive Huffman merge sums under a single-entry decrease `f' ≤ f`. -/
theorem mergeSum_interlace {w : List ℕ} (hw : w.Pairwise (· ≤ ·)) (hw1 : 1 ≤ w.length)
    {f' f : ℕ} (hff : f' ≤ f) :
    (∀ t, mergeSum (weightStep^[t] (insertSorted f' w)) ≤
      mergeSum (weightStep^[t] (insertSorted f w))) ∧
    (∀ t, t + 1 < w.length →
      mergeSum (weightStep^[t] (insertSorted f w)) ≤
        mergeSum (weightStep^[t + 1] (insertSorted f' w))) := by
  set u := insertSorted f w
  set v := insertSorted f' w
  have hu_pw : u.Pairwise (· ≤ ·) := insertSorted_pairwise hw
  have hv_pw : v.Pairwise (· ≤ ·) := insertSorted_pairwise hw
  refine ⟨fun t ↦ ?_, fun t ht ↦ ?_⟩
  · have hvu : List.Forall₂ (· ≤ ·) v u :=
      insertSorted_pointwise_le hw hw forall₂_refl hff
    exact mergeSum_le_of_forall₂ (weightStep_iter_pointwise_le t hv_pw hu_pw hvu)
  · have hu_len : u.length = w.length + 1 := insertSorted_length f w
    have hpre := weightStep_iter_prefix_le t hu_pw hw hu_len (by omega)
      (forall₂_take_insertSorted hw)
    have hw_len : 2 ≤ (weightStep^[t] w).length := by
      rw [weightStep_iter_length t (by omega)]; omega
    have h1 : mergeSum (weightStep^[t] u) ≤ mergeSum (weightStep^[t] w) := by
      rw [← mergeSum_take_eq hw_len]
      exact mergeSum_le_of_forall₂ hpre
    have hwv := forall₂_self_weightStep_insertSorted (x := f') hw hw1
    have h2 : mergeSum (weightStep^[t] w) ≤ mergeSum (weightStep^[t + 1] v) := by
      rw [Function.iterate_succ_apply]
      exact mergeSum_le_of_forall₂
        (weightStep_iter_pointwise_le t hw (weightStep_pairwise hv_pw) hwv)
    exact le_trans h1 h2

/-- Interlacing of sorted leaf weights under a single-entry decrease `f' ≤ f`:
`v[i] ≤ u[i] ≤ v[i + 1]`. -/
theorem leaf_interlace {w : List ℕ} (hw : w.Pairwise (· ≤ ·)) {f' f : ℕ} (hff : f' ≤ f) :
    let u := insertSorted f w
    let v := insertSorted f' w
    (∀ (i : ℕ) (hi : i < v.length), v[i] ≤ u[i]'(by
      simpa [u, v, insertSorted_length] using hi)) ∧
    (∀ (i : ℕ) (hi : i + 1 < v.length), u[i]'(by
      have hu : u.length = w.length + 1 := insertSorted_length f w
      have hv : v.length = w.length + 1 := insertSorted_length f' w
      omega) ≤ v[i + 1]) := by
  intro u v
  have hvu : List.Forall₂ (· ≤ ·) v u :=
    insertSorted_pointwise_le hw hw forall₂_refl hff
  have huv : List.Forall₂ (· ≤ ·) (u.take w.length) v.tail :=
    forall₂_trans (forall₂_take_insertSorted hw) (forall₂_insertSorted_tail_of_le hw)
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · exact forall₂_getElem hvu i hi (by simpa [u, v, insertSorted_length] using hi)
  · have hv_len : v.length = w.length + 1 := insertSorted_length f' w
    have hiw : i < w.length := by omega
    have h1 : i < (u.take w.length).length := by
      rw [List.length_take, insertSorted_length]; omega
    have h2 : i < v.tail.length := by
      rw [List.length_tail]; omega
    have hrel := forall₂_getElem huv i h1 h2
    simpa [List.getElem_take, List.getElem_tail] using hrel

end Papers.arxiv_2603_24882
