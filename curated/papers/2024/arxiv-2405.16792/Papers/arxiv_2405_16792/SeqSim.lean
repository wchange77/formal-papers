module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Mugnier, Emmanuel Anaya Gonzalez,
   Ranjit Jhala, Nadia Polikarpova, Yuanyuan Zhou, "Laurel: Unblocking Automated Verification
   with Large Language Models", arXiv:2405.16792, https://arxiv.org/abs/2405.16792. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.EditDistance.Basic
public import CslibFrontier.Algorithms.Lean.EditDistance.Grid
public import CslibFrontier.Algorithms.Lean.EditDistance.LCS
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequence Similarity (`Algorithm 1`, `SeqSim`)

Formalization of Algorithm 1 (`SeqSim`, `main.tex:948-989`) from
Mugnier–Anaya Gonzalez–Jhala–Polikarpova–Zhou,
*Laurel: Unblocking Automated Verification with Large Language Models* (`arXiv:2405.16792`).

We implement the dynamic programming recurrence on top of the canonical upstream carrier
`Cslib.Algorithms.Lean.EditDistance.GridDP` and prove:
* Exact equivalence with the literal 1-indexed prefix 2D table of Algorithm 1
  (`seqSimPrefixDP_eq_seqSimScore`).
* Optimal matching characterization over upstream Wagner–Fischer traces
  `Cslib.Algorithms.Lean.EditDistance.EditScript` (`isGreatest_seqSimScore_editScript`).
* Range `[0, 1]`, symmetry, reflexivity on nonempty sequences, score-`1` characterization
  via an equivalence kernel (`seqSim_eq_one_iff_forall₂` and `seqSim_eq_one_iff`), and
  score-`0` characterization (`seqSim_eq_zero_iff`).
* Exact bridges to upstream `lcsLength`, `editDist Costs.indel`, and `editDist Costs.unit`
  from `CslibFrontier.Algorithms.Lean.EditDistance`, together with the sharp inequality and
  counterexample analyzing the display equation at `main.tex:986-988`.
-/

public section

namespace Papers.arxiv_2405_16792

open Cslib.Algorithms.Lean.EditDistance
open scoped List

section CoreDP

variable {α : Type*}

/-- The `GridDP` table for Algorithm 1 (`SeqSim`, `main.tex:948-967`) parameterized by an
element similarity function `σ : α → α → ℝ`. -/
noncomputable def seqSimDP (σ : α → α → ℝ) : GridDP α ℝ where
  nilNil := 0
  consNil := fun _ _ ↦ 0
  nilCons := fun _ _ ↦ 0
  consCons := fun a b d u l ↦ max (max u l) (d + σ a b)

/-- Unnormalized dynamic-programming matching score `dp[n][m]` computed by Algorithm 1
(`main.tex:954-963`) via `Cslib.Algorithms.Lean.EditDistance.GridDP`. -/
noncomputable def seqSimScore (σ : α → α → ℝ) (s₁ s₂ : List α) : ℝ :=
  (seqSimDP σ).value s₁ s₂

/-- Literal prefix-indexed 2D dynamic-programming table `dp[i][j]` of Algorithm 1
(`main.tex:954-963`). -/
noncomputable def seqSimPrefixDP (σ : α → α → ℝ) (s₁ s₂ : List α) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | i + 1, j + 1 =>
      let v := match s₁[i]?, s₂[j]? with
        | some a, some b => σ a b
        | _, _ => 0
      max (max (seqSimPrefixDP σ s₁ s₂ i (j + 1)) (seqSimPrefixDP σ s₁ s₂ (i + 1) j))
        (seqSimPrefixDP σ s₁ s₂ i j + v)

/-- Normalized sequence similarity `𝒮_σ(s₁, s₂) = dp[n][m] / max(n, m)` returned by
Algorithm 1 (`main.tex:964, 969`). -/
noncomputable def seqSim (σ : α → α → ℝ) (s₁ s₂ : List α) : ℝ :=
  seqSimScore σ s₁ s₂ / (max s₁.length s₂.length : ℝ)

/-- Complementary matching distance `max(|s₁|, |s₂|) - seqSimScore σ s₁ s₂` corresponding
to `main.tex:986-988`. -/
noncomputable def matchingDist (σ : α → α → ℝ) (s₁ s₂ : List α) : ℝ :=
  (max s₁.length s₂.length : ℝ) - seqSimScore σ s₁ s₂

/-- Computable natural-number `GridDP` table for `0`/`1`-valued similarity predicates `R`,
used for exact evaluation on tokenized code examples. -/
@[expose] def natMatchDP (R : α → α → Bool) : GridDP α ℕ where
  nilNil := 0
  consNil := fun _ _ ↦ 0
  nilCons := fun _ _ ↦ 0
  consCons := fun a b d u l ↦ max (max u l) (d + if R a b then 1 else 0)

/-- Unnormalized natural-number matching score for a Boolean similarity predicate `R`. -/
@[expose] def natMatchScore (R : α → α → Bool) (s₁ s₂ : List α) : ℕ :=
  (natMatchDP R).value s₁ s₂

/-- Kronecker delta similarity `σ(a, b) = 1` if `a = b` and `0` otherwise (`main.tex:982`). -/
noncomputable def kroneckerSim [DecidableEq α] (a b : α) : ℝ :=
  if a = b then 1 else 0

/-- Unnormalized DP score is `0` when the first sequence is empty. -/
@[simp]
theorem seqSimScore_nil_left (σ : α → α → ℝ) (s₂ : List α) :
    seqSimScore σ [] s₂ = 0 := by
  cases s₂ with
  | nil => rfl
  | cons b y => exact (seqSimDP σ).value_nil_cons b y

/-- Unnormalized DP score is `0` when the second sequence is empty. -/
@[simp]
theorem seqSimScore_nil_right (σ : α → α → ℝ) (s₁ : List α) :
    seqSimScore σ s₁ [] = 0 := by
  cases s₁ with
  | nil => rfl
  | cons a x => exact (seqSimDP σ).value_cons_nil a x

/-- The Algorithm 1 dynamic-programming recurrence (`main.tex:957-961`). -/
theorem seqSimScore_cons_cons (σ : α → α → ℝ) (a b : α) (s₁ s₂ : List α) :
    seqSimScore σ (a :: s₁) (b :: s₂) =
      max (max (seqSimScore σ s₁ (b :: s₂)) (seqSimScore σ (a :: s₁) s₂))
        (seqSimScore σ s₁ s₂ + σ a b) :=
  (seqSimDP σ).value_cons_cons a b s₁ s₂

/-- Natural-number matching score is `0` when the first sequence is empty. -/
@[simp]
theorem natMatchScore_nil_left (R : α → α → Bool) (s₂ : List α) :
    natMatchScore R [] s₂ = 0 := by
  cases s₂ with
  | nil => rfl
  | cons b y => exact (natMatchDP R).value_nil_cons b y

/-- Natural-number matching score is `0` when the second sequence is empty. -/
@[simp]
theorem natMatchScore_nil_right (R : α → α → Bool) (s₁ : List α) :
    natMatchScore R s₁ [] = 0 := by
  cases s₁ with
  | nil => rfl
  | cons a x => exact (natMatchDP R).value_cons_nil a x

/-- Recurrence for `natMatchScore`. -/
theorem natMatchScore_cons_cons (R : α → α → Bool) (a b : α) (s₁ s₂ : List α) :
    natMatchScore R (a :: s₁) (b :: s₂) =
      max (max (natMatchScore R s₁ (b :: s₂)) (natMatchScore R (a :: s₁) s₂))
        (natMatchScore R s₁ s₂ + if R a b then 1 else 0) :=
  (natMatchDP R).value_cons_cons a b s₁ s₂

/-- When `σ` is the `{0, 1}` indicator of a Boolean relation `R`, `seqSimScore σ` coincides
with the cast of the computable `natMatchScore R`. -/
theorem seqSimScore_eq_natMatchScore (R : α → α → Bool) (σ : α → α → ℝ)
    (hσ : ∀ a b, σ a b = if R a b then 1 else 0) (s₁ s₂ : List α) :
    seqSimScore σ s₁ s₂ = (natMatchScore R s₁ s₂ : ℝ) := by
  induction s₁ generalizing s₂ with
  | nil => simp
  | cons a x ihx =>
    induction s₂ with
    | nil => simp
    | cons b y ihy =>
      rw [seqSimScore_cons_cons, natMatchScore_cons_cons, ihx (b :: y), ihy, ihx y, hσ a b]
      cases R a b <;> simp [Nat.cast_max, max_assoc]

/-- Semantic characterization of `seqSim` as normalized `seqSimScore` (`main.tex:964`). -/
theorem seqSim_eq_div (σ : α → α → ℝ) (s₁ s₂ : List α) :
    seqSim σ s₁ s₂ = seqSimScore σ s₁ s₂ / (max s₁.length s₂.length : ℝ) := by
  rfl

/-- Normalized similarity is `0` when the first sequence is empty. -/
@[simp]
theorem seqSim_nil_left (σ : α → α → ℝ) (s₂ : List α) :
    seqSim σ [] s₂ = 0 := by
  rw [seqSim_eq_div, seqSimScore_nil_left, zero_div]

/-- Normalized similarity is `0` when the second sequence is empty. -/
@[simp]
theorem seqSim_nil_right (σ : α → α → ℝ) (s₁ : List α) :
    seqSim σ s₁ [] = 0 := by
  rw [seqSim_eq_div, seqSimScore_nil_right, zero_div]

/-- Normalization identity `𝒮_σ(s₁, s₂) = 1 - matchingDist σ s₁ s₂ / max(|s₁|, |s₂|)`
on nonempty inputs (`main.tex:986-988`). -/
theorem seqSim_eq_one_sub_matchingDist (σ : α → α → ℝ) {s₁ s₂ : List α}
    (hne : s₁ ≠ [] ∨ s₂ ≠ []) :
    seqSim σ s₁ s₂ = 1 - matchingDist σ s₁ s₂ / (max s₁.length s₂.length : ℝ) := by
  have hpos : (0 : ℝ) < (max s₁.length s₂.length : ℝ) := by
    rcases hne with h | h
    · have : 0 < s₁.length := List.length_pos_of_ne_nil h
      exact_mod_cast lt_of_lt_of_le this (Nat.le_max_left _ _)
    · have : 0 < s₂.length := List.length_pos_of_ne_nil h
      exact_mod_cast lt_of_lt_of_le this (Nat.le_max_right _ _)
  unfold seqSim matchingDist
  field_simp [ne_of_gt hpos]
  ring

end CoreDP

section OptimalMatching

variable {α : Type*}

/-- Similarity contribution of a single upstream `EditOp`: insertions and deletions contribute
`0`, and aligning `a` with `b` via `.sub a b` contributes `σ a b`. -/
noncomputable def editOpSimWeight (σ : α → α → ℝ) : EditOp α → ℝ
  | .del _ => 0
  | .ins _ => 0
  | .sub a b => σ a b

/-- Total matching weight of an upstream `EditScript` (Wagner–Fischer alignment/trace). -/
noncomputable def editScriptSimWeight (σ : α → α → ℝ) (e : EditScript α) : ℝ :=
  (e.map (editOpSimWeight σ)).sum

/-- The empty edit script has similarity weight `0`. -/
@[simp]
theorem editScriptSimWeight_nil (σ : α → α → ℝ) :
    editScriptSimWeight σ [] = 0 := by
  simp [editScriptSimWeight]

/-- Prepending a deletion does not change `editScriptSimWeight`. -/
@[simp]
theorem editScriptSimWeight_cons_del (σ : α → α → ℝ) (a : α) (e : EditScript α) :
    editScriptSimWeight σ (.del a :: e) = editScriptSimWeight σ e := by
  simp [editScriptSimWeight, editOpSimWeight]

/-- Prepending an insertion does not change `editScriptSimWeight`. -/
@[simp]
theorem editScriptSimWeight_cons_ins (σ : α → α → ℝ) (b : α) (e : EditScript α) :
    editScriptSimWeight σ (.ins b :: e) = editScriptSimWeight σ e := by
  simp [editScriptSimWeight, editOpSimWeight]

/-- Prepending a substitution adds `σ a b` to `editScriptSimWeight`. -/
@[simp]
theorem editScriptSimWeight_cons_sub (σ : α → α → ℝ) (a b : α) (e : EditScript α) :
    editScriptSimWeight σ (.sub a b :: e) = σ a b + editScriptSimWeight σ e := by
  simp [editScriptSimWeight, editOpSimWeight]

/-- Additivity of `editScriptSimWeight` under script concatenation. -/
theorem editScriptSimWeight_append (σ : α → α → ℝ) (e₁ e₂ : EditScript α) :
    editScriptSimWeight σ (e₁ ++ e₂) =
      editScriptSimWeight σ e₁ + editScriptSimWeight σ e₂ := by
  simp [editScriptSimWeight]

/-- Reversing an edit script preserves its similarity weight. -/
theorem editScriptSimWeight_reverse (σ : α → α → ℝ) (e : EditScript α) :
    editScriptSimWeight σ e.reverse = editScriptSimWeight σ e := by
  simp [editScriptSimWeight, List.map_reverse, List.sum_reverse]

private theorem seqSimScore_le_cons_left (σ : α → α → ℝ) (a : α) (s₁ s₂ : List α) :
    seqSimScore σ s₁ s₂ ≤ seqSimScore σ (a :: s₁) s₂ := by
  cases s₂ with
  | nil => simp
  | cons b y =>
    rw [seqSimScore_cons_cons]
    exact le_trans (le_max_left _ _) (le_max_left _ _)

private theorem seqSimScore_le_cons_right (σ : α → α → ℝ) (b : α) (s₁ s₂ : List α) :
    seqSimScore σ s₁ s₂ ≤ seqSimScore σ s₁ (b :: s₂) := by
  cases s₁ with
  | nil => simp
  | cons a x =>
    rw [seqSimScore_cons_cons]
    exact le_trans (le_max_right _ _) (le_max_left _ _)

/-- Every Wagner–Fischer edit script `e` has matching weight at most
`seqSimScore σ (EditScript.src e) (EditScript.tgt e)`. -/
theorem editScriptSimWeight_le_seqSimScore (σ : α → α → ℝ) (e : EditScript α) :
    editScriptSimWeight σ e ≤ seqSimScore σ (EditScript.src e) (EditScript.tgt e) := by
  induction e with
  | nil => simp
  | cons op rest ih =>
    cases op with
    | del a =>
      simp only [editScriptSimWeight_cons_del, EditScript.src_cons, EditScript.tgt_cons,
        EditOp.src, EditOp.tgt, List.singleton_append, List.nil_append]
      exact le_trans ih (seqSimScore_le_cons_left σ a (EditScript.src rest) (EditScript.tgt rest))
    | ins b =>
      simp only [editScriptSimWeight_cons_ins, EditScript.src_cons, EditScript.tgt_cons,
        EditOp.src, EditOp.tgt, List.singleton_append, List.nil_append]
      exact le_trans ih
        (seqSimScore_le_cons_right σ b (EditScript.src rest) (EditScript.tgt rest))
    | sub a b =>
      simp only [editScriptSimWeight_cons_sub, EditScript.src_cons, EditScript.tgt_cons,
        EditOp.src, EditOp.tgt, List.singleton_append]
      rw [seqSimScore_cons_cons]
      exact le_trans (by linarith) (le_max_right _ _)

private noncomputable def optSimStep (σ : α → α → ℝ) (a b : α) (d u l : ℝ)
    (ed eu el : EditScript α) : EditScript α := by
  classical
  exact if max u l ≤ d + σ a b then .sub a b :: ed
    else if l ≤ u then .del a :: eu
    else .ins b :: el

/-- Optimal alignment traceback script achieving `seqSimScore σ s₁ s₂`. -/
noncomputable def optSimScript (σ : α → α → ℝ) : List α → List α → EditScript α
  | [], y => y.map .ins
  | a :: x, y => optSimAux a x (optSimScript σ x) y
where
  optSimAux (a : α) (x : List α) (f : List α → EditScript α) : List α → EditScript α
    | [] => .del a :: f []
    | b :: y =>
        optSimStep σ a b (seqSimScore σ x y) (seqSimScore σ x (b :: y))
          (seqSimScore σ (a :: x) y) (f y) (f (b :: y)) (optSimAux a x f y)

private theorem src_map_ins (y : List α) : EditScript.src (y.map EditOp.ins) = [] := by
  induction y with
  | nil => simp
  | cons b y ih => simp [EditScript.src_cons, EditOp.src, ih]

private theorem tgt_map_ins (y : List α) : EditScript.tgt (y.map EditOp.ins) = y := by
  induction y with
  | nil => simp
  | cons b y ih => simp [EditScript.tgt_cons, EditOp.tgt, ih]

private theorem weight_map_ins (σ : α → α → ℝ) (y : List α) :
    editScriptSimWeight σ (y.map .ins) = 0 := by
  induction y with
  | nil => simp
  | cons b y ih => simp [ih]

private theorem optSimAux_spec (σ : α → α → ℝ) (a : α) (x : List α)
    (f : List α → EditScript α)
    (hf : ∀ y, EditScript.src (f y) = x ∧ EditScript.tgt (f y) = y ∧
      editScriptSimWeight σ (f y) = seqSimScore σ x y)
    (y : List α) :
    EditScript.src (optSimScript.optSimAux σ a x f y) = a :: x ∧
      EditScript.tgt (optSimScript.optSimAux σ a x f y) = y ∧
      editScriptSimWeight σ (optSimScript.optSimAux σ a x f y) =
        seqSimScore σ (a :: x) y := by
  induction y with
  | nil =>
    obtain ⟨hs, ht, hw⟩ := hf []
    refine ⟨?_, ?_, ?_⟩
    · simp [optSimScript.optSimAux, EditScript.src_cons, EditOp.src, hs]
    · simp [optSimScript.optSimAux, EditScript.tgt_cons, EditOp.tgt, ht]
    · simp [optSimScript.optSimAux, hw]
  | cons b y ih =>
    obtain ⟨hsd, htd, hwd⟩ := hf y
    obtain ⟨hsu, htu, hwu⟩ := hf (b :: y)
    obtain ⟨hsl, htl, hwl⟩ := ih
    simp only [optSimScript.optSimAux, optSimStep, seqSimScore_cons_cons]
    split_ifs with h1 h2
    · refine ⟨by simp [EditScript.src_cons, EditOp.src, hsd],
        by simp [EditScript.tgt_cons, EditOp.tgt, htd], ?_⟩
      rw [editScriptSimWeight_cons_sub, hwd, max_eq_right h1, add_comm]
    · refine ⟨by simp [EditScript.src_cons, EditOp.src, hsu],
        by simp [EditScript.tgt_cons, EditOp.tgt, htu], ?_⟩
      rw [editScriptSimWeight_cons_del, hwu,
        max_eq_left (le_of_not_ge h1), max_eq_left h2]
    · refine ⟨by simp [EditScript.src_cons, EditOp.src, hsl],
        by simp [EditScript.tgt_cons, EditOp.tgt, htl], ?_⟩
      rw [editScriptSimWeight_cons_ins, hwl,
        max_eq_left (le_of_not_ge h1), max_eq_right (le_of_not_ge h2)]

/-- `optSimScript σ s₁ s₂` is an alignment script from `s₁` to `s₂` whose similarity weight
equals `seqSimScore σ s₁ s₂`. -/
theorem optSimScript_spec (σ : α → α → ℝ) (s₁ s₂ : List α) :
    EditScript.src (optSimScript σ s₁ s₂) = s₁ ∧
      EditScript.tgt (optSimScript σ s₁ s₂) = s₂ ∧
      editScriptSimWeight σ (optSimScript σ s₁ s₂) = seqSimScore σ s₁ s₂ := by
  induction s₁ generalizing s₂ with
  | nil =>
    exact ⟨src_map_ins s₂, tgt_map_ins s₂,
      by rw [optSimScript, weight_map_ins, seqSimScore_nil_left]⟩
  | cons a x ih =>
    exact optSimAux_spec σ a x (optSimScript σ x) ih s₂

/-- Optimal matching theorem (`main.tex:973-975`): `seqSimScore σ s₁ s₂` is the greatest
similarity weight achievable by any Wagner–Fischer alignment (`EditScript`) from `s₁` to
`s₂`. -/
theorem isGreatest_seqSimScore_editScript (σ : α → α → ℝ) (s₁ s₂ : List α) :
    IsGreatest
      {w : ℝ | ∃ e : EditScript α,
        EditScript.src e = s₁ ∧ EditScript.tgt e = s₂ ∧ editScriptSimWeight σ e = w}
      (seqSimScore σ s₁ s₂) := by
  refine ⟨⟨optSimScript σ s₁ s₂, optSimScript_spec σ s₁ s₂⟩, ?_⟩
  rintro w ⟨e, rfl, rfl, rfl⟩
  exact editScriptSimWeight_le_seqSimScore σ e

private theorem src_reverse (e : EditScript α) :
    EditScript.src e.reverse = (EditScript.src e).reverse := by
  induction e with
  | nil => simp
  | cons op r ih =>
    simp only [List.reverse_cons, EditScript.src_append, ih, EditScript.src_cons]
    cases op <;> simp [EditOp.src]

private theorem tgt_reverse (e : EditScript α) :
    EditScript.tgt e.reverse = (EditScript.tgt e).reverse := by
  induction e with
  | nil => simp
  | cons op r ih =>
    simp only [List.reverse_cons, EditScript.tgt_append, ih, EditScript.tgt_cons]
    cases op <;> simp [EditOp.tgt]

/-- Reversal invariance of `seqSimScore`: reversing both sequences leaves the optimal
matching weight unchanged. -/
theorem seqSimScore_reverse (σ : α → α → ℝ) (s₁ s₂ : List α) :
    seqSimScore σ s₁.reverse s₂.reverse = seqSimScore σ s₁ s₂ := by
  apply le_antisymm
  · obtain ⟨hs, ht, hw⟩ := optSimScript_spec σ s₁.reverse s₂.reverse
    have hle := editScriptSimWeight_le_seqSimScore σ (optSimScript σ s₁.reverse s₂.reverse).reverse
    rw [src_reverse, tgt_reverse, hs, ht, List.reverse_reverse, List.reverse_reverse,
      editScriptSimWeight_reverse, hw] at hle
    exact hle
  · obtain ⟨hs, ht, hw⟩ := optSimScript_spec σ s₁ s₂
    have hle := editScriptSimWeight_le_seqSimScore σ (optSimScript σ s₁ s₂).reverse
    rw [src_reverse, tgt_reverse, hs, ht, editScriptSimWeight_reverse, hw] at hle
    exact hle

/-- Every entry `dp[i][j]` of the literal prefix table `seqSimPrefixDP` (`main.tex:954-963`)
equals `seqSimScore σ (s₁.take i) (s₂.take j)`. -/
theorem seqSimPrefixDP_eq_seqSimScore_take (σ : α → α → ℝ) (s₁ s₂ : List α) :
    ∀ i ≤ s₁.length, ∀ j ≤ s₂.length,
      seqSimPrefixDP σ s₁ s₂ i j = seqSimScore σ (s₁.take i) (s₂.take j)
  | 0, _, _, _ => by simp [seqSimPrefixDP]
  | _ + 1, _, 0, _ => by simp [seqSimPrefixDP]
  | i + 1, hi, j + 1, hj => by
    have hi' : i < s₁.length := Nat.lt_of_succ_le hi
    have hj' : j < s₂.length := Nat.lt_of_succ_le hj
    rw [seqSimPrefixDP, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj']
    rw [seqSimPrefixDP_eq_seqSimScore_take σ s₁ s₂ i (Nat.le_of_lt hi') (j + 1) hj,
      seqSimPrefixDP_eq_seqSimScore_take σ s₁ s₂ (i + 1) hi j (Nat.le_of_lt hj'),
      seqSimPrefixDP_eq_seqSimScore_take σ s₁ s₂ i (Nat.le_of_lt hi') j (Nat.le_of_lt hj')]
    rw [← seqSimScore_reverse σ (s₁.take (i + 1)) (s₂.take (j + 1)),
      ← seqSimScore_reverse σ (s₁.take i) (s₂.take (j + 1)),
      ← seqSimScore_reverse σ (s₁.take (i + 1)) (s₂.take j),
      ← seqSimScore_reverse σ (s₁.take i) (s₂.take j)]
    rw [List.take_succ_eq_append_getElem hi', List.take_succ_eq_append_getElem hj',
      List.reverse_append, List.reverse_append, List.reverse_singleton, List.reverse_singleton,
      List.singleton_append, List.singleton_append, seqSimScore_cons_cons]

/-- Exact equivalence between the literal 2D prefix dynamic program of Algorithm 1
(`main.tex:954-963`) and `seqSimScore` via upstream `GridDP`. -/
theorem seqSimPrefixDP_eq_seqSimScore (σ : α → α → ℝ) (s₁ s₂ : List α) :
    seqSimPrefixDP σ s₁ s₂ s₁.length s₂.length = seqSimScore σ s₁ s₂ := by
  simpa using seqSimPrefixDP_eq_seqSimScore_take σ s₁ s₂ s₁.length le_rfl s₂.length le_rfl

end OptimalMatching

section Properties

variable {α : Type*}

private def flipOp : EditOp α → EditOp α
  | .del a => .ins a
  | .ins b => .del b
  | .sub a b => .sub b a

private theorem src_flipScript (e : EditScript α) :
    EditScript.src (e.map flipOp) = EditScript.tgt e := by
  induction e with
  | nil => simp
  | cons op r ih =>
    cases op <;> simp [flipOp, EditScript.src_cons, EditScript.tgt_cons, EditOp.src, EditOp.tgt, ih]

private theorem tgt_flipScript (e : EditScript α) :
    EditScript.tgt (e.map flipOp) = EditScript.src e := by
  induction e with
  | nil => simp
  | cons op r ih =>
    cases op <;> simp [flipOp, EditScript.src_cons, EditScript.tgt_cons, EditOp.src, EditOp.tgt, ih]

private theorem weight_flipScript (σ : α → α → ℝ) (hcomm : ∀ a b, σ a b = σ b a)
    (e : EditScript α) :
    editScriptSimWeight σ (e.map flipOp) = editScriptSimWeight σ e := by
  induction e with
  | nil => simp
  | cons op r ih =>
    cases op with
    | del a => simpa [flipOp] using ih
    | ins b => simpa [flipOp] using ih
    | sub a b => simp [flipOp, ih, hcomm b a]

private theorem src_map_del (x : List α) : EditScript.src (x.map EditOp.del) = x := by
  induction x with
  | nil => simp
  | cons a x ih => simp [EditScript.src_cons, EditOp.src, ih]

private theorem tgt_map_del (x : List α) : EditScript.tgt (x.map EditOp.del) = [] := by
  induction x with
  | nil => simp
  | cons a x ih => simp [EditScript.tgt_cons, EditOp.tgt, ih]

private theorem weight_map_del (σ : α → α → ℝ) (x : List α) :
    editScriptSimWeight σ (x.map .del) = 0 := by
  induction x with
  | nil => simp
  | cons a x ih => simp [ih]

/-- `seqSimScore` is always nonnegative (for any `σ : α → α → ℝ`). -/
theorem seqSimScore_nonneg (σ : α → α → ℝ) (s₁ s₂ : List α) :
    0 ≤ seqSimScore σ s₁ s₂ := by
  let e : EditScript α := s₁.map .del ++ s₂.map .ins
  have hle := editScriptSimWeight_le_seqSimScore σ e
  have hs : EditScript.src e = s₁ := by simp [e, EditScript.src_append, src_map_del, src_map_ins]
  have ht : EditScript.tgt e = s₂ := by simp [e, EditScript.tgt_append, tgt_map_del, tgt_map_ins]
  have hw : editScriptSimWeight σ e = 0 := by
    simp [e, editScriptSimWeight_append, weight_map_del, weight_map_ins]
  rw [hs, ht, hw] at hle
  exact hle

private theorem editScriptSimWeight_le_src_length (σ : α → α → ℝ) (hσ : ∀ a b, σ a b ≤ 1)
    (e : EditScript α) :
    editScriptSimWeight σ e ≤ (EditScript.src e).length := by
  induction e with
  | nil => simp
  | cons op r ih =>
    cases op with
    | del a =>
      simp only [editScriptSimWeight_cons_del, EditScript.src_cons, EditOp.src,
        List.singleton_append, List.length_cons, Nat.cast_succ]
      linarith
    | ins b =>
      simp only [editScriptSimWeight_cons_ins, EditScript.src_cons, EditOp.src, List.nil_append]
      exact ih
    | sub a b =>
      simp only [editScriptSimWeight_cons_sub, EditScript.src_cons, EditOp.src,
        List.singleton_append, List.length_cons, Nat.cast_succ]
      have := hσ a b
      linarith

private theorem editScriptSimWeight_le_tgt_length (σ : α → α → ℝ) (hσ : ∀ a b, σ a b ≤ 1)
    (e : EditScript α) :
    editScriptSimWeight σ e ≤ (EditScript.tgt e).length := by
  induction e with
  | nil => simp
  | cons op r ih =>
    cases op with
    | del a =>
      simp only [editScriptSimWeight_cons_del, EditScript.tgt_cons, EditOp.tgt, List.nil_append]
      exact ih
    | ins b =>
      simp only [editScriptSimWeight_cons_ins, EditScript.tgt_cons, EditOp.tgt,
        List.singleton_append, List.length_cons, Nat.cast_succ]
      linarith
    | sub a b =>
      simp only [editScriptSimWeight_cons_sub, EditScript.tgt_cons, EditOp.tgt,
        List.singleton_append, List.length_cons, Nat.cast_succ]
      have := hσ a b
      linarith

/-- When `σ ≤ 1`, the unnormalized DP score is bounded above by `min(|s₁|, |s₂|)`. -/
theorem seqSimScore_le_min_length (σ : α → α → ℝ) (hσ : ∀ a b, σ a b ≤ 1)
    (s₁ s₂ : List α) :
    seqSimScore σ s₁ s₂ ≤ (min s₁.length s₂.length : ℝ) := by
  obtain ⟨hs, ht, hw⟩ := optSimScript_spec σ s₁ s₂
  rw [← hw]
  have h1 := editScriptSimWeight_le_src_length σ hσ (optSimScript σ s₁ s₂)
  have h2 := editScriptSimWeight_le_tgt_length σ hσ (optSimScript σ s₁ s₂)
  rw [hs] at h1
  rw [ht] at h2
  exact le_min h1 h2

/-- Range theorem (`main.tex:969`): when `σ ≤ 1`, `seqSim σ s₁ s₂ ∈ [0, 1]`. -/
theorem seqSim_mem_Icc (σ : α → α → ℝ) (hσ : ∀ a b, σ a b ≤ 1) (s₁ s₂ : List α) :
    seqSim σ s₁ s₂ ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · unfold seqSim
    exact div_nonneg (seqSimScore_nonneg σ s₁ s₂) (le_trans (Nat.cast_nonneg _) (le_max_left _ _))
  · unfold seqSim
    by_cases h0 : max s₁.length s₂.length = 0
    · have h1 : s₁.length = 0 := by omega
      have h2 : s₂.length = 0 := by omega
      simp [h1, h2]
    · have hpos : (0 : ℝ) < (max s₁.length s₂.length : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero h0
      rw [div_le_one hpos]
      calc seqSimScore σ s₁ s₂ ≤ (min s₁.length s₂.length : ℝ) :=
            seqSimScore_le_min_length σ hσ s₁ s₂
        _ ≤ (max s₁.length s₂.length : ℝ) := by
            exact_mod_cast le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)

/-- Symmetry of `seqSimScore` whenever `σ` is symmetric. -/
theorem seqSimScore_comm (σ : α → α → ℝ) (hcomm : ∀ a b, σ a b = σ b a)
    (s₁ s₂ : List α) :
    seqSimScore σ s₁ s₂ = seqSimScore σ s₂ s₁ := by
  apply le_antisymm
  · obtain ⟨hs, ht, hw⟩ := optSimScript_spec σ s₁ s₂
    have hle := editScriptSimWeight_le_seqSimScore σ ((optSimScript σ s₁ s₂).map flipOp)
    rw [src_flipScript, tgt_flipScript, hs, ht, weight_flipScript σ hcomm, hw] at hle
    exact hle
  · obtain ⟨hs, ht, hw⟩ := optSimScript_spec σ s₂ s₁
    have hle := editScriptSimWeight_le_seqSimScore σ ((optSimScript σ s₂ s₁).map flipOp)
    rw [src_flipScript, tgt_flipScript, hs, ht, weight_flipScript σ hcomm, hw] at hle
    exact hle

/-- Symmetry of `seqSim` whenever `σ` is symmetric. -/
theorem seqSim_comm (σ : α → α → ℝ) (hcomm : ∀ a b, σ a b = σ b a)
    (s₁ s₂ : List α) :
    seqSim σ s₁ s₂ = seqSim σ s₂ s₁ := by
  unfold seqSim
  rw [seqSimScore_comm σ hcomm s₁ s₂, max_comm]

/-- Pointwise monotonicity of `seqSimScore` in the element similarity `σ`. -/
@[gcongr]
theorem seqSimScore_mono {σ₁ σ₂ : α → α → ℝ} (hσ : ∀ a b, σ₁ a b ≤ σ₂ a b)
    (s₁ s₂ : List α) :
    seqSimScore σ₁ s₁ s₂ ≤ seqSimScore σ₂ s₁ s₂ := by
  obtain ⟨hs, ht, hw⟩ := optSimScript_spec σ₁ s₁ s₂
  rw [← hw]
  have hmap : editScriptSimWeight σ₁ (optSimScript σ₁ s₁ s₂) ≤
      editScriptSimWeight σ₂ (optSimScript σ₁ s₁ s₂) := by
    induction optSimScript σ₁ s₁ s₂ with
    | nil => simp
    | cons op r ih =>
      cases op with
      | del a => simpa using ih
      | ins b => simpa using ih
      | sub a b =>
        simp only [editScriptSimWeight_cons_sub]
        linarith [hσ a b]
  have hle := editScriptSimWeight_le_seqSimScore σ₂ (optSimScript σ₁ s₁ s₂)
  rw [hs, ht] at hle
  exact le_trans hmap hle

/-- Pointwise monotonicity of `seqSim` in the element similarity `σ`. -/
@[gcongr]
theorem seqSim_mono {σ₁ σ₂ : α → α → ℝ} (hσ : ∀ a b, σ₁ a b ≤ σ₂ a b)
    (s₁ s₂ : List α) :
    seqSim σ₁ s₁ s₂ ≤ seqSim σ₂ s₁ s₂ := by
  unfold seqSim
  exact div_le_div_of_nonneg_right (seqSimScore_mono hσ s₁ s₂)
    (le_trans (Nat.cast_nonneg _) (le_max_left _ _))

/-- Functoriality / transport of `seqSimScore` along any map `f : α → β` preserving `σ`. -/
theorem seqSimScore_map {β : Type*} (σ : α → α → ℝ) (τ : β → β → ℝ) (f : α → β)
    (hf : ∀ a₁ a₂, τ (f a₁) (f a₂) = σ a₁ a₂) (s₁ s₂ : List α) :
    seqSimScore τ (s₁.map f) (s₂.map f) = seqSimScore σ s₁ s₂ := by
  induction s₁ generalizing s₂ with
  | nil => simp
  | cons a x ihx =>
    induction s₂ with
    | nil => simp
    | cons b y ihy =>
      simp only [List.map_cons, seqSimScore_cons_cons, hf]
      have h1 : seqSimScore τ (List.map f x) (f b :: List.map f y) = seqSimScore σ x (b :: y) := by
        simpa [List.map_cons] using ihx (b :: y)
      have h2 : seqSimScore τ (f a :: List.map f x) (List.map f y) = seqSimScore σ (a :: x) y := by
        simpa [List.map_cons] using ihy
      rw [h1, h2, ihx y]

/-- Functoriality / invariance of `seqSim` under any map `f : α → β` preserving `σ`. -/
theorem seqSim_map {β : Type*} (σ : α → α → ℝ) (τ : β → β → ℝ) (f : α → β)
    (hf : ∀ a₁ a₂, τ (f a₁) (f a₂) = σ a₁ a₂) (s₁ s₂ : List α) :
    seqSim τ (s₁.map f) (s₂.map f) = seqSim σ s₁ s₂ := by
  unfold seqSim
  rw [seqSimScore_map σ τ f hf s₁ s₂, List.length_map, List.length_map]

private theorem editScript_forall₂_of_weight_eq_max (σ : α → α → ℝ) (R : α → α → Prop)
    (hσ1 : ∀ a b, σ a b ≤ 1) (hker : ∀ a b, σ a b = 1 ↔ R a b)
    (e : EditScript α)
    (heq : editScriptSimWeight σ e =
      (max (EditScript.src e).length (EditScript.tgt e).length : ℝ)) :
    List.Forall₂ R (EditScript.src e) (EditScript.tgt e) := by
  induction e with
  | nil => simp
  | cons op r ih =>
    cases op with
    | del a =>
      exfalso
      simp only [editScriptSimWeight_cons_del, EditScript.src_cons, EditScript.tgt_cons,
        EditOp.src, EditOp.tgt, List.singleton_append, List.nil_append, List.length_cons,
        Nat.cast_add, Nat.cast_one] at heq
      have hle := editScriptSimWeight_le_src_length σ hσ1 r
      have hmax : ((EditScript.src r).length : ℝ) + 1 ≤
          max (((EditScript.src r).length : ℝ) + 1) ((EditScript.tgt r).length : ℝ) :=
        le_max_left _ _
      linarith
    | ins b =>
      exfalso
      simp only [editScriptSimWeight_cons_ins, EditScript.src_cons, EditScript.tgt_cons,
        EditOp.src, EditOp.tgt, List.singleton_append, List.nil_append, List.length_cons,
        Nat.cast_add, Nat.cast_one] at heq
      have hle := editScriptSimWeight_le_tgt_length σ hσ1 r
      have hmax : ((EditScript.tgt r).length : ℝ) + 1 ≤
          max ((EditScript.src r).length : ℝ) (((EditScript.tgt r).length : ℝ) + 1) :=
        le_max_right _ _
      linarith
    | sub a b =>
      simp only [editScriptSimWeight_cons_sub, EditScript.src_cons, EditScript.tgt_cons,
        EditOp.src, EditOp.tgt, List.singleton_append, List.length_cons,
        Nat.cast_add, Nat.cast_one] at heq ⊢
      have hle1 := editScriptSimWeight_le_src_length σ hσ1 r
      have hlemax : editScriptSimWeight σ r ≤
          max ((EditScript.src r).length : ℝ) ((EditScript.tgt r).length : ℝ) :=
        le_trans hle1 (le_max_left _ _)
      rw [max_add_add_right] at heq
      have hσab : σ a b = 1 := by linarith [hσ1 a b]
      have hrem : editScriptSimWeight σ r =
          max ((EditScript.src r).length : ℝ) ((EditScript.tgt r).length : ℝ) := by linarith
      exact List.Forall₂.cons ((hker a b).1 hσab) (ih hrem)

private theorem seqSimScore_eq_length_of_forall₂ (σ : α → α → ℝ) (R : α → α → Prop)
    (hσ1 : ∀ a b, σ a b ≤ 1) (hker : ∀ a b, R a b → σ a b = 1)
    {s₁ s₂ : List α} (h : List.Forall₂ R s₁ s₂) :
    seqSimScore σ s₁ s₂ = (s₁.length : ℝ) := by
  apply le_antisymm
  · exact le_trans (seqSimScore_le_min_length σ hσ1 s₁ s₂)
      (by exact_mod_cast Nat.min_le_left _ _)
  · induction h with
    | nil => simp
    | cons hab hrest ih =>
      rw [seqSimScore_cons_cons, hker _ _ hab, List.length_cons, Nat.cast_succ]
      exact le_trans (by linarith) (le_max_right _ _)

/-- Score-`1` characterization for equivalence-kernel similarities (`main.tex:970, 990-1003`):
when `σ ≤ 1` and `σ a b = 1 ↔ R a b`, two sequences (not both empty) achieve similarity `1`
if and only if they are elementwise related by `R`. -/
theorem seqSim_eq_one_iff_forall₂ (σ : α → α → ℝ) (R : α → α → Prop)
    (hσ1 : ∀ a b, σ a b ≤ 1) (hker : ∀ a b, σ a b = 1 ↔ R a b)
    {s₁ s₂ : List α} (hne : s₁ ≠ [] ∨ s₂ ≠ []) :
    seqSim σ s₁ s₂ = 1 ↔ List.Forall₂ R s₁ s₂ := by
  have hpos : (0 : ℝ) < (max s₁.length s₂.length : ℝ) := by
    rcases hne with h | h
    · exact_mod_cast lt_of_lt_of_le (List.length_pos_of_ne_nil h) (Nat.le_max_left _ _)
    · exact_mod_cast lt_of_lt_of_le (List.length_pos_of_ne_nil h) (Nat.le_max_right _ _)
  constructor
  · intro h1
    unfold seqSim at h1
    rw [div_eq_one_iff_eq (ne_of_gt hpos)] at h1
    obtain ⟨hs, ht, hw⟩ := optSimScript_spec σ s₁ s₂
    have hres := editScript_forall₂_of_weight_eq_max σ R hσ1 hker (optSimScript σ s₁ s₂)
      (by rw [hs, ht, hw, h1])
    rwa [hs, ht] at hres
  · intro hrel
    have hlen : s₁.length = s₂.length := hrel.length_eq
    unfold seqSim
    rw [seqSimScore_eq_length_of_forall₂ σ R hσ1 (fun a b hab ↦ (hker a b).2 hab) hrel,
      hlen, max_self]
    have hpos' : (s₂.length : ℝ) ≠ 0 := by
      rw [hlen, max_self] at hpos
      exact ne_of_gt hpos
    exact div_self hpos'

/-- Exact identity characterization (`main.tex:970`): when `σ ≤ 1` and `σ a b = 1 ↔ a = b`,
nonempty sequences satisfy `seqSim σ s₁ s₂ = 1 ↔ s₁ = s₂`. -/
theorem seqSim_eq_one_iff (σ : α → α → ℝ) (hσ1 : ∀ a b, σ a b ≤ 1)
    (hker : ∀ a b, σ a b = 1 ↔ a = b) {s₁ s₂ : List α} (hne : s₁ ≠ [] ∨ s₂ ≠ []) :
    seqSim σ s₁ s₂ = 1 ↔ s₁ = s₂ := by
  rw [seqSim_eq_one_iff_forall₂ σ Eq hσ1 hker hne, List.forall₂_eq_eq_eq]

/-- Reflexivity of `seqSim` on nonempty sequences whenever `σ ≤ 1` and `∀ a, σ a a = 1`. -/
theorem seqSim_self (σ : α → α → ℝ) (hσ1 : ∀ a b, σ a b ≤ 1) (hrefl : ∀ a, σ a a = 1)
    {s : List α} (hs : s ≠ []) :
    seqSim σ s s = 1 := by
  have hscore : seqSimScore σ s s = (s.length : ℝ) :=
    seqSimScore_eq_length_of_forall₂ σ Eq hσ1 (fun a b h ↦ h ▸ hrefl a)
      (by rw [List.forall₂_eq_eq_eq])
  unfold seqSim
  rw [hscore, max_self]
  have hpos : (s.length : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (List.length_pos_of_ne_nil hs)
  exact div_self hpos

private theorem single_match_le_seqSimScore (σ : α → α → ℝ) {s₁ s₂ : List α}
    {a b : α} (ha : a ∈ s₁) (hb : b ∈ s₂) :
    σ a b ≤ seqSimScore σ s₁ s₂ := by
  obtain ⟨l₁, r₁, rfl⟩ := List.append_of_mem ha
  obtain ⟨l₂, r₂, rfl⟩ := List.append_of_mem hb
  let e : EditScript α :=
    l₁.map .del ++ l₂.map .ins ++ [.sub a b] ++ r₁.map .del ++ r₂.map .ins
  have hle := editScriptSimWeight_le_seqSimScore σ e
  have hs : EditScript.src e = l₁ ++ a :: r₁ := by
    simp [e, EditScript.src_append, src_map_del, src_map_ins, EditScript.src_cons, EditOp.src]
  have ht : EditScript.tgt e = l₂ ++ b :: r₂ := by
    simp [e, EditScript.tgt_append, tgt_map_del, tgt_map_ins, EditScript.tgt_cons, EditOp.tgt]
  have hw : editScriptSimWeight σ e = σ a b := by
    simp [e, editScriptSimWeight_append, weight_map_del, weight_map_ins]
  rw [hs, ht, hw] at hle
  exact hle

private theorem editScriptSimWeight_eq_zero_of_all_zero (σ : α → α → ℝ) (e : EditScript α)
    (hzero : ∀ a ∈ EditScript.src e, ∀ b ∈ EditScript.tgt e, σ a b = 0) :
    editScriptSimWeight σ e = 0 := by
  induction e with
  | nil => simp
  | cons op r ih =>
    cases op with
    | del a =>
      simp only [editScriptSimWeight_cons_del]
      exact ih fun x hx y hy ↦ hzero x
        (by simp [EditScript.src_cons, EditOp.src, hx]) y
        (by simpa [EditScript.tgt_cons, EditOp.tgt] using hy)
    | ins b =>
      simp only [editScriptSimWeight_cons_ins]
      exact ih fun x hx y hy ↦ hzero x
        (by simpa [EditScript.src_cons, EditOp.src] using hx) y
        (by simp [EditScript.tgt_cons, EditOp.tgt, hy])
    | sub a b =>
      have hab : σ a b = 0 := hzero a (by simp [EditScript.src_cons, EditOp.src])
        b (by simp [EditScript.tgt_cons, EditOp.tgt])
      have hrest : editScriptSimWeight σ r = 0 := ih fun x hx y hy ↦ hzero x
        (by simp [EditScript.src_cons, EditOp.src, hx]) y
        (by simp [EditScript.tgt_cons, EditOp.tgt, hy])
      simp [hab, hrest]

/-- Zero-commonality characterization (`main.tex:971`): for nonnegative `σ` and sequences
not both empty, `seqSim σ s₁ s₂ = 0` iff every pair `(a, b) ∈ s₁ × s₂` has `σ a b = 0`. -/
theorem seqSim_eq_zero_iff (σ : α → α → ℝ) (hσ0 : ∀ a b, 0 ≤ σ a b)
    {s₁ s₂ : List α} (hne : s₁ ≠ [] ∨ s₂ ≠ []) :
    seqSim σ s₁ s₂ = 0 ↔ ∀ a ∈ s₁, ∀ b ∈ s₂, σ a b = 0 := by
  have hpos : (0 : ℝ) < (max s₁.length s₂.length : ℝ) := by
    rcases hne with h | h
    · exact_mod_cast lt_of_lt_of_le (List.length_pos_of_ne_nil h) (Nat.le_max_left _ _)
    · exact_mod_cast lt_of_lt_of_le (List.length_pos_of_ne_nil h) (Nat.le_max_right _ _)
  unfold seqSim
  rw [div_eq_zero_iff]
  simp only [ne_of_gt hpos, or_false]
  constructor
  · intro h0 a ha b hb
    have hle := single_match_le_seqSimScore σ ha hb
    linarith [hσ0 a b]
  · intro hall
    obtain ⟨hs, ht, hw⟩ := optSimScript_spec σ s₁ s₂
    rw [← hw]
    exact editScriptSimWeight_eq_zero_of_all_zero σ (optSimScript σ s₁ s₂) (by rwa [hs, ht])

end Properties

section EditDistanceBridge

variable {α : Type*} [DecidableEq α]

private theorem lcsLength_le_cons_right (b : α) (x y : List α) :
    lcsLength x y ≤ lcsLength x (b :: y) := by
  have ⟨hx, hy, hlen⟩ := lcs_spec x y
  rw [← hlen]
  exact length_le_lcsLength hx (List.Sublist.cons b hy)

private theorem sublist_tail_length_le {z x y : List α} {a : α}
    (hx : z <+ x) (hy : z <+ a :: y) : z.length ≤ lcsLength x y + 1 := by
  cases hy with
  | cons _ hy' => exact le_trans (length_le_lcsLength hx hy') (Nat.le_succ _)
  | @cons_cons z' _ _ hy' =>
    have hx' : z' <+ x := List.Sublist.trans (List.sublist_cons_self a z') hx
    have hle := length_le_lcsLength hx' hy'
    simp only [List.length_cons]
    omega

/-- Under Kronecker similarity `σ(a, b) = 1` if `a = b` else `0` (`main.tex:982`),
Algorithm 1's DP score `seqSimScore` equals `Cslib.Algorithms.Lean.EditDistance.lcsLength`. -/
theorem seqSimScore_kronecker_eq_lcsLength (s₁ s₂ : List α) :
    seqSimScore (kroneckerSim (α := α)) s₁ s₂ = (lcsLength s₁ s₂ : ℝ) := by
  induction s₁ generalizing s₂ with
  | nil => simp
  | cons a x ihx =>
    induction s₂ with
    | nil => simp
    | cons b y ihy =>
      rw [seqSimScore_cons_cons, ihx (b :: y), ihy, ihx y, lcsLength_cons_cons, kroneckerSim]
      split_ifs with hab
      · subst hab
        have h1 : lcsLength x (a :: y) ≤ lcsLength x y + 1 := by
          obtain ⟨hsubx, hsuby, hlen⟩ := lcs_spec x (a :: y)
          rw [← hlen]
          exact sublist_tail_length_le hsubx hsuby
        have h2 : lcsLength (a :: x) y ≤ lcsLength x y + 1 := by
          obtain ⟨hsubx, hsuby, hlen⟩ := lcs_spec (a :: x) y
          rw [← hlen]
          have hsym : lcsLength y x = lcsLength x y := by
            apply le_antisymm
            · obtain ⟨ha', hb', hl⟩ := lcs_spec y x
              rw [← hl]; exact length_le_lcsLength hb' ha'
            · obtain ⟨ha', hb', hl⟩ := lcs_spec x y
              rw [← hl]; exact length_le_lcsLength hb' ha'
          rw [← hsym]
          exact sublist_tail_length_le hsuby hsubx
        have hmax : max (lcsLength x (a :: y) : ℝ) (lcsLength (a :: x) y : ℝ) ≤
            (lcsLength x y : ℝ) + 1 :=
          max_le (by exact_mod_cast h1) (by exact_mod_cast h2)
        rw [max_eq_right hmax, Nat.cast_add, Nat.cast_one]
      · have hle : (lcsLength x y : ℝ) + 0 ≤
            max (lcsLength x (b :: y) : ℝ) (lcsLength (a :: x) y : ℝ) := by
          rw [add_zero]
          exact le_trans (by exact_mod_cast lcsLength_le_cons_right b x y) (le_max_left _ _)
        rw [max_eq_left hle, Nat.cast_max]

/-- Exact expression for `seqSim kroneckerSim` in terms of upstream `lcsLength`. -/
theorem seqSim_kronecker_eq_lcsLength_div (s₁ s₂ : List α) :
    seqSim (kroneckerSim (α := α)) s₁ s₂ =
      (lcsLength s₁ s₂ : ℝ) / (max s₁.length s₂.length : ℝ) := by
  unfold seqSim
  rw [seqSimScore_kronecker_eq_lcsLength]

/-- Exact bridge to upstream insertion–deletion edit distance
`Cslib.Algorithms.Lean.EditDistance.editDist Costs.indel` via `editDist_indel_add_two_mul`. -/
theorem seqSim_kronecker_eq_editDist_indel (s₁ s₂ : List α) :
    seqSim (kroneckerSim (α := α)) s₁ s₂ =
      ((s₁.length + s₂.length : ℝ) - (editDist Costs.indel s₁ s₂ : ℝ)) /
        (2 * (max s₁.length s₂.length : ℝ)) := by
  have hid : (editDist Costs.indel s₁ s₂ : ℝ) + 2 * (lcsLength s₁ s₂ : ℝ) =
      (s₁.length : ℝ) + (s₂.length : ℝ) := by
    exact_mod_cast editDist_indel_add_two_mul s₁ s₂
  rw [seqSim_kronecker_eq_lcsLength_div]
  have hlcs : (lcsLength s₁ s₂ : ℝ) =
      ((s₁.length + s₂.length : ℝ) - (editDist Costs.indel s₁ s₂ : ℝ)) / 2 := by
    linarith
  rw [hlcs, div_div]

private def matchedLetters : EditScript α → List α
  | [] => []
  | .del _ :: r => matchedLetters r
  | .ins _ :: r => matchedLetters r
  | .sub a b :: r => if a = b then a :: matchedLetters r else matchedLetters r

private theorem matchedLetters_sublist_src :
    ∀ e : EditScript α, matchedLetters e <+ EditScript.src e
  | [] => by simp [matchedLetters]
  | .del a :: r => by
    simp only [matchedLetters, EditScript.src_cons, EditOp.src, List.singleton_append]
    exact List.Sublist.cons a (matchedLetters_sublist_src r)
  | .ins _ :: r => by
    simp only [matchedLetters, EditScript.src_cons, EditOp.src, List.nil_append]
    exact matchedLetters_sublist_src r
  | .sub a b :: r => by
    simp only [matchedLetters, EditScript.src_cons, EditOp.src, List.singleton_append]
    split_ifs
    · exact List.Sublist.cons_cons a (matchedLetters_sublist_src r)
    · exact List.Sublist.cons a (matchedLetters_sublist_src r)

private theorem matchedLetters_sublist_tgt :
    ∀ e : EditScript α, matchedLetters e <+ EditScript.tgt e
  | [] => by simp [matchedLetters]
  | .del _ :: r => by
    simp only [matchedLetters, EditScript.tgt_cons, EditOp.tgt, List.nil_append]
    exact matchedLetters_sublist_tgt r
  | .ins b :: r => by
    simp only [matchedLetters, EditScript.tgt_cons, EditOp.tgt, List.singleton_append]
    exact List.Sublist.cons b (matchedLetters_sublist_tgt r)
  | .sub a b :: r => by
    simp only [matchedLetters, EditScript.tgt_cons, EditOp.tgt, List.singleton_append]
    split_ifs with h
    · subst h; exact List.Sublist.cons_cons a (matchedLetters_sublist_tgt r)
    · exact List.Sublist.cons b (matchedLetters_sublist_tgt r)

private theorem editScript_max_len_le_matched_add_unit_cost (e : EditScript α) :
    max (EditScript.src e).length (EditScript.tgt e).length ≤
      (matchedLetters e).length + EditScript.cost Costs.unit e := by
  induction e with
  | nil => simp [matchedLetters]
  | cons op r ih =>
    cases op with
    | del a =>
      simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons,
        EditOp.src, EditOp.tgt, EditOp.cost, Costs.unit_del, matchedLetters,
        List.singleton_append, List.nil_append, List.length_cons]
      omega
    | ins b =>
      simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons,
        EditOp.src, EditOp.tgt, EditOp.cost, Costs.unit_ins, matchedLetters,
        List.singleton_append, List.nil_append, List.length_cons]
      omega
    | sub a b =>
      simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons,
        EditOp.src, EditOp.tgt, EditOp.cost, Costs.unit_sub, matchedLetters,
        List.singleton_append, List.length_cons]
      split_ifs <;> simp <;> omega

/-- Universal inequality connecting Algorithm 1 under Kronecker similarity to upstream
Levenshtein edit distance `editDist Costs.unit`:
`1 - editDist Costs.unit s₁ s₂ / max(|s₁|, |s₂|) ≤ seqSim kroneckerSim s₁ s₂`. -/
theorem one_sub_editDist_unit_div_le_seqSim {s₁ s₂ : List α} (hne : s₁ ≠ [] ∨ s₂ ≠ []) :
    1 - (editDist Costs.unit s₁ s₂ : ℝ) / (max s₁.length s₂.length : ℝ) ≤
      seqSim (kroneckerSim (α := α)) s₁ s₂ := by
  have hpos : (0 : ℝ) < (max s₁.length s₂.length : ℝ) := by
    rcases hne with h | h
    · exact_mod_cast lt_of_lt_of_le (List.length_pos_of_ne_nil h) (Nat.le_max_left _ _)
    · exact_mod_cast lt_of_lt_of_le (List.length_pos_of_ne_nil h) (Nat.le_max_right _ _)
  let e := optScript Costs.unit s₁ s₂
  have hbound : max s₁.length s₂.length ≤ lcsLength s₁ s₂ + editDist Costs.unit s₁ s₂ := by
    have h1 := editScript_max_len_le_matched_add_unit_cost e
    have hsrc : EditScript.src e = s₁ := src_optScript Costs.unit s₁ s₂
    have htgt : EditScript.tgt e = s₂ := tgt_optScript Costs.unit s₁ s₂
    have hcost : EditScript.cost Costs.unit e = editDist Costs.unit s₁ s₂ :=
      (optScript_spec Costs.unit s₁ s₂).2.2
    have hkept : (matchedLetters e).length ≤ lcsLength s₁ s₂ := by
      have hks := matchedLetters_sublist_src e
      have hkt := matchedLetters_sublist_tgt e
      rw [hsrc] at hks
      rw [htgt] at hkt
      exact length_le_lcsLength hks hkt
    rw [hsrc, htgt, hcost] at h1
    omega
  rw [seqSim_kronecker_eq_lcsLength_div]
  have hboundR : (max s₁.length s₂.length : ℝ) ≤
      (lcsLength s₁ s₂ : ℝ) + (editDist Costs.unit s₁ s₂ : ℝ) := by
    exact_mod_cast hbound
  rw [sub_le_iff_le_add, ← add_div, one_le_div hpos]
  linarith

private theorem editDist_unit_le_sub_of_sublist :
    ∀ {s₁ s₂ : List α}, s₁ <+ s₂ → editDist Costs.unit s₁ s₂ ≤ s₂.length - s₁.length
  | [], y, _ => by
    have h := editDist_nil_left (Costs.unit (α := α)) y
    have hsum : ∀ z : List α, (z.map (Costs.unit (α := α)).ins).sum = z.length := by
      intro z
      induction z with
      | nil => simp
      | cons b r ih =>
        simp only [List.map_cons, List.sum_cons, Costs.unit_ins, List.length_cons, ih]
        omega
    have hy := hsum y
    simp only [List.length_nil, Nat.sub_zero]
    omega
  | a :: x, [], h => nomatch h
  | a :: x, b :: y, h => by
    cases h with
    | cons _ h' =>
      have hlen : x.length + 1 ≤ y.length := by simpa using h'.length_le
      have hstep := editDist_cons_right_le (Costs.unit (α := α)) b (a :: x) y
      have ih : editDist Costs.unit (a :: x) y ≤ y.length - (x.length + 1) := by
        simpa [List.length_cons] using editDist_unit_le_sub_of_sublist h'
      simp only [Costs.unit_ins, List.length_cons] at hstep ⊢
      omega
    | cons_cons _ h' =>
      have hstep := editDist_cons_cons_le (Costs.unit (α := α)) a a x y
      have ih := editDist_unit_le_sub_of_sublist h'
      simp only [Costs.unit_sub, ↓reduceIte, zero_add, List.length_cons] at hstep ⊢
      omega

private theorem editDist_unit_comm (s₁ s₂ : List α) :
    editDist Costs.unit s₁ s₂ = editDist Costs.unit s₂ s₁ := by
  have flip_cost : ∀ e : EditScript α,
      EditScript.cost Costs.unit (e.map flipOp) = EditScript.cost Costs.unit e := by
    intro e
    induction e with
    | nil => simp
    | cons op r ih =>
      cases op with
      | del a =>
        simp only [List.map_cons, flipOp, EditScript.cost_cons, EditOp.cost,
          Costs.unit_ins, Costs.unit_del, ih]
      | ins b =>
        simp only [List.map_cons, flipOp, EditScript.cost_cons, EditOp.cost,
          Costs.unit_ins, Costs.unit_del, ih]
      | sub a b =>
        simp only [List.map_cons, flipOp, EditScript.cost_cons, EditOp.cost,
          Costs.unit_sub, ih]
        by_cases h : a = b
        · subst h; simp
        · have h' : b ≠ a := Ne.symm h
          simp [h, h']
  apply le_antisymm
  · let e := optScript Costs.unit s₂ s₁
    have hle := editDist_le_cost (Costs.unit (α := α)) (e.map flipOp)
    rw [src_flipScript, tgt_flipScript, src_optScript, tgt_optScript, flip_cost,
      (optScript_spec Costs.unit s₂ s₁).2.2] at hle
    exact hle
  · let e := optScript Costs.unit s₁ s₂
    have hle := editDist_le_cost (Costs.unit (α := α)) (e.map flipOp)
    rw [src_flipScript, tgt_flipScript, src_optScript, tgt_optScript, flip_cost,
      (optScript_spec Costs.unit s₁ s₂).2.2] at hle
    exact hle

/-- Equality with normalized Levenshtein edit distance `1 - d / max(|s₁|, |s₂|)` holds
whenever one sequence is a subsequence of the other (and not both are empty). -/
theorem seqSim_kronecker_eq_one_sub_editDist_unit_of_sublist {s₁ s₂ : List α}
    (hsub : s₁ <+ s₂ ∨ s₂ <+ s₁) (hne : s₁ ≠ [] ∨ s₂ ≠ []) :
    seqSim (kroneckerSim (α := α)) s₁ s₂ =
      1 - (editDist Costs.unit s₁ s₂ : ℝ) / (max s₁.length s₂.length : ℝ) := by
  apply le_antisymm _ (one_sub_editDist_unit_div_le_seqSim hne)
  have hpos : (0 : ℝ) < (max s₁.length s₂.length : ℝ) := by
    rcases hne with h | h
    · exact_mod_cast lt_of_lt_of_le (List.length_pos_of_ne_nil h) (Nat.le_max_left _ _)
    · exact_mod_cast lt_of_lt_of_le (List.length_pos_of_ne_nil h) (Nat.le_max_right _ _)
  rw [seqSim_kronecker_eq_lcsLength_div, le_sub_iff_add_le, ← add_div, div_le_one hpos]
  rcases hsub with h12 | h21
  · have hlcs : lcsLength s₁ s₂ ≤ s₁.length := lcsLength_le_left s₁ s₂
    have hed : editDist Costs.unit s₁ s₂ ≤ s₂.length - s₁.length :=
      editDist_unit_le_sub_of_sublist h12
    have hlen : s₁.length ≤ s₂.length := h12.length_le
    have hnat : lcsLength s₁ s₂ + editDist Costs.unit s₁ s₂ ≤ max s₁.length s₂.length := by omega
    exact_mod_cast hnat
  · have hlcs : lcsLength s₁ s₂ ≤ s₂.length := lcsLength_le_right s₁ s₂
    have hed : editDist Costs.unit s₁ s₂ ≤ s₁.length - s₂.length := by
      rw [editDist_unit_comm]
      exact editDist_unit_le_sub_of_sublist h21
    have hlen : s₂.length ≤ s₁.length := h21.length_le
    have hnat : lcsLength s₁ s₂ + editDist Costs.unit s₁ s₂ ≤ max s₁.length s₂.length := by omega
    exact_mod_cast hnat

/-- Witness for `main.tex:986-988`: on `[false, true]` and `[true, false]`,
Algorithm 1 returns `1/2`, whereas `1 - d / max(|s₁|, |s₂|)` evaluates to `0` for both
standard Levenshtein distance (`Costs.unit`) and indel distance (`Costs.indel`). -/
theorem seqSim_kronecker_ne_one_sub_editDist_counterexample :
    seqSim (kroneckerSim (α := Bool)) [false, true] [true, false] = 1 / 2 ∧
      1 - (editDist Costs.unit [false, true] [true, false] : ℝ) /
          (max ([false, true] : List Bool).length ([true, false] : List Bool).length : ℝ) = 0 ∧
      1 - (editDist Costs.indel [false, true] [true, false] : ℝ) /
          (max ([false, true] : List Bool).length ([true, false] : List Bool).length : ℝ) = 0 := by
  have hlcs : lcsLength [false, true] [true, false] = 1 := by decide
  have hunit : editDist Costs.unit [false, true] [true, false] = 2 := by decide
  have hindel : editDist Costs.indel [false, true] [true, false] = 2 := by decide
  rw [seqSim_kronecker_eq_lcsLength_div, hlcs, hunit, hindel]
  norm_num

end EditDistanceBridge

end Papers.arxiv_2405_16792
