module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodica Condurache, Catalin Dima, Madalina
   Jitaru, Youssouf Oualhadj, Nicolas Troquard, "Careful Autonomous Agents in Environments With
   Multiple Common Resources", arXiv:2207.09707, https://arxiv.org/abs/2207.09707, DOI:
   https://doi.org/10.4204/EPTCS.362.3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.StateTransition
public import Mathlib.Computability.TuringMachine.PostTuringMachine
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Simulation of Post–Turing Machines (`TM0`) by 3-Counter Minsky Machines

Internal simulation layer for Lemma 1 (`main.tex:726-728`). Provides:
1. A general halting-equivalence bisimulation lemma (`eval_dom_iff_of_sim`) for deterministic
   `StateTransition` systems.
2. Deterministic 3-counter Minsky machines (`Minsky3`) and a compilation (`compileTM0`) from any
   finite-alphabet `Turing.TM0.Machine` using base-`(|Γ| + 1)` encoding of both half-tapes.

## Main definitions

* `Papers.arxiv_2207_09707.Minsky3Instr`, `Minsky3`, `Minsky3.step`: deterministic 3-counter
  Minsky machines.
* `Papers.arxiv_2207_09707.M3State`, `compileTM0`, `encTM0Cfg`: compilation of a finite-alphabet
  Post–Turing machine `TM0.Machine` into a 3-counter Minsky machine.

## Main results

* `Papers.arxiv_2207_09707.eval_dom_iff_of_sim`: halting equivalence under forward simulation.
* `Papers.arxiv_2207_09707.eval_dom_tm0_iff_minsky3`: halting equivalence between `TM0.eval M l`
  and `compileTM0 M`.

## References

* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
* M. L. Minsky, *Recursive Unsolvability of Post's Problem of "Tag" and Other Topics in Theory of
  Turing Machines*, Annals of Mathematics 74(3), 1961, pp. 437–455.
-/

public section

namespace Papers.arxiv_2207_09707

open Relation Turing StateTransition

/-! ### Universal halting-equivalence bisimulation for deterministic transition systems -/

private def optIter {α : Type*} (f : α → Option α) : ℕ → α → Option α
  | 0, x => some x
  | n + 1, x => (f x).bind (optIter f n)

private theorem reaches_iff_exists_optIter {α : Type*} {f : α → Option α} {a b : α} :
    StateTransition.Reaches f a b ↔ ∃ n, optIter f n a = some b := by
  constructor
  · intro h
    induction h using ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rfl⟩
    | head hab _ ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, by simp [optIter, Option.mem_def.mp hab, hn]⟩
  · rintro ⟨n, hn⟩
    induction n generalizing a with
    | zero => cases hn; exact ReflTransGen.refl
    | succ n ih =>
      simp only [optIter] at hn
      cases hfa : f a with
      | none => simp [hfa] at hn
      | some a' =>
        simp only [hfa, Option.bind_some] at hn
        exact ReflTransGen.head (Option.mem_def.mpr hfa) (ih hn)

private theorem reaches₁_iff_exists_optIter {α : Type*} {f : α → Option α} {a b : α} :
    StateTransition.Reaches₁ f a b ↔ ∃ n, 0 < n ∧ optIter f n a = some b := by
  constructor
  · intro h
    induction h using TransGen.head_induction_on with
    | single hab =>
      exact ⟨1, Nat.one_pos, by simp [optIter, Option.mem_def.mp hab]⟩
    | head hab _ ih =>
      rcases ih with ⟨n, _, hn⟩
      exact ⟨n + 1, Nat.succ_pos _, by simp [optIter, Option.mem_def.mp hab, hn]⟩
  · rintro ⟨n, hpos, hn⟩
    cases n with
    | zero => omega
    | succ n =>
      simp only [optIter] at hn
      cases hfa : f a with
      | none => simp [hfa] at hn
      | some a' =>
        simp only [hfa, Option.bind_some] at hn
        exact TransGen.head' (Option.mem_def.mpr hfa) (reaches_iff_exists_optIter.mpr ⟨n, hn⟩)

private theorem optIter_sub_of_halted {α : Type*} {f : α → Option α} {a b c : α}
    (hb : f b = none) {m n : ℕ} (hn : optIter f n a = some b) (hm : optIter f m a = some c) :
    m ≤ n ∧ optIter f (n - m) c = some b := by
  induction m generalizing n a with
  | zero => cases hm; exact ⟨Nat.zero_le n, hn⟩
  | succ m ih =>
    simp only [optIter] at hm
    cases hfa : f a with
    | none => simp [hfa] at hm
    | some a' =>
      simp only [hfa, Option.bind_some] at hm
      cases n with
      | zero => cases hn; rw [hb] at hfa; cases hfa
      | succ n =>
        simp only [optIter, hfa, Option.bind_some] at hn
        obtain ⟨hle, hsub⟩ := ih hn hm
        exact ⟨Nat.succ_le_succ hle, by simpa using hsub⟩

/-- Halting equivalence between deterministic partial transition systems connected by a forward
multi-step simulation relation `R`. -/
theorem eval_dom_iff_of_sim {α β : Type*} {f : α → Option α} {g : β → Option β}
    (R : α → β → Prop)
    (hstep : ∀ a b a', R a b → f a = some a' →
      ∃ b', R a' b' ∧ StateTransition.Reaches₁ g b b')
    (hhalt : ∀ a b, R a b → f a = none →
      ∃ b', StateTransition.Reaches g b b' ∧ g b' = none) :
    ∀ a b, R a b → ((StateTransition.eval f a).Dom ↔ (StateTransition.eval g b).Dom) := by
  intro a b hab
  constructor
  · intro hdom
    obtain ⟨af, haf⟩ : ∃ af, af ∈ StateTransition.eval f a := ⟨_, Part.get_mem hdom⟩
    obtain ⟨hreach, hfn⟩ := StateTransition.mem_eval.mp haf
    have hsim : ∀ a₁ a₂, StateTransition.Reaches f a₁ a₂ → ∀ b₁, R a₁ b₁ →
        ∃ b₂, R a₂ b₂ ∧ StateTransition.Reaches g b₁ b₂ := by
      intro a₁ a₂ hr
      induction hr using ReflTransGen.head_induction_on with
      | refl => intro b₁ hb₁; exact ⟨b₁, hb₁, ReflTransGen.refl⟩
      | head ha₁ _ ih =>
        intro b₁ hb₁
        obtain ⟨b', hb', h1⟩ := hstep _ _ _ hb₁ (Option.mem_def.mp ha₁)
        obtain ⟨b₂, hb₂, h2⟩ := ih b' hb'
        exact ⟨b₂, hb₂, h1.to_reflTransGen.trans h2⟩
    obtain ⟨bf, hbf, hgb⟩ := hsim a af hreach b hab
    obtain ⟨bh, hbh, hgn⟩ := hhalt af bf hbf hfn
    exact Part.dom_iff_mem.mpr ⟨bh, StateTransition.mem_eval.mpr ⟨hgb.trans hbh, hgn⟩⟩
  · intro hdom
    obtain ⟨bh, hbh⟩ : ∃ bh, bh ∈ StateTransition.eval g b := ⟨_, Part.get_mem hdom⟩
    obtain ⟨hreach, hgn⟩ := StateTransition.mem_eval.mp hbh
    obtain ⟨n, hn⟩ := reaches_iff_exists_optIter.mp hreach
    have haux : ∀ n a b, R a b → optIter g n b = some bh → (StateTransition.eval f a).Dom := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro a b hab hn
        cases hfa : f a with
        | none =>
          exact Part.dom_iff_mem.mpr ⟨a, StateTransition.mem_eval.mpr ⟨ReflTransGen.refl, hfa⟩⟩
        | some a' =>
          obtain ⟨b', hb', h1⟩ := hstep a b a' hab hfa
          obtain ⟨k, hkpos, hk⟩ := reaches₁_iff_exists_optIter.mp h1
          obtain ⟨hkn, hsub⟩ := optIter_sub_of_halted hgn hn hk
          have hdom' : (StateTransition.eval f a').Dom := ih (n - k) (by omega) a' b' hb' hsub
          obtain ⟨af, haf⟩ := Part.dom_iff_mem.mp hdom'
          obtain ⟨hr', hfn'⟩ := StateTransition.mem_eval.mp haf
          exact Part.dom_iff_mem.mpr ⟨af, StateTransition.mem_eval.mpr
            ⟨ReflTransGen.head (Option.mem_def.mpr hfa) hr', hfn'⟩⟩
    exact haux n a b hab hn

/-! ### Deterministic 3-counter Minsky machines -/

/-- Instructions of a deterministic 3-counter Minsky machine with finite control `Q`. -/
inductive Minsky3Instr (Q : Type*) where
  | halt
  | jmp (next : Q)
  | inc (c : Fin 3) (next : Q)
  | dec (c : Fin 3) (posNext zeroNext : Q)

/-- A deterministic 3-counter Minsky machine over control state type `Q`. -/
abbrev Minsky3 (Q : Type*) := Q → Minsky3Instr Q

/-- One-step deterministic transition function of a 3-counter Minsky machine. -/
def Minsky3.step {Q : Type*} (M : Minsky3 Q) : Q × (Fin 3 → ℕ) → Option (Q × (Fin 3 → ℕ))
  | (q, v) =>
    match M q with
    | .halt => none
    | .jmp next => some (next, v)
    | .inc c next => some (next, Function.update v c (v c + 1))
    | .dec c posNext zeroNext =>
      if v c = 0 then some (zeroNext, v)
      else some (posNext, Function.update v c (v c - 1))

theorem Minsky3.step_eq {Q : Type*} (M : Minsky3 Q) (q : Q) (v : Fin 3 → ℕ) :
    Minsky3.step M (q, v) =
      match M q with
      | .halt => none
      | .jmp next => some (next, v)
      | .inc c next => some (next, Function.update v c (v c + 1))
      | .dec c posNext zeroNext =>
        if v c = 0 then some (zeroNext, v)
        else some (posNext, Function.update v c (v c - 1)) := by rfl

/-! ### Compiling `TM0` to `Minsky3` -/

/-- Base `b = |Γ| + 1 ≥ 2` for little-endian encoding of half-tapes as natural numbers. -/
def tapeBase (Γ : Type*) [Fintype Γ] : ℕ := Fintype.card Γ + 1

private noncomputable def blankZeroEquiv (Γ : Type*) [Fintype Γ] [Inhabited Γ] :
    Γ ≃ Fin (Fintype.card Γ) := by
  classical
  let e := Fintype.equivFin Γ
  let z : Fin (Fintype.card Γ) := ⟨0, Fintype.card_pos⟩
  exact e.trans (Equiv.swap (e default) z)

section TM0ToMinsky3

variable {Γ Λ : Type*} [Fintype Γ] [Inhabited Γ] [Inhabited Λ]

theorem tapeBase_ge_two : 2 ≤ tapeBase Γ := by
  have hpos : 0 < Fintype.card Γ := Fintype.card_pos
  dsimp [tapeBase]; omega

/-- Numeric code for a tape symbol `a : Γ`, mapping `default` (blank) to `0`. -/
noncomputable def symCode (a : Γ) : ℕ := (blankZeroEquiv Γ a).val

theorem symCode_default : symCode (default : Γ) = 0 := by
  simp [symCode, blankZeroEquiv]

theorem symCode_lt_base (a : Γ) : symCode a < tapeBase Γ := by
  have hlt := (blankZeroEquiv Γ a).isLt
  dsimp [symCode, tapeBase]; omega

private noncomputable def symDecode (k : ℕ) : Γ :=
  if h : k < Fintype.card Γ then (blankZeroEquiv Γ).symm ⟨k, h⟩ else default

private theorem symDecode_symCode (a : Γ) : symDecode (symCode a) = a := by
  simp [symDecode, symCode]

/-- Little-endian base-`tapeBase Γ` encoding of a list of tape symbols (trailing blanks drop). -/
noncomputable def encList (l : List Γ) : ℕ :=
  l.foldr (fun a acc => symCode a + tapeBase Γ * acc) 0

theorem encList_nil : encList ([] : List Γ) = 0 := by rfl

theorem encList_cons (a : Γ) (l : List Γ) :
    encList (a :: l) = symCode a + tapeBase Γ * encList l := by rfl

theorem encList_eq_foldl_reverse (l : List Γ) :
    encList l = l.reverse.foldl (fun acc a => symCode a + tapeBase Γ * acc) 0 := by
  dsimp only [encList]
  rw [List.foldl_reverse]

private theorem encList_append_replicate_default (l : List Γ) (n : ℕ) :
    encList (l ++ List.replicate n default) = encList l := by
  induction l with
  | nil =>
    simp only [List.nil_append]
    induction n with
    | zero => rfl
    | succ n ih =>
      simp [List.replicate_succ, encList_cons, symCode_default, ih, encList_nil]
  | cons a l ih =>
    simp [List.cons_append, encList_cons, ih]

/-- Base-`tapeBase Γ` encoding of a `Turing.ListBlank Γ` half-tape. -/
noncomputable def encLB (lb : ListBlank Γ) : ℕ :=
  lb.liftOn encList fun _ _ ⟨_, h⟩ => by rw [h, encList_append_replicate_default]

theorem encLB_mk (l : List Γ) : encLB (ListBlank.mk l) = encList l := by rfl

private theorem encLB_cons (a : Γ) (lb : ListBlank Γ) :
    encLB (lb.cons a) = symCode a + tapeBase Γ * encLB lb := by
  refine ListBlank.induction_on lb fun _ => rfl

private theorem encLB_mod (lb : ListBlank Γ) :
    encLB lb % tapeBase Γ = symCode lb.head := by
  refine ListBlank.induction_on lb fun l => ?_
  cases l with
  | nil => simp [encLB_mk, encList_nil, symCode_default]
  | cons a l =>
    rw [encLB_mk, encList_cons, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (symCode_lt_base a)]
    rfl

private theorem encLB_div (lb : ListBlank Γ) :
    encLB lb / tapeBase Γ = encLB lb.tail := by
  refine ListBlank.induction_on lb fun l => ?_
  cases l with
  | nil => simp [encLB_mk, encList_nil]
  | cons a l =>
    have hbpos : 0 < tapeBase Γ := by have := tapeBase_ge_two (Γ := Γ); omega
    rw [encLB_mk, encList_cons, Nat.add_mul_div_left _ _ hbpos,
      Nat.div_eq_of_lt (symCode_lt_base a), Nat.zero_add]
    rfl

private def dirSrc : Dir → Fin 3
  | .left => 0
  | .right => 1

private def dirDst : Dir → Fin 3
  | .left => 1
  | .right => 0

/-- Finite control states of the 3-counter Minsky machine simulating a `TM0` machine. -/
inductive M3State (Γ Λ : Type*) (b : ℕ) where
  | main (q : Λ) (a : Γ)
  | halt
  | div (d : Dir) (q' : Λ) (a : Γ) (r : Fin b)
  | divInc (d : Dir) (q' : Λ) (a : Γ)
  | moveSrc (d : Dir) (q' : Λ) (a : Γ) (a' : Γ)
  | moveSrcInc (d : Dir) (q' : Λ) (a : Γ) (a' : Γ)
  | mul (d : Dir) (q' : Λ) (a : Γ) (a' : Γ)
  | mulInc (d : Dir) (q' : Λ) (a : Γ) (a' : Γ) (k : Fin b)
  | addCode (d : Dir) (q' : Λ) (a' : Γ) (k : Fin b)
  | moveDst (d : Dir) (q' : Λ) (a' : Γ)
  | moveDstInc (d : Dir) (q' : Λ) (a' : Γ)
  deriving DecidableEq

private def dirEquivBool : Dir ≃ Bool where
  toFun | .left => false | .right => true
  invFun | false => .left | true => .right
  left_inv d := by cases d <;> rfl
  right_inv b := by cases b <;> rfl

private local instance instFintypeDir : Fintype Dir := Fintype.ofEquiv Bool dirEquivBool.symm

private def m3StateEquiv (Γ Λ : Type*) (b : ℕ) :
    M3State Γ Λ b ≃
      ((Λ × Γ) ⊕ Unit) ⊕
      (((Dir × Λ × Γ × Fin b) ⊕ (Dir × Λ × Γ)) ⊕
       ((Dir × Λ × Γ × Γ) ⊕ (Dir × Λ × Γ × Γ))) ⊕
      (((Dir × Λ × Γ × Γ) ⊕ (Dir × Λ × Γ × Γ × Fin b)) ⊕
       ((Dir × Λ × Γ × Fin b) ⊕ ((Dir × Λ × Γ) ⊕ (Dir × Λ × Γ)))) where
  toFun
    | .main q a => Sum.inl (Sum.inl (q, a))
    | .halt => Sum.inl (Sum.inr ())
    | .div d q' a r => Sum.inr (Sum.inl (Sum.inl (Sum.inl (d, q', a, r))))
    | .divInc d q' a => Sum.inr (Sum.inl (Sum.inl (Sum.inr (d, q', a))))
    | .moveSrc d q' a a' => Sum.inr (Sum.inl (Sum.inr (Sum.inl (d, q', a, a'))))
    | .moveSrcInc d q' a a' => Sum.inr (Sum.inl (Sum.inr (Sum.inr (d, q', a, a'))))
    | .mul d q' a a' => Sum.inr (Sum.inr (Sum.inl (Sum.inl (d, q', a, a'))))
    | .mulInc d q' a a' k => Sum.inr (Sum.inr (Sum.inl (Sum.inr (d, q', a, a', k))))
    | .addCode d q' a' k => Sum.inr (Sum.inr (Sum.inr (Sum.inl (d, q', a', k))))
    | .moveDst d q' a' => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (d, q', a')))))
    | .moveDstInc d q' a' => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, q', a')))))
  invFun
    | Sum.inl (Sum.inl (q, a)) => .main q a
    | Sum.inl (Sum.inr ()) => .halt
    | Sum.inr (Sum.inl (Sum.inl (Sum.inl (d, q', a, r)))) => .div d q' a r
    | Sum.inr (Sum.inl (Sum.inl (Sum.inr (d, q', a)))) => .divInc d q' a
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl (d, q', a, a')))) => .moveSrc d q' a a'
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (d, q', a, a')))) => .moveSrcInc d q' a a'
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl (d, q', a, a')))) => .mul d q' a a'
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (d, q', a, a', k)))) => .mulInc d q' a a' k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (d, q', a', k)))) => .addCode d q' a' k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (d, q', a'))))) => .moveDst d q' a'
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, q', a'))))) => .moveDstInc d q' a'
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with (⟨_, _⟩ | ⟨⟩) | (((⟨_, _, _, _⟩ | ⟨_, _, _⟩) | (⟨_, _, _, _⟩ | ⟨_, _, _, _⟩)) |
      ((⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩) | (⟨_, _, _, _⟩ | (⟨_, _, _⟩ | ⟨_, _, _⟩)))) <;> rfl

omit [Fintype Γ] [Inhabited Γ] [Inhabited Λ] in
theorem finite_m3State [Finite Γ] [Finite Λ] (b : ℕ) : Finite (M3State Γ Λ b) := by
  have : Fintype Γ := Fintype.ofFinite Γ
  have : Fintype Λ := Fintype.ofFinite Λ
  exact (Fintype.ofEquiv _ (m3StateEquiv Γ Λ b).symm).finite

noncomputable instance [Fintype Λ] (b : ℕ) : Fintype (M3State Γ Λ b) :=
  @Fintype.ofFinite _ (finite_m3State b)

/-- Deterministic 3-counter Minsky machine simulating `M : TM0.Machine Γ Λ`. -/
noncomputable def compileTM0 (M : TM0.Machine Γ Λ) : Minsky3 (M3State Γ Λ (tapeBase Γ)) :=
  let b := tapeBase Γ
  have hb : 0 < b := by have := tapeBase_ge_two (Γ := Γ); omega
  fun
  | .main q a =>
    match M q a with
    | none => .jmp .halt
    | some (q', .write a') => .jmp (.main q' a')
    | some (q', .move d) => .jmp (.div d q' a ⟨0, hb⟩)
  | .halt => .halt
  | .div d q' a r =>
    if hr : r.val + 1 < b then
      .dec (dirSrc d) (.div d q' a ⟨r.val + 1, hr⟩) (.moveSrc d q' a (symDecode r.val))
    else
      .dec (dirSrc d) (.divInc d q' a) (.moveSrc d q' a (symDecode r.val))
  | .divInc d q' a => .inc 2 (.div d q' a ⟨0, hb⟩)
  | .moveSrc d q' a a' => .dec 2 (.moveSrcInc d q' a a') (.mul d q' a a')
  | .moveSrcInc d q' a a' => .inc (dirSrc d) (.moveSrc d q' a a')
  | .mul d q' a a' =>
    .dec (dirDst d) (.mulInc d q' a a' ⟨b - 1, by omega⟩)
      (.addCode d q' a' ⟨symCode a, symCode_lt_base a⟩)
  | .mulInc d q' a a' k =>
    if hk : k.val = 0 then .inc 2 (.mul d q' a a')
    else .inc 2 (.mulInc d q' a a' ⟨k.val - 1, by omega⟩)
  | .addCode d q' a' k =>
    if hk : k.val = 0 then .jmp (.moveDst d q' a')
    else .inc (dirDst d) (.addCode d q' a' ⟨k.val - 1, by omega⟩)
  | .moveDst d q' a' => .dec 2 (.moveDstInc d q' a') (.main q' a')
  | .moveDstInc d q' a' => .inc (dirDst d) (.moveDst d q' a')

private def mk3 (d : Dir) (s t u : ℕ) : Fin 3 → ℕ :=
  match d with
  | .left => ![s, t, u]
  | .right => ![t, s, u]

private theorem mk3_src (d : Dir) (s t u : ℕ) : mk3 d s t u (dirSrc d) = s := by
  cases d <;> rfl

private theorem mk3_dst (d : Dir) (s t u : ℕ) : mk3 d s t u (dirDst d) = t := by
  cases d <;> rfl

private theorem mk3_two (d : Dir) (s t u : ℕ) : mk3 d s t u 2 = u := by
  cases d <;> rfl

private theorem update_mk3_src (d : Dir) (s t u s' : ℕ) :
    Function.update (mk3 d s t u) (dirSrc d) s' = mk3 d s' t u := by
  funext i; cases d <;> fin_cases i <;> rfl

private theorem update_mk3_dst (d : Dir) (s t u t' : ℕ) :
    Function.update (mk3 d s t u) (dirDst d) t' = mk3 d s t' u := by
  funext i; cases d <;> fin_cases i <;> rfl

private theorem update_mk3_two (d : Dir) (s t u u' : ℕ) :
    Function.update (mk3 d s t u) 2 u' = mk3 d s t u' := by
  funext i; cases d <;> fin_cases i <;> rfl

private theorem compileTM0_div_reaches (M : TM0.Machine Γ Λ) (d : Dir) (q' : Λ) (a : Γ)
    (t : ℕ) :
    ∀ x qacc (r : Fin (tapeBase Γ)),
      StateTransition.Reaches₁ (Minsky3.step (compileTM0 M))
        (.div d q' a r, mk3 d x t qacc)
        (.moveSrc d q' a (symDecode ((x + r.val) % tapeBase Γ)),
          mk3 d 0 t (qacc + (x + r.val) / tapeBase Γ)) := by
  intro x
  induction x with
  | zero =>
    intro qacc r
    have hmod : (0 + r.val) % tapeBase Γ = r.val := by simp [Nat.mod_eq_of_lt r.isLt]
    have hdiv : (0 + r.val) / tapeBase Γ = 0 := by simp [Nat.div_eq_of_lt r.isLt]
    rw [hmod, hdiv, Nat.add_zero]
    refine TransGen.single ?_
    change Minsky3.step (compileTM0 M) (.div d q' a r, mk3 d 0 t qacc) = some _
    simp only [Minsky3.step, compileTM0]
    split_ifs <;> simp [mk3_src]
  | succ x ih =>
    intro qacc r
    by_cases hr : r.val + 1 < tapeBase Γ
    · have h1 : (.div d q' a ⟨r.val + 1, hr⟩, mk3 d x t qacc) ∈
          Minsky3.step (compileTM0 M) (.div d q' a r, mk3 d (x + 1) t qacc) := by
        change Minsky3.step (compileTM0 M) _ = some _
        simp [Minsky3.step, compileTM0, hr, mk3_src, update_mk3_src]
      have h2 := ih qacc ⟨r.val + 1, hr⟩
      have hsum : x + (r.val + 1) = x + 1 + r.val := by omega
      rw [hsum] at h2
      exact TransGen.head h1 h2
    · have hrb : r.val + 1 = tapeBase Γ := by omega
      have hb0 : 0 < tapeBase Γ := by have := tapeBase_ge_two (Γ := Γ); omega
      have h1 : (.divInc d q' a, mk3 d x t qacc) ∈
          Minsky3.step (compileTM0 M) (.div d q' a r, mk3 d (x + 1) t qacc) := by
        change Minsky3.step (compileTM0 M) _ = some _
        simp [Minsky3.step, compileTM0, hr, mk3_src, update_mk3_src]
      have h2 : (.div d q' a ⟨0, hb0⟩, mk3 d x t (qacc + 1)) ∈
          Minsky3.step (compileTM0 M) (.divInc d q' a, mk3 d x t qacc) := by
        change Minsky3.step (compileTM0 M) _ = some _
        simp [Minsky3.step, compileTM0, mk3_two, update_mk3_two]
      have h3 := ih (qacc + 1) ⟨0, hb0⟩
      have hmod : (x + 0) % tapeBase Γ = (x + 1 + r.val) % tapeBase Γ := by
        rw [Nat.add_zero, show x + 1 + r.val = x + tapeBase Γ by omega, Nat.add_mod_right]
      have hdiv : qacc + 1 + (x + 0) / tapeBase Γ = qacc + (x + 1 + r.val) / tapeBase Γ := by
        simp only [Nat.add_zero]
        rw [show x + 1 + r.val = x + tapeBase Γ by omega, Nat.add_div_right _ hb0]
        omega
      rw [hmod, hdiv] at h3
      exact TransGen.head h1 (TransGen.head h2 h3)

private theorem compileTM0_moveSrc_reaches (M : TM0.Machine Γ Λ) (d : Dir) (q' : Λ) (a a' : Γ)
    (t : ℕ) :
    ∀ u s, StateTransition.Reaches₁ (Minsky3.step (compileTM0 M))
      (.moveSrc d q' a a', mk3 d s t u) (.mul d q' a a', mk3 d (s + u) t 0) := by
  intro u
  induction u with
  | zero =>
    intro s
    refine TransGen.single ?_
    change Minsky3.step (compileTM0 M) _ = some _
    simp [Minsky3.step, compileTM0, mk3_two]
  | succ u ih =>
    intro s
    have h1 : (.moveSrcInc d q' a a', mk3 d s t u) ∈
        Minsky3.step (compileTM0 M) (.moveSrc d q' a a', mk3 d s t (u + 1)) := by
      change Minsky3.step (compileTM0 M) _ = some _
      simp [Minsky3.step, compileTM0, mk3_two, update_mk3_two]
    have h2 : (.moveSrc d q' a a', mk3 d (s + 1) t u) ∈
        Minsky3.step (compileTM0 M) (.moveSrcInc d q' a a', mk3 d s t u) := by
      change Minsky3.step (compileTM0 M) _ = some _
      simp [Minsky3.step, compileTM0, mk3_src, update_mk3_src]
    have h3 := ih (s + 1)
    rw [show s + 1 + u = s + (u + 1) by omega] at h3
    exact TransGen.head h1 (TransGen.head h2 h3)

private theorem compileTM0_mulInc_reaches (M : TM0.Machine Γ Λ) (d : Dir) (q' : Λ) (a a' : Γ)
    (s t : ℕ) :
    ∀ (k : Fin (tapeBase Γ)) u,
      StateTransition.Reaches₁ (Minsky3.step (compileTM0 M))
        (.mulInc d q' a a' k, mk3 d s t u) (.mul d q' a a', mk3 d s t (u + k.val + 1)) := by
  intro ⟨k, hk⟩
  induction k with
  | zero =>
    intro u
    refine TransGen.single ?_
    change Minsky3.step (compileTM0 M) _ = some _
    simp [Minsky3.step, compileTM0, mk3_two, update_mk3_two]
  | succ k ih =>
    intro u
    have h1 : (.mulInc d q' a a' ⟨k, by omega⟩, mk3 d s t (u + 1)) ∈
        Minsky3.step (compileTM0 M) (.mulInc d q' a a' ⟨k + 1, hk⟩, mk3 d s t u) := by
      change Minsky3.step (compileTM0 M) _ = some _
      simp [Minsky3.step, compileTM0, mk3_two, update_mk3_two]
    have h2 := ih (by omega) (u + 1)
    rw [show u + 1 + k + 1 = u + (k + 1) + 1 by omega] at h2
    exact TransGen.head h1 h2

private theorem compileTM0_mul_reaches (M : TM0.Machine Γ Λ) (d : Dir) (q' : Λ) (a a' : Γ)
    (s : ℕ) :
    ∀ t u, StateTransition.Reaches₁ (Minsky3.step (compileTM0 M))
      (.mul d q' a a', mk3 d s t u)
      (.addCode d q' a' ⟨symCode a, symCode_lt_base a⟩, mk3 d s 0 (u + tapeBase Γ * t)) := by
  intro t
  induction t with
  | zero =>
    intro u
    refine TransGen.single ?_
    change Minsky3.step (compileTM0 M) _ = some _
    simp [Minsky3.step, compileTM0, mk3_dst]
  | succ t ih =>
    intro u
    have hb : 0 < tapeBase Γ := by have := tapeBase_ge_two (Γ := Γ); omega
    have h1 : (.mulInc d q' a a' ⟨tapeBase Γ - 1, by omega⟩, mk3 d s t u) ∈
        Minsky3.step (compileTM0 M) (.mul d q' a a', mk3 d s (t + 1) u) := by
      change Minsky3.step (compileTM0 M) _ = some _
      simp [Minsky3.step, compileTM0, mk3_dst, update_mk3_dst]
    have h2 := compileTM0_mulInc_reaches M d q' a a' s t ⟨tapeBase Γ - 1, by omega⟩ u
    rw [show u + (tapeBase Γ - 1) + 1 = u + tapeBase Γ by omega] at h2
    have h3 := ih (u + tapeBase Γ)
    rw [show u + tapeBase Γ + tapeBase Γ * t = u + tapeBase Γ * (t + 1) by ring] at h3
    exact TransGen.head h1 (h2.trans h3)

private theorem compileTM0_addCode_reaches (M : TM0.Machine Γ Λ) (d : Dir) (q' : Λ) (a' : Γ)
    (s u : ℕ) :
    ∀ (k : Fin (tapeBase Γ)) t,
      StateTransition.Reaches₁ (Minsky3.step (compileTM0 M))
        (.addCode d q' a' k, mk3 d s t u) (.moveDst d q' a', mk3 d s (t + k.val) u) := by
  intro ⟨k, hk⟩
  induction k with
  | zero =>
    intro t
    refine TransGen.single ?_
    change Minsky3.step (compileTM0 M) _ = some _
    simp [Minsky3.step, compileTM0]
  | succ k ih =>
    intro t
    have h1 : (.addCode d q' a' ⟨k, by omega⟩, mk3 d s (t + 1) u) ∈
        Minsky3.step (compileTM0 M) (.addCode d q' a' ⟨k + 1, hk⟩, mk3 d s t u) := by
      change Minsky3.step (compileTM0 M) _ = some _
      simp [Minsky3.step, compileTM0, mk3_dst, update_mk3_dst]
    have h2 := ih (by omega) (t + 1)
    rw [show t + 1 + k = t + (k + 1) by omega] at h2
    exact TransGen.head h1 h2

private theorem compileTM0_moveDst_reaches (M : TM0.Machine Γ Λ) (d : Dir) (q' : Λ) (a' : Γ)
    (s : ℕ) :
    ∀ u t, StateTransition.Reaches₁ (Minsky3.step (compileTM0 M))
      (.moveDst d q' a', mk3 d s t u) (.main q' a', mk3 d s (t + u) 0) := by
  intro u
  induction u with
  | zero =>
    intro t
    refine TransGen.single ?_
    change Minsky3.step (compileTM0 M) _ = some _
    simp [Minsky3.step, compileTM0, mk3_two]
  | succ u ih =>
    intro t
    have h1 : (.moveDstInc d q' a', mk3 d s t u) ∈
        Minsky3.step (compileTM0 M) (.moveDst d q' a', mk3 d s t (u + 1)) := by
      change Minsky3.step (compileTM0 M) _ = some _
      simp [Minsky3.step, compileTM0, mk3_two, update_mk3_two]
    have h2 : (.moveDst d q' a', mk3 d s (t + 1) u) ∈
        Minsky3.step (compileTM0 M) (.moveDstInc d q' a', mk3 d s t u) := by
      change Minsky3.step (compileTM0 M) _ = some _
      simp [Minsky3.step, compileTM0, mk3_dst, update_mk3_dst]
    have h3 := ih (t + 1)
    rw [show t + 1 + u = t + (u + 1) by omega] at h3
    exact TransGen.head h1 (TransGen.head h2 h3)

/-- Encoding of a `TM0.Cfg Γ Λ` as a 3-counter Minsky configuration. -/
noncomputable def encTM0Cfg (c : TM0.Cfg Γ Λ) :
    M3State Γ Λ (tapeBase Γ) × (Fin 3 → ℕ) :=
  (.main c.q c.Tape.head, ![encLB c.Tape.left, encLB c.Tape.right, 0])

theorem encTM0Cfg_init (l : List Γ) :
    encTM0Cfg (Λ := Λ) (TM0.init l) =
      (.main default l.headI, ![0, encList l.tail, 0]) := by
  simp [encTM0Cfg, TM0.init, Tape.mk₁, Tape.mk₂, encLB_mk, encList_nil]

/-- Halting equivalence between `TM0.eval M l` and `compileTM0 M`. -/
theorem eval_dom_tm0_iff_minsky3 (M : TM0.Machine Γ Λ) (l : List Γ) :
    (TM0.eval M l).Dom ↔
      (StateTransition.eval (Minsky3.step (compileTM0 M)) (encTM0Cfg (TM0.init l))).Dom := by
  rw [TM0.eval, Part.map_Dom]
  refine eval_dom_iff_of_sim (fun c cfg => cfg = encTM0Cfg c) ?_ ?_ (TM0.init l) _ rfl
  · rintro ⟨q, T⟩ _ c' rfl hstep
    simp only [TM0.step, Option.map_eq_some_iff] at hstep
    rcases hstep with ⟨⟨q', stmt⟩, hM, rfl⟩
    refine ⟨encTM0Cfg _, rfl, ?_⟩
    cases stmt with
    | write a' =>
      refine TransGen.single ?_
      change Minsky3.step (compileTM0 M) _ = some _
      simp [encTM0Cfg, Minsky3.step, compileTM0, hM, Tape.write]
    | move d =>
      have hb0 : 0 < tapeBase Γ := by have := tapeBase_ge_two (Γ := Γ); omega
      have h0 : (.div d q' T.head ⟨0, hb0⟩, ![encLB T.left, encLB T.right, 0]) ∈
          Minsky3.step (compileTM0 M) (encTM0Cfg ⟨q, T⟩) := by
        change Minsky3.step (compileTM0 M) _ = some _
        simp [encTM0Cfg, Minsky3.step, compileTM0, hM]
      cases d with
      | left =>
        have h1 := compileTM0_div_reaches M .left q' T.head (encLB T.right)
          (encLB T.left) 0 ⟨0, hb0⟩
        simp only [Nat.add_zero, Nat.zero_add, encLB_mod, symDecode_symCode, encLB_div] at h1
        have h2 := compileTM0_moveSrc_reaches M .left q' T.head T.left.head (encLB T.right)
          (encLB T.left.tail) 0
        rw [Nat.zero_add] at h2
        have h3 := compileTM0_mul_reaches M .left q' T.head T.left.head (encLB T.left.tail)
          (encLB T.right) 0
        rw [Nat.zero_add] at h3
        have h4 := compileTM0_addCode_reaches M .left q' T.left.head (encLB T.left.tail)
          (tapeBase Γ * encLB T.right) ⟨symCode T.head, symCode_lt_base T.head⟩ 0
        rw [Nat.zero_add] at h4
        have h5 := compileTM0_moveDst_reaches M .left q' T.left.head (encLB T.left.tail)
          (tapeBase Γ * encLB T.right) (symCode T.head)
        have hfinal : (.main q' T.left.head,
            mk3 .left (encLB T.left.tail) (symCode T.head + tapeBase Γ * encLB T.right) 0) =
            encTM0Cfg ⟨q', T.move .left⟩ := by
          rcases T with ⟨hd, L, R⟩
          simp [encTM0Cfg, mk3, Tape.move, encLB_cons]
        rw [hfinal] at h5
        exact TransGen.head h0 ((((h1.trans h2).trans h3).trans h4).trans h5)
      | right =>
        have h1 := compileTM0_div_reaches M .right q' T.head (encLB T.left)
          (encLB T.right) 0 ⟨0, hb0⟩
        simp only [Nat.add_zero, Nat.zero_add, encLB_mod, symDecode_symCode, encLB_div] at h1
        have h2 := compileTM0_moveSrc_reaches M .right q' T.head T.right.head (encLB T.left)
          (encLB T.right.tail) 0
        rw [Nat.zero_add] at h2
        have h3 := compileTM0_mul_reaches M .right q' T.head T.right.head (encLB T.right.tail)
          (encLB T.left) 0
        rw [Nat.zero_add] at h3
        have h4 := compileTM0_addCode_reaches M .right q' T.right.head (encLB T.right.tail)
          (tapeBase Γ * encLB T.left) ⟨symCode T.head, symCode_lt_base T.head⟩ 0
        rw [Nat.zero_add] at h4
        have h5 := compileTM0_moveDst_reaches M .right q' T.right.head (encLB T.right.tail)
          (tapeBase Γ * encLB T.left) (symCode T.head)
        have hfinal : (.main q' T.right.head,
            mk3 .right (encLB T.right.tail) (symCode T.head + tapeBase Γ * encLB T.left) 0) =
            encTM0Cfg ⟨q', T.move .right⟩ := by
          rcases T with ⟨hd, L, R⟩
          simp [encTM0Cfg, mk3, Tape.move, encLB_cons]
        rw [hfinal] at h5
        exact TransGen.head h0 ((((h1.trans h2).trans h3).trans h4).trans h5)
  · rintro ⟨q, T⟩ _ rfl hhalt
    simp only [TM0.step, Option.map_eq_none_iff] at hhalt
    refine ⟨(.halt, ![encLB T.left, encLB T.right, 0]), ReflTransGen.single ?_, rfl⟩
    change Minsky3.step (compileTM0 M) _ = some _
    simp [encTM0Cfg, Minsky3.step, compileTM0, hhalt]

end TM0ToMinsky3

end Papers.arxiv_2207_09707
