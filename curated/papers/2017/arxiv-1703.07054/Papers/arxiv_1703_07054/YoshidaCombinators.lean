module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucius Gregory Meredith, Michael Stay,
   "Name-free combinators for concurrency", arXiv:1703.07054v2, https://arxiv.org/abs/1703.07054v2.
   Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1703_07054.BarbedBisimulation
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Union
import Mathlib.Data.Multiset.AddSub

/-!
# Yoshida's Concurrent Combinator Calculus

This module formalizes Section 2.1 of L. G. Meredith and M. Stay, *Name-free combinators for
concurrency* (`arXiv:1703.07054v2`, `main.tex:296-392`), presenting Yoshida's original concurrent
combinator calculus: syntax, free and bound names, $\alpha$-equivalence, structural congruence,
rewrite rules, polarity preservation, observation relation, and $\mathcal{N}$-barbed bisimulation.

## Main definitions

- `YoshidaProc`: syntax of Yoshida's combinator processes parameterized over a name type `Name`.
- `yoshidaFreeNames`, `yoshidaAllNames`, `yoshidaBoundNames`: free, occurring, and bound names
  (`main.tex:325-342`).
- `YoshidaAlphaEq`: $\alpha$-equivalence (`main.tex:349-353`).
- `YoshidaStructCong`: structural congruence (`main.tex:355-361`).
- `YoshidaRed`: single-step reduction relation (`main.tex:363-381`).
- `YoshidaWellPolarized`: polarity annotations (`main.tex:384-391`).
- `YoshidaBarb`, `yoshidaBarbedSystem`, `yoshidaWeakBarbedBisim`: observation relation and
  $\mathcal{N}$-barbed bisimilarity (`main.tex:737-775`).

## Main results

- `yoshidaRed_preserves_polarity`: annotated polarities are preserved by reduction
  (`main.tex:390`).
- `yoshidaStructCong_atomic`: structural congruence preserves the multiset of top-level
  atomic combinators on `new`-free, replication-free processes.
- `yoshidaRed_atomicStep`: exact multiset-rewrite inversion for reductions of atomic processes.
-/

public section

namespace Papers.arxiv_1703_07054

universe u

/-- Syntax of Yoshida's concurrent combinator calculus parameterized by a type `Name` of channel
names (`main.tex:302-306`). -/
inductive YoshidaProc (Name : Type u) : Type u where
  /-- Inert process `0`. -/
  | zero : YoshidaProc Name
  /-- Message combinator `m(a, b)` carrying name `b` to channel `a`. -/
  | msg (a b : Name) : YoshidaProc Name
  /-- Duplicator combinator `d(a, b, c)`. -/
  | dup (a b c : Name) : YoshidaProc Name
  /-- Killer combinator `k(a)`. -/
  | kill (a : Name) : YoshidaProc Name
  /-- Forwarder combinator `fw(a, b)`. -/
  | fw (a b : Name) : YoshidaProc Name
  /-- Right binder combinator `b_r(a, b)`. -/
  | br (a b : Name) : YoshidaProc Name
  /-- Left binder combinator `b_l(a, b)`. -/
  | bl (a b : Name) : YoshidaProc Name
  /-- Synchronizer combinator `s(a, b, c)`. -/
  | sync (a b c : Name) : YoshidaProc Name
  /-- Fresh-name restriction `(new a) P`. -/
  | new (a : Name) (P : YoshidaProc Name) : YoshidaProc Name
  /-- Parallel composition `P | Q`. -/
  | par (P Q : YoshidaProc Name) : YoshidaProc Name
  /-- Replication `*P`. -/
  | rep (P : YoshidaProc Name) : YoshidaProc Name
  deriving DecidableEq

/-- Atomic (non-`zero`, non-`par`, non-`new`, non-`rep`) combinators in Yoshida's calculus. -/
inductive YoshidaAtom (Name : Type u) : Type u where
  /-- Message `m(a, b)`. -/
  | msg (a b : Name) : YoshidaAtom Name
  /-- Duplicator `d(a, b, c)`. -/
  | dup (a b c : Name) : YoshidaAtom Name
  /-- Killer `k(a)`. -/
  | kill (a : Name) : YoshidaAtom Name
  /-- Forwarder `fw(a, b)`. -/
  | fw (a b : Name) : YoshidaAtom Name
  /-- Right binder `b_r(a, b)`. -/
  | br (a b : Name) : YoshidaAtom Name
  /-- Left binder `b_l(a, b)`. -/
  | bl (a b : Name) : YoshidaAtom Name
  /-- Synchronizer `s(a, b, c)`. -/
  | sync (a b c : Name) : YoshidaAtom Name
  deriving DecidableEq

/-- Embed a `YoshidaAtom` back into `YoshidaProc`. -/
def YoshidaAtom.toProc {Name : Type u} : YoshidaAtom Name → YoshidaProc Name
  | .msg a b => .msg a b
  | .dup a b c => .dup a b c
  | .kill a => .kill a
  | .fw a b => .fw a b
  | .br a b => .br a b
  | .bl a b => .bl a b
  | .sync a b c => .sync a b c

section Atomic

variable {Name : Type u}

/-- Predicate asserting that a Yoshida process contains no `new` binders and no `*` replications. -/
def yoshidaIsAtomic : YoshidaProc Name → Prop
  | .zero => True
  | .msg _ _ => True
  | .dup _ _ _ => True
  | .kill _ => True
  | .fw _ _ => True
  | .br _ _ => True
  | .bl _ _ => True
  | .sync _ _ _ => True
  | .new _ _ => False
  | .par P Q => yoshidaIsAtomic P ∧ yoshidaIsAtomic Q
  | .rep _ => False

/-- `0` is atomic. -/
@[simp]
theorem yoshidaIsAtomic_zero : yoshidaIsAtomic (.zero : YoshidaProc Name) := by
  trivial

/-- `m(a, b)` is atomic. -/
@[simp]
theorem yoshidaIsAtomic_msg (a b : Name) : yoshidaIsAtomic (.msg a b) := by
  trivial

/-- `d(a, b, c)` is atomic. -/
@[simp]
theorem yoshidaIsAtomic_dup (a b c : Name) : yoshidaIsAtomic (.dup a b c) := by
  trivial

/-- `k(a)` is atomic. -/
@[simp]
theorem yoshidaIsAtomic_kill (a : Name) : yoshidaIsAtomic (.kill a) := by
  trivial

/-- `fw(a, b)` is atomic. -/
@[simp]
theorem yoshidaIsAtomic_fw (a b : Name) : yoshidaIsAtomic (.fw a b) := by
  trivial

/-- `b_r(a, b)` is atomic. -/
@[simp]
theorem yoshidaIsAtomic_br (a b : Name) : yoshidaIsAtomic (.br a b) := by
  trivial

/-- `b_l(a, b)` is atomic. -/
@[simp]
theorem yoshidaIsAtomic_bl (a b : Name) : yoshidaIsAtomic (.bl a b) := by
  trivial

/-- `s(a, b, c)` is atomic. -/
@[simp]
theorem yoshidaIsAtomic_sync (a b c : Name) : yoshidaIsAtomic (.sync a b c) := by
  trivial

/-- `P | Q` is atomic iff both `P` and `Q` are atomic. -/
@[simp]
theorem yoshidaIsAtomic_par (P Q : YoshidaProc Name) :
    yoshidaIsAtomic (.par P Q) ↔ yoshidaIsAtomic P ∧ yoshidaIsAtomic Q := by
  rfl

/-- `(new a) P` is not atomic. -/
@[simp]
theorem not_yoshidaIsAtomic_new (a : Name) (P : YoshidaProc Name) :
    ¬ yoshidaIsAtomic (.new a P) := by
  intro h; exact h

/-- `*P` is not atomic. -/
@[simp]
theorem not_yoshidaIsAtomic_rep (P : YoshidaProc Name) :
    ¬ yoshidaIsAtomic (.rep P) := by
  intro h; exact h

/-- Structural size of a Yoshida process (preserved by name renaming). -/
def yoshidaProcSize : YoshidaProc Name → ℕ
  | .zero => 1
  | .msg _ _ => 1
  | .dup _ _ _ => 1
  | .kill _ => 1
  | .fw _ _ => 1
  | .br _ _ => 1
  | .bl _ _ => 1
  | .sync _ _ _ => 1
  | .new _ P => yoshidaProcSize P + 1
  | .par P Q => yoshidaProcSize P + yoshidaProcSize Q + 1
  | .rep P => yoshidaProcSize P + 1

/-- Size of `(new a) P`. -/
@[simp] theorem yoshidaProcSize_new (a : Name) (P : YoshidaProc Name) :
    yoshidaProcSize (.new a P) = yoshidaProcSize P + 1 := by rfl

/-- Size of `P | Q`. -/
@[simp] theorem yoshidaProcSize_par (P Q : YoshidaProc Name) :
    yoshidaProcSize (.par P Q) = yoshidaProcSize P + yoshidaProcSize Q + 1 := by rfl

/-- Size of `*P`. -/
@[simp] theorem yoshidaProcSize_rep (P : YoshidaProc Name) :
    yoshidaProcSize (.rep P) = yoshidaProcSize P + 1 := by rfl

/-- Flattening a Yoshida process into its multiset of top-level atomic combinators (exact on
`yoshidaIsAtomic` processes). -/
def yoshidaAtomicFlat : YoshidaProc Name → Multiset (YoshidaAtom Name)
  | .zero => 0
  | .msg a b => {.msg a b}
  | .dup a b c => {.dup a b c}
  | .kill a => {.kill a}
  | .fw a b => {.fw a b}
  | .br a b => {.br a b}
  | .bl a b => {.bl a b}
  | .sync a b c => {.sync a b c}
  | .new _ _ => 0
  | .par P Q => yoshidaAtomicFlat P + yoshidaAtomicFlat Q
  | .rep _ => 0

/-- `yoshidaAtomicFlat` of `0`. -/
@[simp]
theorem yoshidaAtomicFlat_zero : yoshidaAtomicFlat (.zero : YoshidaProc Name) = 0 := by
  rfl

/-- `yoshidaAtomicFlat` of `m(a, b)`. -/
@[simp]
theorem yoshidaAtomicFlat_msg (a b : Name) :
    yoshidaAtomicFlat (.msg a b) = {.msg a b} := by
  rfl

/-- `yoshidaAtomicFlat` of `d(a, b, c)`. -/
@[simp]
theorem yoshidaAtomicFlat_dup (a b c : Name) :
    yoshidaAtomicFlat (.dup a b c) = {.dup a b c} := by
  rfl

/-- `yoshidaAtomicFlat` of `k(a)`. -/
@[simp]
theorem yoshidaAtomicFlat_kill (a : Name) :
    yoshidaAtomicFlat (.kill a) = {.kill a} := by
  rfl

/-- `yoshidaAtomicFlat` of `fw(a, b)`. -/
@[simp]
theorem yoshidaAtomicFlat_fw (a b : Name) :
    yoshidaAtomicFlat (.fw a b) = {.fw a b} := by
  rfl

/-- `yoshidaAtomicFlat` of `b_r(a, b)`. -/
@[simp]
theorem yoshidaAtomicFlat_br (a b : Name) :
    yoshidaAtomicFlat (.br a b) = {.br a b} := by
  rfl

/-- `yoshidaAtomicFlat` of `b_l(a, b)`. -/
@[simp]
theorem yoshidaAtomicFlat_bl (a b : Name) :
    yoshidaAtomicFlat (.bl a b) = {.bl a b} := by
  rfl

/-- `yoshidaAtomicFlat` of `s(a, b, c)`. -/
@[simp]
theorem yoshidaAtomicFlat_sync (a b c : Name) :
    yoshidaAtomicFlat (.sync a b c) = {.sync a b c} := by
  rfl

/-- `yoshidaAtomicFlat` of `P | Q`. -/
@[simp]
theorem yoshidaAtomicFlat_par (P Q : YoshidaProc Name) :
    yoshidaAtomicFlat (.par P Q) = yoshidaAtomicFlat P + yoshidaAtomicFlat Q := by
  rfl

/-- Exact multiset characterization of a single reduction step on an atomic Yoshida process. -/
def YoshidaAtomicStep (M₁ M₂ : Multiset (YoshidaAtom Name)) : Prop :=
  (∃ a b c x R, M₁ = {.dup a b c, .msg a x} + R ∧ M₂ = {.msg b x, .msg c x} + R) ∨
  (∃ a x R, M₁ = {.kill a, .msg a x} + R ∧ M₂ = R) ∨
  (∃ a b x R, M₁ = {.fw a b, .msg a x} + R ∧ M₂ = {.msg b x} + R) ∨
  (∃ a b x R, M₁ = {.br a b, .msg a x} + R ∧ M₂ = {.fw b x} + R) ∨
  (∃ a b x R, M₁ = {.bl a b, .msg a x} + R ∧ M₂ = {.fw x b} + R) ∨
  (∃ a b c x R, M₁ = {.sync a b c, .msg a x} + R ∧ M₂ = {.fw b c} + R)

/-- Reconstructing an atomic Yoshida process from a list of atoms. -/
def yoshidaOfList : List (YoshidaAtom Name) → YoshidaProc Name
  | [] => .zero
  | a :: l => .par a.toProc (yoshidaOfList l)

/-- `yoshidaOfList` always yields an atomic process. -/
theorem yoshidaIsAtomic_ofList (l : List (YoshidaAtom Name)) :
    yoshidaIsAtomic (yoshidaOfList l) := by
  induction l with
  | nil => exact yoshidaIsAtomic_zero
  | cons a l ih =>
    rw [yoshidaOfList, yoshidaIsAtomic_par]
    refine ⟨?_, ih⟩
    cases a <;> trivial

/-- Flattening `yoshidaOfList l` recovers the multiset `↑l`. -/
theorem yoshidaAtomicFlat_ofList (l : List (YoshidaAtom Name)) :
    yoshidaAtomicFlat (yoshidaOfList l) = (l : Multiset (YoshidaAtom Name)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [yoshidaOfList, yoshidaAtomicFlat_par, ih]
    cases a <;> simp [YoshidaAtom.toProc]

end Atomic

section Names

variable {Name : Type u} [DecidableEq Name]

/-- Free names `FN(P)` of a Yoshida combinator process (`main.tex:325-339`). -/
def yoshidaFreeNames : YoshidaProc Name → Finset Name
  | .zero => ∅
  | .msg a b => {a, b}
  | .dup a b c => {a, b, c}
  | .kill a => {a}
  | .fw a b => {a, b}
  | .br a b => {a, b}
  | .bl a b => {a, b}
  | .sync a b c => {a, b, c}
  | .new a P => (yoshidaFreeNames P).erase a
  | .par P Q => yoshidaFreeNames P ∪ yoshidaFreeNames Q
  | .rep P => yoshidaFreeNames P

/-- All names occurring (free or bound) in a Yoshida combinator process. -/
def yoshidaAllNames : YoshidaProc Name → Finset Name
  | .zero => ∅
  | .msg a b => {a, b}
  | .dup a b c => {a, b, c}
  | .kill a => {a}
  | .fw a b => {a, b}
  | .br a b => {a, b}
  | .bl a b => {a, b}
  | .sync a b c => {a, b, c}
  | .new a P => insert a (yoshidaAllNames P)
  | .par P Q => yoshidaAllNames P ∪ yoshidaAllNames Q
  | .rep P => yoshidaAllNames P

/-- Bound names `BN(P)` of a Yoshida combinator process (`main.tex:341-342`): names occurring in
`P` that are not free. -/
def yoshidaBoundNames (P : YoshidaProc Name) : Finset Name :=
  yoshidaAllNames P \ yoshidaFreeNames P

/-- Free names of `0`. -/
@[simp]
theorem yoshidaFreeNames_zero : yoshidaFreeNames (.zero : YoshidaProc Name) = ∅ := by
  rfl

/-- Free names of `m(a, b)`. -/
@[simp]
theorem yoshidaFreeNames_msg (a b : Name) :
    yoshidaFreeNames (.msg a b) = {a, b} := by
  rfl

/-- Free names of `k(a)`. -/
@[simp]
theorem yoshidaFreeNames_kill (a : Name) :
    yoshidaFreeNames (.kill a) = {a} := by
  rfl

/-- Free names of `fw(a, b)`. -/
@[simp]
theorem yoshidaFreeNames_fw (a b : Name) :
    yoshidaFreeNames (.fw a b) = {a, b} := by
  rfl

/-- Free names of `P | Q`. -/
@[simp]
theorem yoshidaFreeNames_par (P Q : YoshidaProc Name) :
    yoshidaFreeNames (.par P Q) = yoshidaFreeNames P ∪ yoshidaFreeNames Q := by
  rfl

/-- Free names of `(new a) P`. -/
@[simp]
theorem yoshidaFreeNames_new (a : Name) (P : YoshidaProc Name) :
    yoshidaFreeNames (.new a P) = (yoshidaFreeNames P).erase a := by
  rfl

/-- Free names of `*P`. -/
@[simp]
theorem yoshidaFreeNames_rep (P : YoshidaProc Name) :
    yoshidaFreeNames (.rep P) = yoshidaFreeNames P := by
  rfl

/-- Replace free occurrences of `x` by `y` in a Yoshida process (capture-avoiding when `y` does
not occur in the process). -/
def yoshidaReplaceFree (y x : Name) : YoshidaProc Name → YoshidaProc Name
  | .zero => .zero
  | .msg a b => .msg (if a = x then y else a) (if b = x then y else b)
  | .dup a b c =>
    .dup (if a = x then y else a) (if b = x then y else b) (if c = x then y else c)
  | .kill a => .kill (if a = x then y else a)
  | .fw a b => .fw (if a = x then y else a) (if b = x then y else b)
  | .br a b => .br (if a = x then y else a) (if b = x then y else b)
  | .bl a b => .bl (if a = x then y else a) (if b = x then y else b)
  | .sync a b c =>
    .sync (if a = x then y else a) (if b = x then y else b) (if c = x then y else c)
  | .new a P => if a = x then .new a P else .new a (yoshidaReplaceFree y x P)
  | .par P Q => .par (yoshidaReplaceFree y x P) (yoshidaReplaceFree y x Q)
  | .rep P => .rep (yoshidaReplaceFree y x P)

/-- `yoshidaReplaceFree` preserves `yoshidaProcSize`. -/
theorem yoshidaProcSize_replaceFree (y x : Name) (P : YoshidaProc Name) :
    yoshidaProcSize (yoshidaReplaceFree y x P) = yoshidaProcSize P := by
  induction P with
  | zero => rfl
  | msg _ _ => rfl
  | dup _ _ _ => rfl
  | kill _ => rfl
  | fw _ _ => rfl
  | br _ _ => rfl
  | bl _ _ => rfl
  | sync _ _ _ => rfl
  | new a P ih =>
    simp only [yoshidaReplaceFree]
    split_ifs <;> simp [yoshidaProcSize, ih]
  | par _ _ ih₁ ih₂ => simp [yoshidaReplaceFree, yoshidaProcSize, ih₁, ih₂]
  | rep _ ih => simp [yoshidaReplaceFree, yoshidaProcSize, ih]

/-- $\alpha$-equivalence on Yoshida's combinator processes (Definition 1, `main.tex:349-353`). -/
inductive YoshidaAlphaEq : YoshidaProc Name → YoshidaProc Name → Prop where
  | refl (P : YoshidaProc Name) : YoshidaAlphaEq P P
  | symm {P Q : YoshidaProc Name} : YoshidaAlphaEq P Q → YoshidaAlphaEq Q P
  | trans {P Q R : YoshidaProc Name} :
      YoshidaAlphaEq P Q → YoshidaAlphaEq Q R → YoshidaAlphaEq P R
  | new_rename {a b : Name} {P : YoshidaProc Name} (hb : b ∉ yoshidaAllNames P) :
      YoshidaAlphaEq (.new a P) (.new b (yoshidaReplaceFree b a P))
  | new_congr {a : Name} {P Q : YoshidaProc Name} :
      YoshidaAlphaEq P Q → YoshidaAlphaEq (.new a P) (.new a Q)
  | par_congr {P P' Q Q' : YoshidaProc Name} :
      YoshidaAlphaEq P P' → YoshidaAlphaEq Q Q' → YoshidaAlphaEq (.par P Q) (.par P' Q')
  | rep_congr {P Q : YoshidaProc Name} :
      YoshidaAlphaEq P Q → YoshidaAlphaEq (.rep P) (.rep Q)

/-- Structural congruence $\equiv$ on Yoshida's combinator processes (Definition 2,
`main.tex:355-361`): the least congruence containing $\alpha$-equivalence and the commutative
monoid laws for parallel composition `|` with identity `0`. -/
inductive YoshidaStructCong : YoshidaProc Name → YoshidaProc Name → Prop where
  | refl (P : YoshidaProc Name) : YoshidaStructCong P P
  | symm {P Q : YoshidaProc Name} : YoshidaStructCong P Q → YoshidaStructCong Q P
  | trans {P Q R : YoshidaProc Name} :
      YoshidaStructCong P Q → YoshidaStructCong Q R → YoshidaStructCong P R
  | of_alpha {P Q : YoshidaProc Name} : YoshidaAlphaEq P Q → YoshidaStructCong P Q
  | par_comm (P Q : YoshidaProc Name) : YoshidaStructCong (.par P Q) (.par Q P)
  | par_assoc (P Q R : YoshidaProc Name) :
      YoshidaStructCong (.par (.par P Q) R) (.par P (.par Q R))
  | par_zero (P : YoshidaProc Name) : YoshidaStructCong (.par P .zero) P
  | new_congr {a : Name} {P Q : YoshidaProc Name} :
      YoshidaStructCong P Q → YoshidaStructCong (.new a P) (.new a Q)
  | par_congr {P P' Q Q' : YoshidaProc Name} :
      YoshidaStructCong P P' → YoshidaStructCong Q Q' → YoshidaStructCong (.par P Q) (.par P' Q')
  | rep_congr {P Q : YoshidaProc Name} :
      YoshidaStructCong P Q → YoshidaStructCong (.rep P) (.rep Q)

/-- Left identity `0 | P ≡ P` for Yoshida structural congruence. -/
theorem YoshidaStructCong.zero_par (P : YoshidaProc Name) :
    YoshidaStructCong (.par .zero P) P :=
  .trans (.par_comm .zero P) (.par_zero P)

/-- Single-step reduction relation on Yoshida's combinator calculus (`main.tex:363-381`). -/
inductive YoshidaRed : YoshidaProc Name → YoshidaProc Name → Prop where
  /-- Duplicator rule: `d(a, b, c) | m(a, x) → m(b, x) | m(c, x)`. -/
  | dup (a b c x : Name) :
      YoshidaRed (.par (.dup a b c) (.msg a x)) (.par (.msg b x) (.msg c x))
  /-- Killer rule: `k(a) | m(a, x) → 0`. -/
  | kill (a x : Name) :
      YoshidaRed (.par (.kill a) (.msg a x)) .zero
  /-- Forwarder rule: `fw(a, b) | m(a, x) → m(b, x)`. -/
  | fw (a b x : Name) :
      YoshidaRed (.par (.fw a b) (.msg a x)) (.msg b x)
  /-- Right binder rule: `b_r(a, b) | m(a, x) → fw(b, x)`. -/
  | br (a b x : Name) :
      YoshidaRed (.par (.br a b) (.msg a x)) (.fw b x)
  /-- Left binder rule: `b_l(a, b) | m(a, x) → fw(x, b)`. -/
  | bl (a b x : Name) :
      YoshidaRed (.par (.bl a b) (.msg a x)) (.fw x b)
  /-- Synchronizer rule: `s(a, b, c) | m(a, x) → fw(b, c)`. -/
  | sync (a b c x : Name) :
      YoshidaRed (.par (.sync a b c) (.msg a x)) (.fw b c)
  /-- Replication unfolding: `*P → P | *P`. -/
  | rep (P : YoshidaProc Name) :
      YoshidaRed (.rep P) (.par P (.rep P))
  /-- Parallel context rule: `P → P' ⊢ P | Q → P' | Q`. -/
  | par {P P' Q : YoshidaProc Name} :
      YoshidaRed P P' → YoshidaRed (.par P Q) (.par P' Q)
  /-- Closure under structural congruence: `P ≡ P' ∧ P' → Q' ∧ Q' ≡ Q ⊢ P → Q`. -/
  | equiv {P P' Q' Q : YoshidaProc Name} :
      YoshidaStructCong P P' → YoshidaRed P' Q' → YoshidaStructCong Q' Q → YoshidaRed P Q

/-- `YoshidaAlphaEq` preserves `yoshidaIsAtomic` and is syntactic equality on atomic processes. -/
theorem yoshidaAlphaEq_atomic {P Q : YoshidaProc Name} (h : YoshidaAlphaEq P Q) :
    (yoshidaIsAtomic P ↔ yoshidaIsAtomic Q) ∧ (yoshidaIsAtomic P → P = Q) := by
  induction h with
  | refl _ => exact ⟨Iff.rfl, fun _ ↦ rfl⟩
  | symm _ ih => exact ⟨ih.1.symm, fun hQ ↦ (ih.2 (ih.1.2 hQ)).symm⟩
  | trans _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1, fun hP ↦ (ih₁.2 hP).trans (ih₂.2 (ih₁.1.1 hP))⟩
  | new_rename _ => exact ⟨Iff.rfl, fun h ↦ h.elim⟩
  | new_congr _ _ => exact ⟨Iff.rfl, fun h ↦ h.elim⟩
  | par_congr _ _ ih₁ ih₂ =>
    refine ⟨⟨fun ⟨h₁, h₂⟩ ↦ ⟨ih₁.1.1 h₁, ih₂.1.1 h₂⟩,
             fun ⟨h₁, h₂⟩ ↦ ⟨ih₁.1.2 h₁, ih₂.1.2 h₂⟩⟩, ?_⟩
    rintro ⟨h₁, h₂⟩
    rw [ih₁.2 h₁, ih₂.2 h₂]
  | rep_congr _ _ => exact ⟨Iff.rfl, fun h ↦ h.elim⟩

/-- Structural congruence preserves `yoshidaIsAtomic` and `yoshidaAtomicFlat` on atomic
processes. -/
theorem yoshidaStructCong_atomic {P Q : YoshidaProc Name} (h : YoshidaStructCong P Q) :
    (yoshidaIsAtomic P ↔ yoshidaIsAtomic Q) ∧
    (yoshidaIsAtomic P → yoshidaAtomicFlat P = yoshidaAtomicFlat Q) := by
  induction h with
  | refl _ => exact ⟨Iff.rfl, fun _ ↦ rfl⟩
  | symm _ ih => exact ⟨ih.1.symm, fun hQ ↦ (ih.2 (ih.1.2 hQ)).symm⟩
  | trans _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1, fun hP ↦ (ih₁.2 hP).trans (ih₂.2 (ih₁.1.1 hP))⟩
  | of_alpha ha =>
    have hA := yoshidaAlphaEq_atomic ha
    exact ⟨hA.1, fun hP ↦ congrArg yoshidaAtomicFlat (hA.2 hP)⟩
  | par_comm P Q =>
    exact ⟨⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁⟩⟩,
           fun _ ↦ add_comm (yoshidaAtomicFlat P) (yoshidaAtomicFlat Q)⟩
  | par_assoc P Q R =>
    exact ⟨⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨⟨h₁, h₂⟩, h₃⟩⟩,
           fun _ ↦ add_assoc (yoshidaAtomicFlat P) (yoshidaAtomicFlat Q) (yoshidaAtomicFlat R)⟩
  | par_zero P =>
    exact ⟨⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, yoshidaIsAtomic_zero⟩⟩,
           fun _ ↦ add_zero (yoshidaAtomicFlat P)⟩
  | new_congr _ _ => exact ⟨Iff.rfl, fun h ↦ h.elim⟩
  | par_congr _ _ ih₁ ih₂ =>
    refine ⟨⟨fun ⟨h₁, h₂⟩ ↦ ⟨ih₁.1.1 h₁, ih₂.1.1 h₂⟩,
             fun ⟨h₁, h₂⟩ ↦ ⟨ih₁.1.2 h₁, ih₂.1.2 h₂⟩⟩, ?_⟩
    rintro ⟨h₁, h₂⟩
    simp only [yoshidaAtomicFlat_par, ih₁.2 h₁, ih₂.2 h₂]
  | rep_congr _ _ => exact ⟨Iff.rfl, fun h ↦ h.elim⟩

/-- Single-step reduction preserves `yoshidaIsAtomic`. -/
theorem yoshidaRed_preserves_atomic {P Q : YoshidaProc Name} (h : YoshidaRed P Q)
    (hP : yoshidaIsAtomic P) : yoshidaIsAtomic Q := by
  induction h with
  | dup _ _ _ _ => exact ⟨yoshidaIsAtomic_msg _ _, yoshidaIsAtomic_msg _ _⟩
  | kill _ _ => exact yoshidaIsAtomic_zero
  | fw _ _ _ => exact yoshidaIsAtomic_msg _ _
  | br _ _ _ => exact yoshidaIsAtomic_fw _ _
  | bl _ _ _ => exact yoshidaIsAtomic_fw _ _
  | sync _ _ _ _ => exact yoshidaIsAtomic_fw _ _
  | rep _ => exact hP.elim
  | par _ ih => exact ⟨ih hP.1, hP.2⟩
  | equiv h₁ _ h₂ ih =>
    exact (yoshidaStructCong_atomic h₂).1.1 (ih ((yoshidaStructCong_atomic h₁).1.1 hP))

/-- Every reduction of an atomic Yoshida process induces a `YoshidaAtomicStep` on its top-level
atom multiset. -/
theorem yoshidaRed_atomicStep {P Q : YoshidaProc Name} (h : YoshidaRed P Q)
    (hP : yoshidaIsAtomic P) :
    YoshidaAtomicStep (yoshidaAtomicFlat P) (yoshidaAtomicFlat Q) := by
  induction h with
  | dup a b c x =>
    left
    refine ⟨a, b, c, x, 0, ?_, ?_⟩ <;> simp [yoshidaAtomicFlat]
  | kill a x =>
    right; left
    refine ⟨a, x, 0, ?_, ?_⟩ <;> simp [yoshidaAtomicFlat]
  | fw a b x =>
    right; right; left
    refine ⟨a, b, x, 0, ?_, ?_⟩ <;> simp [yoshidaAtomicFlat]
  | br a b x =>
    right; right; right; left
    refine ⟨a, b, x, 0, ?_, ?_⟩ <;> simp [yoshidaAtomicFlat]
  | bl a b x =>
    right; right; right; right; left
    refine ⟨a, b, x, 0, ?_, ?_⟩ <;> simp [yoshidaAtomicFlat]
  | sync a b c x =>
    right; right; right; right; right
    refine ⟨a, b, c, x, 0, ?_, ?_⟩ <;> simp [yoshidaAtomicFlat]
  | rep _ => exact hP.elim
  | @par P₁ P₁' Q₁ _ ih =>
    rcases ih hP.1 with
      ⟨a, b, c, x, R, h₁, h₂⟩ | ⟨a, x, R, h₁, h₂⟩ | ⟨a, b, x, R, h₁, h₂⟩ |
      ⟨a, b, x, R, h₁, h₂⟩ | ⟨a, b, x, R, h₁, h₂⟩ | ⟨a, b, c, x, R, h₁, h₂⟩
    · left
      exact ⟨a, b, c, x, R + yoshidaAtomicFlat Q₁,
        by simp [yoshidaAtomicFlat_par, h₁], by simp [yoshidaAtomicFlat_par, h₂]⟩
    · right; left
      exact ⟨a, x, R + yoshidaAtomicFlat Q₁,
        by simp [yoshidaAtomicFlat_par, h₁], by simp [yoshidaAtomicFlat_par, h₂]⟩
    · right; right; left
      exact ⟨a, b, x, R + yoshidaAtomicFlat Q₁,
        by simp [yoshidaAtomicFlat_par, h₁], by simp [yoshidaAtomicFlat_par, h₂]⟩
    · right; right; right; left
      exact ⟨a, b, x, R + yoshidaAtomicFlat Q₁,
        by simp [yoshidaAtomicFlat_par, h₁], by simp [yoshidaAtomicFlat_par, h₂]⟩
    · right; right; right; right; left
      exact ⟨a, b, x, R + yoshidaAtomicFlat Q₁,
        by simp [yoshidaAtomicFlat_par, h₁], by simp [yoshidaAtomicFlat_par, h₂]⟩
    · right; right; right; right; right
      exact ⟨a, b, c, x, R + yoshidaAtomicFlat Q₁,
        by simp [yoshidaAtomicFlat_par, h₁], by simp [yoshidaAtomicFlat_par, h₂]⟩
  | equiv h₁ hstep h₂ ih =>
    have hP' := (yoshidaStructCong_atomic h₁).1.1 hP
    have hQ' := yoshidaRed_preserves_atomic hstep hP'
    rw [(yoshidaStructCong_atomic h₁).2 hP, ← (yoshidaStructCong_atomic h₂).2 hQ']
    exact ih hP'

/-- Permuted lists yield structurally congruent Yoshida processes. -/
theorem yoshidaStructCong_ofList_perm {l₁ l₂ : List (YoshidaAtom Name)} (h : l₁.Perm l₂) :
    YoshidaStructCong (yoshidaOfList l₁) (yoshidaOfList l₂) := by
  induction h with
  | nil => exact .refl _
  | cons a _ ih => exact .par_congr (.refl _) ih
  | swap a b l =>
    refine .trans (.symm (.par_assoc _ _ _)) (.trans (.par_congr (.par_comm _ _) (.refl _))
      (.par_assoc _ _ _))
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Parallel composition of `yoshidaOfList` equals `yoshidaOfList` of list concatenation up to
structural congruence. -/
theorem yoshidaStructCong_ofList_append (l₁ l₂ : List (YoshidaAtom Name)) :
    YoshidaStructCong (.par (yoshidaOfList l₁) (yoshidaOfList l₂)) (yoshidaOfList (l₁ ++ l₂)) := by
  induction l₁ with
  | nil => exact .zero_par _
  | cons a l₁ ih =>
    exact .trans (.par_assoc _ _ _) (.par_congr (.refl _) ih)

/-- Every atomic Yoshida process is structurally congruent to `yoshidaOfList l` for some list `l`
representing its flattened multiset. -/
theorem yoshidaStructCong_exists_ofList {P : YoshidaProc Name} (hP : yoshidaIsAtomic P) :
    ∃ l : List (YoshidaAtom Name),
      (l : Multiset (YoshidaAtom Name)) = yoshidaAtomicFlat P ∧
      YoshidaStructCong P (yoshidaOfList l) := by
  induction P with
  | zero => exact ⟨[], rfl, .refl _⟩
  | msg a b => exact ⟨[.msg a b], by simp [yoshidaAtomicFlat], .symm (.par_zero _)⟩
  | dup a b c => exact ⟨[.dup a b c], by simp [yoshidaAtomicFlat], .symm (.par_zero _)⟩
  | kill a => exact ⟨[.kill a], by simp [yoshidaAtomicFlat], .symm (.par_zero _)⟩
  | fw a b => exact ⟨[.fw a b], by simp [yoshidaAtomicFlat], .symm (.par_zero _)⟩
  | br a b => exact ⟨[.br a b], by simp [yoshidaAtomicFlat], .symm (.par_zero _)⟩
  | bl a b => exact ⟨[.bl a b], by simp [yoshidaAtomicFlat], .symm (.par_zero _)⟩
  | sync a b c => exact ⟨[.sync a b c], by simp [yoshidaAtomicFlat], .symm (.par_zero _)⟩
  | new _ _ => exact hP.elim
  | rep _ => exact hP.elim
  | par P₁ P₂ ih₁ ih₂ =>
    rcases ih₁ hP.1 with ⟨l₁, hl₁, hcong₁⟩
    rcases ih₂ hP.2 with ⟨l₂, hl₂, hcong₂⟩
    refine ⟨l₁ ++ l₂, ?_, .trans (.par_congr hcong₁ hcong₂) (yoshidaStructCong_ofList_append _ _)⟩
    simp [yoshidaAtomicFlat_par, ← hl₁, ← hl₂]

/-- Two atomic Yoshida processes are structurally congruent iff they have the same flattened
multiset of top-level combinators. -/
theorem yoshidaStructCong_iff_atomicFlat {P Q : YoshidaProc Name}
    (hP : yoshidaIsAtomic P) (hQ : yoshidaIsAtomic Q) :
    YoshidaStructCong P Q ↔ yoshidaAtomicFlat P = yoshidaAtomicFlat Q := by
  refine ⟨(yoshidaStructCong_atomic · |>.2 hP), fun hflat ↦ ?_⟩
  rcases yoshidaStructCong_exists_ofList hP with ⟨l₁, hl₁, hc₁⟩
  rcases yoshidaStructCong_exists_ofList hQ with ⟨l₂, hl₂, hc₂⟩
  have hperm : l₁.Perm l₂ := Multiset.coe_eq_coe.mp (hl₁.trans (hflat.trans hl₂.symm))
  exact .trans hc₁ (.trans (yoshidaStructCong_ofList_perm hperm) (.symm hc₂))

/-- Converse of `yoshidaRed_atomicStep`: any `YoshidaAtomicStep` on `yoshidaAtomicFlat` arises
from a genuine `YoshidaRed` step. -/
theorem yoshidaRed_of_atomicStep {P Q : YoshidaProc Name}
    (hP : yoshidaIsAtomic P) (hQ : yoshidaIsAtomic Q)
    (hstep : YoshidaAtomicStep (yoshidaAtomicFlat P) (yoshidaAtomicFlat Q)) :
    YoshidaRed P Q := by
  have helper : ∀ (A B : YoshidaProc Name) (R : Multiset (YoshidaAtom Name)),
      yoshidaIsAtomic A → yoshidaIsAtomic B → YoshidaRed A B →
      yoshidaAtomicFlat P = yoshidaAtomicFlat A + R →
      yoshidaAtomicFlat Q = yoshidaAtomicFlat B + R →
      YoshidaRed P Q := by
    intro A B R hA hB hAB hPA hQB
    obtain ⟨l, rfl⟩ := Quotient.exists_rep R
    have hl := yoshidaIsAtomic_ofList l
    have hflat_l := yoshidaAtomicFlat_ofList l
    have hcP : YoshidaStructCong P (.par A (yoshidaOfList l)) := by
      rw [yoshidaStructCong_iff_atomicFlat hP ((yoshidaIsAtomic_par _ _).2 ⟨hA, hl⟩)]
      simpa [yoshidaAtomicFlat_par, hflat_l] using hPA
    have hcQ : YoshidaStructCong (.par B (yoshidaOfList l)) Q := by
      rw [yoshidaStructCong_iff_atomicFlat ((yoshidaIsAtomic_par _ _).2 ⟨hB, hl⟩) hQ]
      simpa [yoshidaAtomicFlat_par, hflat_l] using hQB.symm
    exact .equiv hcP (.par hAB) hcQ
  rcases hstep with
    ⟨a, b, c, x, R, h₁, h₂⟩ | ⟨a, x, R, h₁, h₂⟩ | ⟨a, b, x, R, h₁, h₂⟩ |
    ⟨a, b, x, R, h₁, h₂⟩ | ⟨a, b, x, R, h₁, h₂⟩ | ⟨a, b, c, x, R, h₁, h₂⟩
  · exact helper (.par (.dup a b c) (.msg a x)) (.par (.msg b x) (.msg c x)) R
      ((yoshidaIsAtomic_par _ _).2 ⟨yoshidaIsAtomic_dup _ _ _, yoshidaIsAtomic_msg _ _⟩)
      ((yoshidaIsAtomic_par _ _).2 ⟨yoshidaIsAtomic_msg _ _, yoshidaIsAtomic_msg _ _⟩)
      (.dup a b c x)
      (by simpa [yoshidaAtomicFlat] using h₁) (by simpa [yoshidaAtomicFlat] using h₂)
  · exact helper (.par (.kill a) (.msg a x)) .zero R
      ((yoshidaIsAtomic_par _ _).2 ⟨yoshidaIsAtomic_kill _, yoshidaIsAtomic_msg _ _⟩)
      yoshidaIsAtomic_zero (.kill a x)
      (by simpa [yoshidaAtomicFlat] using h₁) (by simpa [yoshidaAtomicFlat] using h₂)
  · exact helper (.par (.fw a b) (.msg a x)) (.msg b x) R
      ((yoshidaIsAtomic_par _ _).2 ⟨yoshidaIsAtomic_fw _ _, yoshidaIsAtomic_msg _ _⟩)
      (yoshidaIsAtomic_msg _ _) (.fw a b x)
      (by simpa [yoshidaAtomicFlat] using h₁) (by simpa [yoshidaAtomicFlat] using h₂)
  · exact helper (.par (.br a b) (.msg a x)) (.fw b x) R
      ((yoshidaIsAtomic_par _ _).2 ⟨yoshidaIsAtomic_br _ _, yoshidaIsAtomic_msg _ _⟩)
      (yoshidaIsAtomic_fw _ _) (.br a b x)
      (by simpa [yoshidaAtomicFlat] using h₁) (by simpa [yoshidaAtomicFlat] using h₂)
  · exact helper (.par (.bl a b) (.msg a x)) (.fw x b) R
      ((yoshidaIsAtomic_par _ _).2 ⟨yoshidaIsAtomic_bl _ _, yoshidaIsAtomic_msg _ _⟩)
      (yoshidaIsAtomic_fw _ _) (.bl a b x)
      (by simpa [yoshidaAtomicFlat] using h₁) (by simpa [yoshidaAtomicFlat] using h₂)
  · exact helper (.par (.sync a b c) (.msg a x)) (.fw b c) R
      ((yoshidaIsAtomic_par _ _).2 ⟨yoshidaIsAtomic_sync _ _ _, yoshidaIsAtomic_msg _ _⟩)
      (yoshidaIsAtomic_fw _ _) (.sync a b c x)
      (by simpa [yoshidaAtomicFlat] using h₁) (by simpa [yoshidaAtomicFlat] using h₂)

/-- `0` cannot reduce in Yoshida's calculus. -/
theorem not_yoshidaRed_zero (Q : YoshidaProc Name) : ¬ YoshidaRed .zero Q := by
  intro h
  have hstep := yoshidaRed_atomicStep h yoshidaIsAtomic_zero
  rcases hstep with
    ⟨_, _, _, _, _, h₁, _⟩ | ⟨_, _, _, h₁, _⟩ | ⟨_, _, _, _, h₁, _⟩ |
    ⟨_, _, _, _, h₁, _⟩ | ⟨_, _, _, _, h₁, _⟩ | ⟨_, _, _, _, _, h₁, _⟩ <;>
    simp [yoshidaAtomicFlat] at h₁

/-- A standalone message `m(a, b)` cannot reduce in Yoshida's calculus. -/
theorem not_yoshidaRed_msg (a b : Name) (Q : YoshidaProc Name) : ¬ YoshidaRed (.msg a b) Q := by
  intro h
  have hstep := yoshidaRed_atomicStep h (yoshidaIsAtomic_msg a b)
  have hcard : ∀ (A B : YoshidaAtom Name) (R : Multiset (YoshidaAtom Name)),
      ({.msg a b} : Multiset (YoshidaAtom Name)) ≠ {A, B} + R := by
    intro A B R heq
    have := congrArg Multiset.card heq
    simp at this
  rcases hstep with
    ⟨_, _, _, _, _, h₁, _⟩ | ⟨_, _, _, h₁, _⟩ | ⟨_, _, _, _, h₁, _⟩ |
    ⟨_, _, _, _, h₁, _⟩ | ⟨_, _, _, _, h₁, _⟩ | ⟨_, _, _, _, _, h₁, _⟩
  · exact hcard _ _ _ h₁
  · exact hcard _ _ _ h₁
  · exact hcard _ _ _ h₁
  · exact hcard _ _ _ h₁
  · exact hcard _ _ _ h₁
  · exact hcard _ _ _ h₁

/-- `m(a, b) | k(c)` with `c ≠ a` cannot reduce in Yoshida's calculus. -/
theorem not_yoshidaRed_msg_kill_ne {a b c : Name} (hne : c ≠ a) (Q : YoshidaProc Name) :
    ¬ YoshidaRed (.par (.msg a b) (.kill c)) Q := by
  intro h
  have hstep := yoshidaRed_atomicStep h
    ((yoshidaIsAtomic_par _ _).2 ⟨yoshidaIsAtomic_msg a b, yoshidaIsAtomic_kill c⟩)
  have hmem : ∀ (X : YoshidaAtom Name),
      X ∈ ({.msg a b, .kill c} : Multiset (YoshidaAtom Name)) →
      X = .msg a b ∨ X = .kill c := by
    intro X hX
    simpa [Multiset.mem_cons, Multiset.mem_singleton] using hX
  have hflat : yoshidaAtomicFlat (.par (.msg a b) (.kill c)) = {.msg a b, .kill c} := by
    simp [yoshidaAtomicFlat, Multiset.singleton_add]
  rw [hflat] at hstep
  rcases hstep with
    ⟨x, y, z, w, R, h₁, _⟩ | ⟨x, w, R, h₁, _⟩ | ⟨x, y, w, R, h₁, _⟩ |
    ⟨x, y, w, R, h₁, _⟩ | ⟨x, y, w, R, h₁, _⟩ | ⟨x, y, z, w, R, h₁, _⟩
  · have := hmem (.dup x y z) (by rw [h₁]; simp)
    rcases this with h | h <;> cases h
  · have hk := hmem (.kill x) (by rw [h₁]; simp)
    have hm := hmem (.msg x w) (by rw [h₁]; simp)
    rcases hk with h | h <;> [cases h; injection h with hxc]
    rcases hm with h | h <;> [injection h with hxa _; cases h]
    exact hne (hxc.symm.trans hxa)
  · have := hmem (.fw x y) (by rw [h₁]; simp)
    rcases this with h | h <;> cases h
  · have := hmem (.br x y) (by rw [h₁]; simp)
    rcases this with h | h <;> cases h
  · have := hmem (.bl x y) (by rw [h₁]; simp)
    rcases this with h | h <;> cases h
  · have := hmem (.sync x y z) (by rw [h₁]; simp)
    rcases this with h | h <;> cases h

/-! ### Polarity annotations and preservation (`main.tex:384-391`) -/

/-- Polarity environment assigning to each channel name whether it may be used in output (`+`)
and/or input (`-`) position (`main.tex:384-388`). -/
@[ext]
structure PolarityEnv (Name : Type u) where
  /-- Output capability (`+`) set. -/
  posSet : Set Name
  /-- Input capability (`-`) set. -/
  negSet : Set Name

/-- Output capability predicate `Γ.pos x`. -/
def PolarityEnv.pos {Name : Type u} (Γ : PolarityEnv Name) (x : Name) : Prop :=
  x ∈ Γ.posSet

/-- Input capability predicate `Γ.neg x`. -/
def PolarityEnv.neg {Name : Type u} (Γ : PolarityEnv Name) (x : Name) : Prop :=
  x ∈ Γ.negSet

/-- `PolarityEnv.pos` on `⟨s, t⟩`. -/
@[simp] theorem PolarityEnv.pos_mk {Name : Type u} (s t : Set Name) (x : Name) :
    (⟨s, t⟩ : PolarityEnv Name).pos x ↔ x ∈ s :=
  Iff.rfl

/-- `PolarityEnv.neg` on `⟨s, t⟩`. -/
@[simp] theorem PolarityEnv.neg_mk {Name : Type u} (s t : Set Name) (x : Name) :
    (⟨s, t⟩ : PolarityEnv Name).neg x ↔ x ∈ t :=
  Iff.rfl

/-- Polarity well-formedness for Yoshida combinators matching `main.tex:388`:
`m(a⁺, v±)`, `d(a⁻, b⁺, c⁺)`, `k(a⁻)`, `fw(a⁻, b⁺)`, `b_l(a⁻, b⁺)`, `b_r(a⁻, b⁻)`,
`s(a⁻, b⁻, c⁺)`. -/
def YoshidaWellPolarized (Γ : PolarityEnv Name) : YoshidaProc Name → Prop
  | .zero => True
  | .msg a v => Γ.pos a ∧ Γ.pos v ∧ Γ.neg v
  | .dup a b c => Γ.neg a ∧ Γ.pos b ∧ Γ.pos c
  | .kill a => Γ.neg a
  | .fw a b => Γ.neg a ∧ Γ.pos b
  | .br a b => Γ.neg a ∧ Γ.neg b
  | .bl a b => Γ.neg a ∧ Γ.pos b
  | .sync a b c => Γ.neg a ∧ Γ.neg b ∧ Γ.pos c
  | .new a P =>
    ∃ (pOut pIn : Prop),
      YoshidaWellPolarized
        ⟨{x | if x = a then pOut else Γ.pos x}, {x | if x = a then pIn else Γ.neg x}⟩ P
  | .par P Q => YoshidaWellPolarized Γ P ∧ YoshidaWellPolarized Γ Q
  | .rep P => YoshidaWellPolarized Γ P

private theorem yoshidaWellPolarized_congr_env {Γ₁ Γ₂ : PolarityEnv Name}
    {P : YoshidaProc Name}
    (hagree : ∀ x ∈ yoshidaAllNames P, (Γ₁.pos x ↔ Γ₂.pos x) ∧ (Γ₁.neg x ↔ Γ₂.neg x)) :
    YoshidaWellPolarized Γ₁ P ↔ YoshidaWellPolarized Γ₂ P := by
  induction P generalizing Γ₁ Γ₂ with
  | zero => exact Iff.rfl
  | msg x y =>
    have hx := hagree x (by simp [yoshidaAllNames])
    have hy := hagree y (by simp [yoshidaAllNames])
    simp [YoshidaWellPolarized, hx.1, hy.1, hy.2]
  | dup x y z =>
    have hx := hagree x (by simp [yoshidaAllNames])
    have hy := hagree y (by simp [yoshidaAllNames])
    have hz := hagree z (by simp [yoshidaAllNames])
    simp [YoshidaWellPolarized, hx.2, hy.1, hz.1]
  | kill x =>
    have hx := hagree x (by simp [yoshidaAllNames])
    simp [YoshidaWellPolarized, hx.2]
  | fw x y =>
    have hx := hagree x (by simp [yoshidaAllNames])
    have hy := hagree y (by simp [yoshidaAllNames])
    simp [YoshidaWellPolarized, hx.2, hy.1]
  | br x y =>
    have hx := hagree x (by simp [yoshidaAllNames])
    have hy := hagree y (by simp [yoshidaAllNames])
    simp [YoshidaWellPolarized, hx.2, hy.2]
  | bl x y =>
    have hx := hagree x (by simp [yoshidaAllNames])
    have hy := hagree y (by simp [yoshidaAllNames])
    simp [YoshidaWellPolarized, hx.2, hy.1]
  | sync x y z =>
    have hx := hagree x (by simp [yoshidaAllNames])
    have hy := hagree y (by simp [yoshidaAllNames])
    have hz := hagree z (by simp [yoshidaAllNames])
    simp [YoshidaWellPolarized, hx.2, hy.2, hz.1]
  | par R₁ R₂ ih₁ ih₂ =>
    simp only [YoshidaWellPolarized]
    exact and_congr
      (ih₁ (fun x hx ↦ hagree x (by simp [yoshidaAllNames, hx])))
      (ih₂ (fun x hx ↦ hagree x (by simp [yoshidaAllNames, hx])))
  | rep R ihR =>
    exact ihR (fun x hx ↦ hagree x (by simp [yoshidaAllNames, hx]))
  | new d R ihR =>
    refine exists₂_congr fun dOut dIn ↦ ihR fun x hx ↦ ?_
    by_cases hxd : x = d
    · subst hxd; simp
    · simp [hxd, hagree x (by simp [yoshidaAllNames, hx])]

private theorem yoshidaWellPolarized_replaceFree {Γ : PolarityEnv Name}
    {a b : Name} {P : YoshidaProc Name} {pOut pIn : Prop}
    (hb : b ∉ yoshidaAllNames P) :
    YoshidaWellPolarized
      ⟨{x | if x = b then pOut else Γ.pos x}, {x | if x = b then pIn else Γ.neg x}⟩
      (yoshidaReplaceFree b a P) ↔
    YoshidaWellPolarized
      ⟨{x | if x = a then pOut else Γ.pos x}, {x | if x = a then pIn else Γ.neg x}⟩ P := by
  induction P generalizing Γ with
  | zero => exact Iff.rfl
  | msg x y =>
    simp only [yoshidaAllNames, Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    simp only [yoshidaReplaceFree, YoshidaWellPolarized,
      PolarityEnv.pos_mk, PolarityEnv.neg_mk, Set.mem_ofPred_eq]
    split_ifs <;> simp_all
  | dup x y z =>
    simp only [yoshidaAllNames, Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    simp only [yoshidaReplaceFree, YoshidaWellPolarized,
      PolarityEnv.pos_mk, PolarityEnv.neg_mk, Set.mem_ofPred_eq]
    split_ifs <;> simp_all
  | kill x =>
    simp only [yoshidaAllNames, Finset.mem_singleton] at hb
    simp only [yoshidaReplaceFree, YoshidaWellPolarized,
      PolarityEnv.neg_mk, Set.mem_ofPred_eq]
    split_ifs <;> simp_all
  | fw x y =>
    simp only [yoshidaAllNames, Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    simp only [yoshidaReplaceFree, YoshidaWellPolarized,
      PolarityEnv.pos_mk, PolarityEnv.neg_mk, Set.mem_ofPred_eq]
    split_ifs <;> simp_all
  | br x y =>
    simp only [yoshidaAllNames, Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    simp only [yoshidaReplaceFree, YoshidaWellPolarized,
      PolarityEnv.neg_mk, Set.mem_ofPred_eq]
    split_ifs <;> simp_all
  | bl x y =>
    simp only [yoshidaAllNames, Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    simp only [yoshidaReplaceFree, YoshidaWellPolarized,
      PolarityEnv.pos_mk, PolarityEnv.neg_mk, Set.mem_ofPred_eq]
    split_ifs <;> simp_all
  | sync x y z =>
    simp only [yoshidaAllNames, Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    simp only [yoshidaReplaceFree, YoshidaWellPolarized,
      PolarityEnv.pos_mk, PolarityEnv.neg_mk, Set.mem_ofPred_eq]
    split_ifs <;> simp_all
  | par P Q ihP ihQ =>
    simp only [yoshidaAllNames, Finset.mem_union, not_or] at hb
    simp only [yoshidaReplaceFree, YoshidaWellPolarized, ihP hb.1, ihQ hb.2]
  | rep P ihP =>
    simp only [yoshidaAllNames] at hb
    simp only [yoshidaReplaceFree, YoshidaWellPolarized, ihP hb]
  | new c P ihP =>
    simp only [yoshidaAllNames, Finset.mem_insert, not_or] at hb
    by_cases hca : c = a
    · subst hca
      simp only [yoshidaReplaceFree, ↓reduceIte, YoshidaWellPolarized]
      refine exists₂_congr fun qOut qIn ↦ yoshidaWellPolarized_congr_env fun x hx ↦ ?_
      have hxb : x ≠ b := fun h ↦ hb.2 (h ▸ hx)
      by_cases hxc : x = c <;> simp [hxc, hxb]
    · simp only [yoshidaReplaceFree, hca, ↓reduceIte, YoshidaWellPolarized,
        PolarityEnv.pos_mk, PolarityEnv.neg_mk, Set.mem_ofPred_eq]
      refine exists₂_congr fun qOut qIn ↦ ?_
      let Γ' : PolarityEnv Name :=
        ⟨{x | if x = c then qOut else Γ.pos x}, {x | if x = c then qIn else Γ.neg x}⟩
      have hswap₁ :
          (⟨{x | if x = c then qOut else if x = b then pOut else Γ.pos x},
            {x | if x = c then qIn else if x = b then pIn else Γ.neg x}⟩ : PolarityEnv Name) =
          ⟨{x | if x = b then pOut else Γ'.pos x},
            {x | if x = b then pIn else Γ'.neg x}⟩ := by
        ext x
        · by_cases hxc : x = c <;> by_cases hxb : x = b <;> simp_all [Γ']
        · by_cases hxc : x = c <;> by_cases hxb : x = b <;> simp_all [Γ']
      have hswap₂ :
          (⟨{x | if x = c then qOut else if x = a then pOut else Γ.pos x},
            {x | if x = c then qIn else if x = a then pIn else Γ.neg x}⟩ : PolarityEnv Name) =
          ⟨{x | if x = a then pOut else Γ'.pos x},
            {x | if x = a then pIn else Γ'.neg x}⟩ := by
        ext x
        · by_cases hxc : x = c <;> by_cases hxa : x = a <;> simp_all [Γ']
        · by_cases hxc : x = c <;> by_cases hxa : x = a <;> simp_all [Γ']
      rw [hswap₁, hswap₂]
      exact @ihP Γ' hb.2

/-- Structural congruence preserves polarity well-formedness in Yoshida's calculus. -/
theorem yoshidaStructCong_preserves_polarity {Γ : PolarityEnv Name} {P Q : YoshidaProc Name}
    (h : YoshidaStructCong P Q) : YoshidaWellPolarized Γ P ↔ YoshidaWellPolarized Γ Q := by
  have hAlpha : ∀ {A B : YoshidaProc Name}, YoshidaAlphaEq A B →
      ∀ (Γ' : PolarityEnv Name), YoshidaWellPolarized Γ' A ↔ YoshidaWellPolarized Γ' B := by
    intro A B ha
    induction ha with
    | refl _ => intro _; exact Iff.rfl
    | symm _ ih => intro Γ'; exact (ih Γ').symm
    | trans _ _ ih₁ ih₂ => intro Γ'; exact (ih₁ Γ').trans (ih₂ Γ')
    | new_rename hb =>
      intro Γ'
      exact exists₂_congr fun pOut pIn ↦ (yoshidaWellPolarized_replaceFree hb).symm
    | new_congr _ ih =>
      intro Γ'
      exact exists₂_congr fun _ _ ↦ ih _
    | par_congr _ _ ih₁ ih₂ =>
      intro Γ'
      exact and_congr (ih₁ Γ') (ih₂ Γ')
    | rep_congr _ ih => intro Γ'; exact ih Γ'
  induction h generalizing Γ with
  | refl _ => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | of_alpha ha => exact hAlpha ha Γ
  | par_comm _ _ => exact and_comm
  | par_assoc _ _ _ => exact and_assoc
  | par_zero _ => exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, trivial⟩⟩
  | new_congr _ ih => exact exists₂_congr fun _ _ ↦ ih
  | par_congr _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | rep_congr _ ih => exact ih

/-- Annotated polarities are preserved by reduction in Yoshida's combinator calculus
(`main.tex:390`). -/
theorem yoshidaRed_preserves_polarity {Γ : PolarityEnv Name} {P Q : YoshidaProc Name}
    (h : YoshidaRed P Q) (hP : YoshidaWellPolarized Γ P) : YoshidaWellPolarized Γ Q := by
  induction h with
  | dup _ _ _ _ =>
    rcases hP with ⟨⟨_, hb, hc⟩, ⟨_, hx1, hx2⟩⟩
    exact ⟨⟨hb, hx1, hx2⟩, ⟨hc, hx1, hx2⟩⟩
  | kill _ _ => exact trivial
  | fw _ _ _ =>
    rcases hP with ⟨⟨_, hb⟩, ⟨_, hx1, hx2⟩⟩
    exact ⟨hb, hx1, hx2⟩
  | br _ _ _ =>
    rcases hP with ⟨⟨_, hb⟩, ⟨_, hx1, _⟩⟩
    exact ⟨hb, hx1⟩
  | bl _ _ _ =>
    rcases hP with ⟨⟨_, hb⟩, ⟨_, _, hx2⟩⟩
    exact ⟨hx2, hb⟩
  | sync _ _ _ _ =>
    rcases hP with ⟨⟨_, hb, hc⟩, _⟩
    exact ⟨hb, hc⟩
  | rep _ => exact ⟨hP, hP⟩
  | par _ ih => exact ⟨ih hP.1, hP.2⟩
  | equiv h₁ _ h₂ ih =>
    exact (yoshidaStructCong_preserves_polarity h₂).1
      (ih ((yoshidaStructCong_preserves_polarity h₁).1 hP))

/-! ### Observation relation and barbed bisimulation (`main.tex:737-775`) -/

/-- Observation relation `P ↓_N x` on Yoshida's combinator calculus parameterized by a name
equivalence `nameEq` (Definition 5, `main.tex:737-746`, plus standard restriction and
congruence closure). -/
inductive YoshidaBarb (nameEq : Name → Name → Prop) (N : Set Name) :
    YoshidaProc Name → Name → Prop where
  | out {x b y : Name} : y ∈ N → nameEq x y → YoshidaBarb nameEq N (.msg x b) x
  | parL {P Q : YoshidaProc Name} {x : Name} :
      YoshidaBarb nameEq N P x → YoshidaBarb nameEq N (.par P Q) x
  | parR {P Q : YoshidaProc Name} {x : Name} :
      YoshidaBarb nameEq N Q x → YoshidaBarb nameEq N (.par P Q) x
  | new {a x : Name} {P : YoshidaProc Name} :
      YoshidaBarb nameEq N P x → ¬ nameEq x a → YoshidaBarb nameEq N (.new a P) x
  | equiv {P Q : YoshidaProc Name} {x : Name} :
      YoshidaStructCong P Q → YoshidaBarb nameEq N Q x → YoshidaBarb nameEq N P x

/-- Exact characterization of barbs on atomic Yoshida processes. -/
theorem yoshidaBarb_atomic_iff {nameEq : Name → Name → Prop} {N : Set Name}
    {P : YoshidaProc Name} {x : Name} (hP : yoshidaIsAtomic P) :
    YoshidaBarb nameEq N P x ↔
      (∃ b, YoshidaAtom.msg x b ∈ yoshidaAtomicFlat P) ∧ (∃ y ∈ N, nameEq x y) := by
  constructor
  · intro h
    induction h with
    | @out x b y hy hxy =>
      exact ⟨⟨b, by simp [yoshidaAtomicFlat]⟩, ⟨y, hy, hxy⟩⟩
    | parL _ ih =>
      rcases ih hP.1 with ⟨⟨b, hb⟩, hN⟩
      exact ⟨⟨b, by simp [yoshidaAtomicFlat_par, hb]⟩, hN⟩
    | parR _ ih =>
      rcases ih hP.2 with ⟨⟨b, hb⟩, hN⟩
      exact ⟨⟨b, by simp [yoshidaAtomicFlat_par, hb]⟩, hN⟩
    | new _ _ _ => exact hP.elim
    | equiv hcong _ ih =>
      have hQ := (yoshidaStructCong_atomic hcong).1.1 hP
      rw [(yoshidaStructCong_atomic hcong).2 hP]
      exact ih hQ
  · rintro ⟨⟨b, hb⟩, ⟨y, hy, hxy⟩⟩
    rcases yoshidaStructCong_exists_ofList hP with ⟨l, hl, hcong⟩
    have hmem : YoshidaAtom.msg x b ∈ l := by
      rw [← Multiset.mem_coe, hl]
      exact hb
    have hlist : ∀ (l' : List (YoshidaAtom Name)),
        YoshidaAtom.msg x b ∈ l' → YoshidaBarb nameEq N (yoshidaOfList l') x := by
      intro l'
      induction l' with
      | nil => intro hm; cases hm
      | cons a tl ih =>
        intro hm
        rcases List.mem_cons.mp hm with rfl | htl
        · exact .parL (.out hy hxy)
        · exact .parR (ih htl)
    exact .equiv hcong (hlist l hmem)

/-- `0` has no barbs for any observation set `N`. -/
theorem not_yoshidaBarb_zero {nameEq : Name → Name → Prop} (N : Set Name) (x : Name) :
    ¬ YoshidaBarb nameEq N .zero x := by
  rw [yoshidaBarb_atomic_iff yoshidaIsAtomic_zero]
  simp [yoshidaAtomicFlat]

/-- No Yoshida process has an `∅`-barb. -/
theorem not_yoshidaBarb_empty {nameEq : Name → Name → Prop} (P : YoshidaProc Name) (x : Name) :
    ¬ YoshidaBarb nameEq ∅ P x := by
  intro h
  induction h with
  | out hy _ => exact Set.notMem_empty _ hy
  | parL _ ih => exact ih
  | parR _ ih => exact ih
  | new _ _ ih => exact ih
  | equiv _ _ ih => exact ih

/-- The barbed reduction system for Yoshida's combinator calculus (Definition 5 & Definition 6,
`main.tex:737-775`). -/
def yoshidaBarbedSystem (nameEq : Name → Name → Prop) : BarbedSystem (YoshidaProc Name) Name where
  redSet := {p | YoshidaRed p.1 p.2}
  barbSet := {t | YoshidaBarb nameEq t.1 t.2.1 t.2.2}

/-- Reduction relation of `yoshidaBarbedSystem`. -/
@[simp]
theorem yoshidaBarbedSystem_red (nameEq : Name → Name → Prop) (P Q : YoshidaProc Name) :
    (yoshidaBarbedSystem nameEq).red P Q ↔ YoshidaRed P Q := by
  rfl

/-- Observation relation of `yoshidaBarbedSystem`. -/
@[simp]
theorem yoshidaBarbedSystem_barb (nameEq : Name → Name → Prop) (N : Set Name)
    (P : YoshidaProc Name) (x : Name) :
    (yoshidaBarbedSystem nameEq).barb N P x ↔ YoshidaBarb nameEq N P x := by
  rfl

/-- Polarity well-formedness of `fw(a, b) | m(a, v)`. -/
theorem yoshidaWellPolarized_fw_msg {Γ : PolarityEnv Name} {a b v : Name}
    (haIn : Γ.neg a) (haOut : Γ.pos a) (hbOut : Γ.pos b) (hvOut : Γ.pos v) (hvIn : Γ.neg v) :
    YoshidaWellPolarized Γ (.par (.fw a b) (.msg a v)) :=
  ⟨⟨haIn, hbOut⟩, ⟨haOut, hvOut, hvIn⟩⟩

/-- `N`-barbed bisimilarity on Yoshida's combinator calculus (Definition 6, `main.tex:765-775`). -/
def yoshidaWeakBarbedBisim (nameEq : Name → Name → Prop) (N : Set Name)
    (P Q : YoshidaProc Name) : Prop :=
  (yoshidaBarbedSystem nameEq).BarbedBisimilar N P Q

/-- Characterization of `yoshidaWeakBarbedBisim` in terms of `yoshidaBarbedSystem`. -/
theorem yoshidaWeakBarbedBisim_iff {nameEq : Name → Name → Prop} {N : Set Name}
    {P Q : YoshidaProc Name} :
    yoshidaWeakBarbedBisim nameEq N P Q ↔ (yoshidaBarbedSystem nameEq).BarbedBisimilar N P Q := by
  rfl

/-- Structurally congruent Yoshida processes are `N`-barbed bisimilar. -/
theorem yoshidaWeakBarbedBisim_of_structCong {nameEq : Name → Name → Prop} (N : Set Name)
    {P Q : YoshidaProc Name} (h : YoshidaStructCong P Q) :
    yoshidaWeakBarbedBisim nameEq N P Q :=
  (yoshidaBarbedSystem nameEq).barbedBisimilar_of_equiv
    YoshidaStructCong.refl
    (fun _ _ h ↦ h.symm)
    (fun _ _ _ hPQ hstep ↦ .equiv hPQ.symm hstep (.refl _))
    (fun _ _ _ hPQ hbarb ↦ .equiv hPQ.symm hbarb)
    h

end Names

end Papers.arxiv_1703_07054
