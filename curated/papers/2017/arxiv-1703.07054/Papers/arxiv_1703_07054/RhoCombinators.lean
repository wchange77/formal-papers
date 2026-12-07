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
public import Papers.arxiv_1703_07054.YoshidaCombinators
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Union
import Mathlib.Data.Multiset.AddSub

/-!
# Reflective Higher-Order (RHO) Combinator Calculus

This module formalizes Section 2.2 of L. G. Meredith and M. Stay, *Name-free combinators for
concurrency* (`arXiv:1703.07054v2`, `main.tex:425-536`, `main.tex:582-602`, `main.tex:671-674`,
`main.tex:735-802`): the RHO combinator calculus, its structural congruence (including
$*(@(P)) \equiv P$), its reduction rules, the replication combinator $D(x,v,w)$ and its 3-step
unfolding theorem, name freshness via quoting depth, polarity preservation, the spontaneous
dereference-collapse theorem, and the strict variant omitting $*(@(P)) \equiv P$.

## Main definitions

- `RhoCombProc`, `RhoCombName`: mutually recursive processes and quoted names (`main.tex:449-455`).
- `RhoCombStructCong`, `RhoCombNameEq`: structural congruence with $*(@(P)) \equiv P$ and induced
  name equivalence (`main.tex:475-481`).
- `RhoCombRed`: single-step reduction rules (`main.tex:457-473`).
- `rhoDupRep`, `rhoRep`: the replication combinator $D(x,v,w)$ and $*_{(x,v,w)} P$
  (`main.tex:518-529`).
- `rhoCombNameLeft`, `rhoCombNameRight`: well-typed left/right fresh name constructors
  (`main.tex:585-602`).
- `RhoCombBarb`, `rhoCombBarbedSystem`, `rhoCombWeakBarbedBisim`: observation relation and
  $\mathcal{N}$-barbed bisimilarity (`main.tex:737-775`).
- `StrictRhoCombStructCong`, `StrictRhoCombRed`, `strictRhoCombBarbedSystem`: strict RHO
  combinator variant omitting $*(@(P)) \equiv P$.

## Main results

- `rhoRep_unfolds`: explicit 3-step replication unfolding
  $*_{(x,v,w)} P \Rightarrow *_{(x,v,w)} P \mid P$ (`main.tex:522-529`).
- `rhoComb_quote_not_mem_subNames`: $@P$ cannot occur as a sub-name of $P$ (`main.tex:590-592`).
- `rhoCombRed_deref_collapse`, `rhoCombRed_msg_quote_zero`: because $*(@(Q)) \equiv Q$ and
  $*(a) \mid \mathsf{m}(a,P) \to P$, every process $Q$ can consume any message on channel $@Q$
  (and in particular $\mathsf{m}(@0, P) \to P$).
- `rhoCombRed_flatQ`: quotient-multiset inversion characterizing all single-step RHO reductions.
- `strictRhoRep_unfolds`: replication still unfolds in 3 steps without $*(@(P)) \equiv P$.
- `strictRhoCombRed_preserves_derefFree`: without $*(@(P)) \equiv P$, dereference-free processes
  stay dereference-free under reduction (`main.tex:792-802`).
-/

public section

namespace Papers.arxiv_1703_07054

mutual
/-- Processes of the reflective higher-order (RHO) combinator calculus (`main.tex:449-455`). -/
inductive RhoCombProc : Type where
  /-- Inert process `0`. -/
  | zero : RhoCombProc
  /-- Message `m(a, P)` sending process `P` on channel `a`. -/
  | msg (a : RhoCombName) (P : RhoCombProc) : RhoCombProc
  /-- Duplicator `d(a, b, c)`. -/
  | dup (a b c : RhoCombName) : RhoCombProc
  /-- Killer `k(a)`. -/
  | kill (a : RhoCombName) : RhoCombProc
  /-- Forwarder `fw(a, b)`. -/
  | fw (a b : RhoCombName) : RhoCombProc
  /-- Right binder `b_r(a, b)`. -/
  | br (a b : RhoCombName) : RhoCombProc
  /-- Left binder `b_l(a, b)`. -/
  | bl (a b : RhoCombName) : RhoCombProc
  /-- Synchronizer `s(a, b, c)`. -/
  | sync (a b c : RhoCombName) : RhoCombProc
  /-- Unquote / dereference `*a`. -/
  | deref (a : RhoCombName) : RhoCombProc
  /-- Parallel composition `P | Q`. -/
  | par (P Q : RhoCombProc) : RhoCombProc
  deriving DecidableEq

/-- Names `@P` of the RHO combinator calculus (`main.tex:454`). -/
inductive RhoCombName : Type where
  /-- Quoted process `@P`. -/
  | quote (P : RhoCombProc) : RhoCombName
  deriving DecidableEq
end

/-- Extract the underlying process `P` from a quoted name `@P`. -/
def RhoCombName.unquote : RhoCombName → RhoCombProc
  | .quote P => P

/-- Unquoting `@P` returns `P`. -/
@[simp]
theorem RhoCombName.unquote_quote (P : RhoCombProc) : (RhoCombName.quote P).unquote = P := by
  rfl

/-- Quoting `a.unquote` recovers `a`. -/
@[simp]
theorem RhoCombName.quote_unquote (a : RhoCombName) : RhoCombName.quote a.unquote = a := by
  cases a; rfl

/-! ### Structural congruence and name equivalence (`main.tex:475-481`) -/

mutual
/-- Structural congruence $\equiv$ on RHO combinators (Definition 3, `main.tex:475-481`): the
least congruence satisfying the commutative monoid laws for `|` with identity `0`, and
$*(@(P)) \equiv P$. -/
inductive RhoCombStructCong : RhoCombProc → RhoCombProc → Prop where
  | refl (P : RhoCombProc) : RhoCombStructCong P P
  | symm {P Q : RhoCombProc} : RhoCombStructCong P Q → RhoCombStructCong Q P
  | trans {P Q R : RhoCombProc} :
      RhoCombStructCong P Q → RhoCombStructCong Q R → RhoCombStructCong P R
  | par_comm (P Q : RhoCombProc) : RhoCombStructCong (.par P Q) (.par Q P)
  | par_assoc (P Q R : RhoCombProc) :
      RhoCombStructCong (.par (.par P Q) R) (.par P (.par Q R))
  | par_zero (P : RhoCombProc) : RhoCombStructCong (.par P .zero) P
  | deref_quote (P : RhoCombProc) : RhoCombStructCong (.deref (.quote P)) P
  | par_congr {P P' Q Q' : RhoCombProc} :
      RhoCombStructCong P P' → RhoCombStructCong Q Q' → RhoCombStructCong (.par P Q) (.par P' Q')
  | msg_congr {a a' : RhoCombName} {P P' : RhoCombProc} :
      RhoCombNameEq a a' → RhoCombStructCong P P' → RhoCombStructCong (.msg a P) (.msg a' P')
  | dup_congr {a a' b b' c c' : RhoCombName} :
      RhoCombNameEq a a' → RhoCombNameEq b b' → RhoCombNameEq c c' →
      RhoCombStructCong (.dup a b c) (.dup a' b' c')
  | kill_congr {a a' : RhoCombName} :
      RhoCombNameEq a a' → RhoCombStructCong (.kill a) (.kill a')
  | fw_congr {a a' b b' : RhoCombName} :
      RhoCombNameEq a a' → RhoCombNameEq b b' → RhoCombStructCong (.fw a b) (.fw a' b')
  | br_congr {a a' b b' : RhoCombName} :
      RhoCombNameEq a a' → RhoCombNameEq b b' → RhoCombStructCong (.br a b) (.br a' b')
  | bl_congr {a a' b b' : RhoCombName} :
      RhoCombNameEq a a' → RhoCombNameEq b b' → RhoCombStructCong (.bl a b) (.bl a' b')
  | sync_congr {a a' b b' c c' : RhoCombName} :
      RhoCombNameEq a a' → RhoCombNameEq b b' → RhoCombNameEq c c' →
      RhoCombStructCong (.sync a b c) (.sync a' b' c')
  | deref_congr {a a' : RhoCombName} :
      RhoCombNameEq a a' → RhoCombStructCong (.deref a) (.deref a')

/-- Induced name equivalence $\equiv_N$ on RHO combinator names. -/
inductive RhoCombNameEq : RhoCombName → RhoCombName → Prop where
  | refl (a : RhoCombName) : RhoCombNameEq a a
  | symm {a b : RhoCombName} : RhoCombNameEq a b → RhoCombNameEq b a
  | trans {a b c : RhoCombName} : RhoCombNameEq a b → RhoCombNameEq b c → RhoCombNameEq a c
  | quote_congr {P Q : RhoCombProc} :
      RhoCombStructCong P Q → RhoCombNameEq (.quote P) (.quote Q)
end

/-- Left identity `0 | P ≡ P` for RHO combinator structural congruence. -/
theorem RhoCombStructCong.zero_par (P : RhoCombProc) :
    RhoCombStructCong (.par .zero P) P :=
  .trans (.par_comm .zero P) (.par_zero P)

/-- Quote-drop `@(*a) ≡_N a` follows automatically from `*(@P) ≡ P` and congruence under `@`. -/
theorem rhoCombNameEq_quote_deref (a : RhoCombName) :
    RhoCombNameEq (.quote (.deref a)) a := by
  cases a with
  | quote P => exact .quote_congr (.deref_quote P)

/-- Setoid of RHO combinator processes modulo structural congruence. -/
def rhoCombStructCongSetoid : Setoid RhoCombProc where
  r := RhoCombStructCong
  iseqv := ⟨RhoCombStructCong.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Setoid of RHO combinator names modulo name equivalence. -/
def rhoCombNameEqSetoid : Setoid RhoCombName where
  r := RhoCombNameEq
  iseqv := ⟨RhoCombNameEq.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- RHO combinator processes quotiented by structural congruence. -/
abbrev RhoCombProcQ : Type := Quotient rhoCombStructCongSetoid

/-- RHO combinator names quotiented by name equivalence. -/
abbrev RhoCombNameQ : Type := Quotient rhoCombNameEqSetoid

/-- Quotient projection of a RHO combinator process. -/
def toRhoCombProcQ (P : RhoCombProc) : RhoCombProcQ :=
  Quotient.mk rhoCombStructCongSetoid P

/-- Quotient projection of a RHO combinator name. -/
def toRhoCombNameQ (a : RhoCombName) : RhoCombNameQ :=
  Quotient.mk rhoCombNameEqSetoid a

/-- Structural congruence induces equality in `RhoCombProcQ`. -/
theorem toRhoCombProcQ_eq {P Q : RhoCombProc} (h : RhoCombStructCong P Q) :
    toRhoCombProcQ P = toRhoCombProcQ Q :=
  Quotient.sound (s := rhoCombStructCongSetoid) h

/-- Name equivalence induces equality in `RhoCombNameQ`. -/
theorem toRhoCombNameQ_eq {a b : RhoCombName} (h : RhoCombNameEq a b) :
    toRhoCombNameQ a = toRhoCombNameQ b :=
  Quotient.sound (s := rhoCombNameEqSetoid) h

/-- Equality in `RhoCombNameQ` implies `RhoCombNameEq`. -/
theorem toRhoCombNameQ_exact {a b : RhoCombName} (h : toRhoCombNameQ a = toRhoCombNameQ b) :
    RhoCombNameEq a b :=
  Quotient.exact (s := rhoCombNameEqSetoid) h

/-- Quotation lifted to quotient classes. -/
def quoteRhoCombQ : RhoCombProcQ → RhoCombNameQ :=
  Quotient.lift (fun P ↦ toRhoCombNameQ (.quote P))
    (fun _ _ h ↦ toRhoCombNameQ_eq (.quote_congr h))

/-- Top-level atomic combinators modulo structural congruence and name equivalence. -/
inductive RhoCombAtomQ : Type where
  | msg (a : RhoCombNameQ) (P : RhoCombProcQ) : RhoCombAtomQ
  | dup (a b c : RhoCombNameQ) : RhoCombAtomQ
  | kill (a : RhoCombNameQ) : RhoCombAtomQ
  | fw (a b : RhoCombNameQ) : RhoCombAtomQ
  | br (a b : RhoCombNameQ) : RhoCombAtomQ
  | bl (a b : RhoCombNameQ) : RhoCombAtomQ
  | sync (a b c : RhoCombNameQ) : RhoCombAtomQ

/-- Flattening of a RHO combinator process into its multiset of top-level atoms modulo
structural congruence, recursively unfolding `|` and `*(@P)`. -/
def rhoCombFlatQ : RhoCombProc → Multiset RhoCombAtomQ
  | .zero => 0
  | .msg a P => {.msg (toRhoCombNameQ a) (toRhoCombProcQ P)}
  | .dup a b c => {.dup (toRhoCombNameQ a) (toRhoCombNameQ b) (toRhoCombNameQ c)}
  | .kill a => {.kill (toRhoCombNameQ a)}
  | .fw a b => {.fw (toRhoCombNameQ a) (toRhoCombNameQ b)}
  | .br a b => {.br (toRhoCombNameQ a) (toRhoCombNameQ b)}
  | .bl a b => {.bl (toRhoCombNameQ a) (toRhoCombNameQ b)}
  | .sync a b c => {.sync (toRhoCombNameQ a) (toRhoCombNameQ b) (toRhoCombNameQ c)}
  | .deref (.quote P) => rhoCombFlatQ P
  | .par P Q => rhoCombFlatQ P + rhoCombFlatQ Q

/-- `rhoCombFlatQ` of `0`. -/
@[simp]
theorem rhoCombFlatQ_zero : rhoCombFlatQ .zero = 0 := by
  rfl

/-- `rhoCombFlatQ` of `m(a, P)`. -/
@[simp]
theorem rhoCombFlatQ_msg (a : RhoCombName) (P : RhoCombProc) :
    rhoCombFlatQ (.msg a P) = {.msg (toRhoCombNameQ a) (toRhoCombProcQ P)} := by
  rfl

/-- `rhoCombFlatQ` of `k(a)`. -/
@[simp]
theorem rhoCombFlatQ_kill (a : RhoCombName) :
    rhoCombFlatQ (.kill a) = {.kill (toRhoCombNameQ a)} := by
  rfl

/-- `rhoCombFlatQ` of `*(@P)`. -/
@[simp]
theorem rhoCombFlatQ_deref_quote (P : RhoCombProc) :
    rhoCombFlatQ (.deref (.quote P)) = rhoCombFlatQ P := by
  rfl

/-- `rhoCombFlatQ` of `P | Q`. -/
@[simp]
theorem rhoCombFlatQ_par (P Q : RhoCombProc) :
    rhoCombFlatQ (.par P Q) = rhoCombFlatQ P + rhoCombFlatQ Q := by
  rfl

private theorem rhoCombStructCong_and_nameEq_flatQ :
    (∀ P Q, RhoCombStructCong P Q → rhoCombFlatQ P = rhoCombFlatQ Q) ∧
    (∀ a b, RhoCombNameEq a b → rhoCombFlatQ a.unquote = rhoCombFlatQ b.unquote) := by
  refine ⟨?_, ?_⟩
  · intro P Q h
    exact RhoCombStructCong.rec
      (motive_1 := fun P Q _ ↦ rhoCombFlatQ P = rhoCombFlatQ Q)
      (motive_2 := fun a b _ ↦ rhoCombFlatQ a.unquote = rhoCombFlatQ b.unquote)
      (fun _ ↦ rfl)
      (fun _ ih ↦ ih.symm)
      (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
      (fun P Q ↦ add_comm (rhoCombFlatQ P) (rhoCombFlatQ Q))
      (fun P Q R ↦ add_assoc (rhoCombFlatQ P) (rhoCombFlatQ Q) (rhoCombFlatQ R))
      (fun P ↦ add_zero (rhoCombFlatQ P))
      (fun _ ↦ rfl)
      (fun _ _ ih₁ ih₂ ↦ congrArg₂ (· + ·) ih₁ ih₂)
      (fun ha hP _ _ ↦ by
        simp only [rhoCombFlatQ_msg, toRhoCombNameQ_eq ha, toRhoCombProcQ_eq hP])
      (fun ha hb hc _ _ _ ↦ by
        simp only [rhoCombFlatQ, toRhoCombNameQ_eq ha, toRhoCombNameQ_eq hb, toRhoCombNameQ_eq hc])
      (fun ha _ ↦ by simp only [rhoCombFlatQ_kill, toRhoCombNameQ_eq ha])
      (fun ha hb _ _ ↦ by simp only [rhoCombFlatQ, toRhoCombNameQ_eq ha, toRhoCombNameQ_eq hb])
      (fun ha hb _ _ ↦ by simp only [rhoCombFlatQ, toRhoCombNameQ_eq ha, toRhoCombNameQ_eq hb])
      (fun ha hb _ _ ↦ by simp only [rhoCombFlatQ, toRhoCombNameQ_eq ha, toRhoCombNameQ_eq hb])
      (fun ha hb hc _ _ _ ↦ by
        simp only [rhoCombFlatQ, toRhoCombNameQ_eq ha, toRhoCombNameQ_eq hb, toRhoCombNameQ_eq hc])
      (fun {a a'} _ ih ↦ by cases a; cases a'; exact ih)
      (fun _ ↦ rfl)
      (fun _ ih ↦ ih.symm)
      (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
      (fun _ ih ↦ ih)
      h
  · intro a b h
    exact RhoCombNameEq.rec
      (motive_1 := fun P Q _ ↦ rhoCombFlatQ P = rhoCombFlatQ Q)
      (motive_2 := fun a b _ ↦ rhoCombFlatQ a.unquote = rhoCombFlatQ b.unquote)
      (fun _ ↦ rfl)
      (fun _ ih ↦ ih.symm)
      (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
      (fun P Q ↦ add_comm (rhoCombFlatQ P) (rhoCombFlatQ Q))
      (fun P Q R ↦ add_assoc (rhoCombFlatQ P) (rhoCombFlatQ Q) (rhoCombFlatQ R))
      (fun P ↦ add_zero (rhoCombFlatQ P))
      (fun _ ↦ rfl)
      (fun _ _ ih₁ ih₂ ↦ congrArg₂ (· + ·) ih₁ ih₂)
      (fun ha hP _ _ ↦ by
        simp only [rhoCombFlatQ_msg, toRhoCombNameQ_eq ha, toRhoCombProcQ_eq hP])
      (fun ha hb hc _ _ _ ↦ by
        simp only [rhoCombFlatQ, toRhoCombNameQ_eq ha, toRhoCombNameQ_eq hb, toRhoCombNameQ_eq hc])
      (fun ha _ ↦ by simp only [rhoCombFlatQ_kill, toRhoCombNameQ_eq ha])
      (fun ha hb _ _ ↦ by simp only [rhoCombFlatQ, toRhoCombNameQ_eq ha, toRhoCombNameQ_eq hb])
      (fun ha hb _ _ ↦ by simp only [rhoCombFlatQ, toRhoCombNameQ_eq ha, toRhoCombNameQ_eq hb])
      (fun ha hb _ _ ↦ by simp only [rhoCombFlatQ, toRhoCombNameQ_eq ha, toRhoCombNameQ_eq hb])
      (fun ha hb hc _ _ _ ↦ by
        simp only [rhoCombFlatQ, toRhoCombNameQ_eq ha, toRhoCombNameQ_eq hb, toRhoCombNameQ_eq hc])
      (fun {a a'} _ ih ↦ by cases a; cases a'; exact ih)
      (fun _ ↦ rfl)
      (fun _ ih ↦ ih.symm)
      (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
      (fun _ ih ↦ ih)
      h

/-- Structural congruence preserves the flattened top-level atom multiset `rhoCombFlatQ`. -/
theorem rhoCombStructCong_flatQ {P Q : RhoCombProc} (h : RhoCombStructCong P Q) :
    rhoCombFlatQ P = rhoCombFlatQ Q :=
  rhoCombStructCong_and_nameEq_flatQ.1 P Q h

/-- Name equivalence preserves `rhoCombFlatQ` of the quoted process. -/
theorem rhoCombNameEq_flatQ {a b : RhoCombName} (h : RhoCombNameEq a b) :
    rhoCombFlatQ a.unquote = rhoCombFlatQ b.unquote :=
  rhoCombStructCong_and_nameEq_flatQ.2 a b h

/-! ### Operational semantics (`main.tex:457-473`) -/

/-- Single-step reduction relation of the RHO combinator calculus (`main.tex:457-473`). -/
inductive RhoCombRed : RhoCombProc → RhoCombProc → Prop where
  /-- Duplicator: `d(a, b, c) | m(a, P) → m(b, P) | m(c, P)`. -/
  | dup (a b c : RhoCombName) (P : RhoCombProc) :
      RhoCombRed (.par (.dup a b c) (.msg a P)) (.par (.msg b P) (.msg c P))
  /-- Killer: `k(a) | m(a, P) → 0`. -/
  | kill (a : RhoCombName) (P : RhoCombProc) :
      RhoCombRed (.par (.kill a) (.msg a P)) .zero
  /-- Forwarder: `fw(a, b) | m(a, P) → m(b, P)`. -/
  | fw (a b : RhoCombName) (P : RhoCombProc) :
      RhoCombRed (.par (.fw a b) (.msg a P)) (.msg b P)
  /-- Right binder: `b_r(a, b) | m(a, P) → fw(b, @(P))`. -/
  | br (a b : RhoCombName) (P : RhoCombProc) :
      RhoCombRed (.par (.br a b) (.msg a P)) (.fw b (.quote P))
  /-- Left binder: `b_l(a, b) | m(a, P) → fw(@(P), b)`. -/
  | bl (a b : RhoCombName) (P : RhoCombProc) :
      RhoCombRed (.par (.bl a b) (.msg a P)) (.fw (.quote P) b)
  /-- Synchronizer: `s(a, b, c) | m(a, P) → fw(b, c)`. -/
  | sync (a b c : RhoCombName) (P : RhoCombProc) :
      RhoCombRed (.par (.sync a b c) (.msg a P)) (.fw b c)
  /-- Reflection / unquoting interaction: `*(a) | m(a, P) → P` (`main.tex:467`). -/
  | deref (a : RhoCombName) (P : RhoCombProc) :
      RhoCombRed (.par (.deref a) (.msg a P)) P
  /-- Parallel context rule: `P → P' ⊢ P | Q → P' | Q`. -/
  | par {P P' Q : RhoCombProc} :
      RhoCombRed P P' → RhoCombRed (.par P Q) (.par P' Q)
  /-- Closure under structural congruence: `P ≡ P' ∧ P' → Q' ∧ Q' ≡ Q ⊢ P → Q`. -/
  | equiv {P P' Q' Q : RhoCombProc} :
      RhoCombStructCong P P' → RhoCombRed P' Q' → RhoCombStructCong Q' Q → RhoCombRed P Q

/-- Observation relation `P ↓_N x` on RHO combinators (Definition 5, `main.tex:737-750`, closed
under structural congruence). -/
inductive RhoCombBarb (N : Set RhoCombName) : RhoCombProc → RhoCombName → Prop where
  | out {x y : RhoCombName} {P : RhoCombProc} :
      y ∈ N → RhoCombNameEq x y → RhoCombBarb N (.msg x P) x
  | parL {P Q : RhoCombProc} {x : RhoCombName} :
      RhoCombBarb N P x → RhoCombBarb N (.par P Q) x
  | parR {P Q : RhoCombProc} {x : RhoCombName} :
      RhoCombBarb N Q x → RhoCombBarb N (.par P Q) x
  | equiv {P Q : RhoCombProc} {x : RhoCombName} :
      RhoCombStructCong P Q → RhoCombBarb N Q x → RhoCombBarb N P x

/-- The barbed reduction system of the RHO combinator calculus (Definition 5 & Definition 6,
`main.tex:737-775`). -/
public def rhoCombBarbedSystem : BarbedSystem RhoCombProc RhoCombName where
  redSet := {p | RhoCombRed p.1 p.2}
  barbSet := {t | RhoCombBarb t.1 t.2.1 t.2.2}

/-- Reduction relation of `rhoCombBarbedSystem`. -/
@[simp]
theorem rhoCombBarbedSystem_red (P Q : RhoCombProc) :
    rhoCombBarbedSystem.red P Q ↔ RhoCombRed P Q := by
  rfl

/-- Observation relation of `rhoCombBarbedSystem`. -/
@[simp]
theorem rhoCombBarbedSystem_barb (N : Set RhoCombName) (P : RhoCombProc) (x : RhoCombName) :
    rhoCombBarbedSystem.barb N P x ↔ RhoCombBarb N P x := by
  rfl

/-- `N`-barbed bisimilarity on the RHO combinator calculus (Definition 6, `main.tex:765-775`). -/
def rhoCombWeakBarbedBisim (N : Set RhoCombName) (P Q : RhoCombProc) : Prop :=
  rhoCombBarbedSystem.BarbedBisimilar N P Q

/-- Characterization of `rhoCombWeakBarbedBisim`. -/
theorem rhoCombWeakBarbedBisim_iff {N : Set RhoCombName} {P Q : RhoCombProc} :
    rhoCombWeakBarbedBisim N P Q ↔ rhoCombBarbedSystem.BarbedBisimilar N P Q := by
  rfl

/-- Structurally congruent RHO combinator processes are `N`-barbed bisimilar. -/
theorem rhoCombWeakBarbedBisim_of_structCong (N : Set RhoCombName)
    {P Q : RhoCombProc} (h : RhoCombStructCong P Q) :
    rhoCombWeakBarbedBisim N P Q :=
  rhoCombBarbedSystem.barbedBisimilar_of_equiv
    RhoCombStructCong.refl
    (fun _ _ h ↦ h.symm)
    (fun _ _ _ hPQ hstep ↦ .equiv hPQ.symm hstep (.refl _))
    (fun _ _ _ hPQ hbarb ↦ .equiv hPQ.symm hbarb)
    h

/-- No RHO combinator process has an `∅`-barb. -/
theorem not_rhoCombBarb_empty (P : RhoCombProc) (x : RhoCombName) :
    ¬ RhoCombBarb ∅ P x := by
  intro h
  induction h with
  | out hy _ => exact Set.notMem_empty _ hy
  | parL _ ih => exact ih
  | parR _ ih => exact ih
  | equiv _ _ ih => exact ih

/-- If `P ↓_N x`, then `rhoCombFlatQ P` contains a top-level message on `⟦x⟧` and some `y ∈ N`
satisfies `x ≡_N y`. -/
theorem rhoCombBarb_flatQ {N : Set RhoCombName} {P : RhoCombProc} {x : RhoCombName}
    (h : RhoCombBarb N P x) :
    (∃ R, RhoCombAtomQ.msg (toRhoCombNameQ x) R ∈ rhoCombFlatQ P) ∧
    (∃ y ∈ N, RhoCombNameEq x y) := by
  induction h with
  | @out x y R hy hxy =>
    exact ⟨⟨toRhoCombProcQ R, by simp [rhoCombFlatQ_msg]⟩, ⟨y, hy, hxy⟩⟩
  | parL _ ih =>
    rcases ih with ⟨⟨R, hR⟩, hN⟩
    exact ⟨⟨R, by simp [rhoCombFlatQ_par, hR]⟩, hN⟩
  | parR _ ih =>
    rcases ih with ⟨⟨R, hR⟩, hN⟩
    exact ⟨⟨R, by simp [rhoCombFlatQ_par, hR]⟩, hN⟩
  | equiv hcong _ ih =>
    rw [rhoCombStructCong_flatQ hcong]
    exact ih

/-! ### Definition 4 (Replication) (`main.tex:518-529`) -/

/-- The replication duplicator combinator `D(x, v, w) := d(x, v, w) | fw(v, x) | *(w)`
(Definition 4 [Replication], `main.tex:518-521`). -/
def rhoDupRep (x v w : RhoCombName) : RhoCombProc :=
  .par (.par (.dup x v w) (.fw v x)) (.deref w)

/-- Replication `*_{(x,v,w)} P := m(x, D(x,v,w) | P) | D(x,v,w)` (`main.tex:523`). -/
def rhoRep (x v w : RhoCombName) (P : RhoCombProc) : RhoCombProc :=
  .par (.msg x (.par (rhoDupRep x v w) P)) (rhoDupRep x v w)

private theorem rhoCombStructCong_interchange (A B C D : RhoCombProc) :
    RhoCombStructCong (.par (.par A B) (.par C D)) (.par (.par C A) (.par D B)) := by
  refine .trans (.par_assoc A B (.par C D)) ?_
  refine .trans (.par_congr (.refl A) (.symm (.par_assoc B C D))) ?_
  refine .trans (.par_congr (.refl A) (.par_congr (.par_comm B C) (.refl D))) ?_
  refine .trans (.par_congr (.refl A) (.par_assoc C B D)) ?_
  refine .trans (.symm (.par_assoc A C (.par B D))) ?_
  exact .par_congr (.par_comm A C) (.par_comm B D)

/-- Explicit 3-step unfolding of replication in the RHO combinator calculus:
`*_{(x,v,w)} P ⇒ *_{(x,v,w)} P | P` (`main.tex:522-529`). -/
theorem rhoRep_unfolds (x v w : RhoCombName) (P : RhoCombProc) :
    rhoCombBarbedSystem.MultiRed (rhoRep x v w P) (.par (rhoRep x v w P) P) := by
  let D := rhoDupRep x v w
  let Q := RhoCombProc.par D P
  -- Step 1: `d(x, v, w)` duplicates `m(x, Q)` into `m(v, Q) | m(w, Q)`.
  have h1 : RhoCombRed (rhoRep x v w P)
      (.par (.par (.msg v Q) (.msg w Q)) (.par (.fw v x) (.deref w))) := by
    have hc1 : RhoCombStructCong (rhoRep x v w P)
        (.par (.par (.dup x v w) (.msg x Q)) (.par (.fw v x) (.deref w))) := by
      refine .trans (.par_comm _ _) ?_
      refine .trans (.par_assoc _ _ _) ?_
      refine .trans (.par_congr (.refl _) (.par_comm _ _)) ?_
      refine .trans (.symm (.par_assoc _ _ _)) ?_
      refine .trans (.par_congr (.par_assoc _ _ _) (.refl _)) ?_
      refine .trans (.par_congr (.par_congr (.refl _) (.par_comm _ _)) (.refl _)) ?_
      refine .trans (.par_congr (.symm (.par_assoc _ _ _)) (.refl _)) ?_
      exact .par_assoc _ _ _
    exact .equiv hc1 (.par (.dup x v w Q)) (.refl _)
  -- Step 2: `fw(v, x)` forwards `m(v, Q)` to `m(x, Q)`.
  have h2 : RhoCombRed (.par (.par (.msg v Q) (.msg w Q)) (.par (.fw v x) (.deref w)))
      (.par (.msg x Q) (.par (.deref w) (.msg w Q))) :=
    .equiv (rhoCombStructCong_interchange (.msg v Q) (.msg w Q) (.fw v x) (.deref w))
      (.par (.fw v x Q)) (.refl _)
  -- Step 3: `*(w)` consumes `m(w, Q)` and yields `Q = D | P`.
  have h3 : RhoCombRed (.par (.msg x Q) (.par (.deref w) (.msg w Q)))
      (.par (rhoRep x v w P) P) := by
    have hc1 : RhoCombStructCong
        (.par (.msg x Q) (.par (.deref w) (.msg w Q)))
        (.par (.par (.deref w) (.msg w Q)) (.msg x Q)) := .par_comm _ _
    have hc2 : RhoCombStructCong (.par Q (.msg x Q)) (.par (rhoRep x v w P) P) := by
      refine .trans (.par_comm _ _) ?_
      exact .symm (.par_assoc _ _ _)
    exact .equiv hc1 (.par (.deref w Q)) hc2
  exact rhoCombBarbedSystem.multiRed_trans
    (rhoCombBarbedSystem.multiRed_single h1)
    (rhoCombBarbedSystem.multiRed_trans
      (rhoCombBarbedSystem.multiRed_single h2)
      (rhoCombBarbedSystem.multiRed_single h3))

/-! ### Name depth and freshness (`main.tex:582-602`) -/

mutual
/-- Structural quoting depth of a RHO combinator process. -/
def rhoCombProcDepth : RhoCombProc → ℕ
  | .zero => 0
  | .msg a P => max (rhoCombNameDepth a) (rhoCombProcDepth P)
  | .dup a b c => max (rhoCombNameDepth a) (max (rhoCombNameDepth b) (rhoCombNameDepth c))
  | .kill a => rhoCombNameDepth a
  | .fw a b => max (rhoCombNameDepth a) (rhoCombNameDepth b)
  | .br a b => max (rhoCombNameDepth a) (rhoCombNameDepth b)
  | .bl a b => max (rhoCombNameDepth a) (rhoCombNameDepth b)
  | .sync a b c => max (rhoCombNameDepth a) (max (rhoCombNameDepth b) (rhoCombNameDepth c))
  | .deref a => rhoCombNameDepth a
  | .par P Q => max (rhoCombProcDepth P) (rhoCombProcDepth Q)

/-- Structural quoting depth of a RHO combinator name (`depth(@P) = depth(P) + 1`). -/
def rhoCombNameDepth : RhoCombName → ℕ
  | .quote P => rhoCombProcDepth P + 1
end

mutual
/-- Finite set of all names occurring anywhere inside a RHO combinator process. -/
def rhoCombProcSubNames : RhoCombProc → Finset RhoCombName
  | .zero => ∅
  | .msg a P => insert a (rhoCombNameSubNames a ∪ rhoCombProcSubNames P)
  | .dup a b c =>
    insert a (insert b (insert c
      (rhoCombNameSubNames a ∪ rhoCombNameSubNames b ∪ rhoCombNameSubNames c)))
  | .kill a => insert a (rhoCombNameSubNames a)
  | .fw a b => insert a (insert b (rhoCombNameSubNames a ∪ rhoCombNameSubNames b))
  | .br a b => insert a (insert b (rhoCombNameSubNames a ∪ rhoCombNameSubNames b))
  | .bl a b => insert a (insert b (rhoCombNameSubNames a ∪ rhoCombNameSubNames b))
  | .sync a b c =>
    insert a (insert b (insert c
      (rhoCombNameSubNames a ∪ rhoCombNameSubNames b ∪ rhoCombNameSubNames c)))
  | .deref a => insert a (rhoCombNameSubNames a)
  | .par P Q => rhoCombProcSubNames P ∪ rhoCombProcSubNames Q

/-- Strict sub-names occurring inside the body of a RHO combinator name. -/
def rhoCombNameSubNames : RhoCombName → Finset RhoCombName
  | .quote P => rhoCombProcSubNames P
end

private theorem rhoCombDepth_le_subNames_proc (P : RhoCombProc) :
    ∀ x ∈ rhoCombProcSubNames P, rhoCombNameDepth x ≤ rhoCombProcDepth P := by
  exact RhoCombProc.rec
    (motive_1 := fun P ↦ ∀ x ∈ rhoCombProcSubNames P, rhoCombNameDepth x ≤ rhoCombProcDepth P)
    (motive_2 := fun a ↦ ∀ x ∈ rhoCombNameSubNames a, rhoCombNameDepth x < rhoCombNameDepth a)
    (fun x hx ↦ by simp [rhoCombProcSubNames] at hx)
    (fun a P iha ihP x hx ↦ by
      simp only [rhoCombProcSubNames, Finset.mem_insert, Finset.mem_union] at hx
      simp only [rhoCombProcDepth]
      rcases hx with rfl | hxa | hxP
      · exact le_max_left _ _
      · exact le_trans (le_of_lt (iha x hxa)) (le_max_left _ _)
      · exact le_trans (ihP x hxP) (le_max_right _ _))
    (fun a b c iha ihb ihc x hx ↦ by
      simp only [rhoCombProcSubNames, Finset.mem_insert, Finset.mem_union] at hx
      simp only [rhoCombProcDepth]
      rcases hx with rfl | rfl | rfl | (hxa | hxb) | hxc
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
      · exact le_trans (le_of_lt (iha x hxa)) (le_max_left _ _)
      · exact le_trans (le_of_lt (ihb x hxb)) (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact le_trans (le_of_lt (ihc x hxc)) (le_trans (le_max_right _ _) (le_max_right _ _)))
    (fun a iha x hx ↦ by
      simp only [rhoCombProcSubNames, Finset.mem_insert] at hx
      simp only [rhoCombProcDepth]
      rcases hx with rfl | hxa
      · exact le_rfl
      · exact le_of_lt (iha x hxa))
    (fun a b iha ihb x hx ↦ by
      simp only [rhoCombProcSubNames, Finset.mem_insert, Finset.mem_union] at hx
      simp only [rhoCombProcDepth]
      rcases hx with rfl | rfl | hxa | hxb
      · exact le_max_left _ _
      · exact le_max_right _ _
      · exact le_trans (le_of_lt (iha x hxa)) (le_max_left _ _)
      · exact le_trans (le_of_lt (ihb x hxb)) (le_max_right _ _))
    (fun a b iha ihb x hx ↦ by
      simp only [rhoCombProcSubNames, Finset.mem_insert, Finset.mem_union] at hx
      simp only [rhoCombProcDepth]
      rcases hx with rfl | rfl | hxa | hxb
      · exact le_max_left _ _
      · exact le_max_right _ _
      · exact le_trans (le_of_lt (iha x hxa)) (le_max_left _ _)
      · exact le_trans (le_of_lt (ihb x hxb)) (le_max_right _ _))
    (fun a b iha ihb x hx ↦ by
      simp only [rhoCombProcSubNames, Finset.mem_insert, Finset.mem_union] at hx
      simp only [rhoCombProcDepth]
      rcases hx with rfl | rfl | hxa | hxb
      · exact le_max_left _ _
      · exact le_max_right _ _
      · exact le_trans (le_of_lt (iha x hxa)) (le_max_left _ _)
      · exact le_trans (le_of_lt (ihb x hxb)) (le_max_right _ _))
    (fun a b c iha ihb ihc x hx ↦ by
      simp only [rhoCombProcSubNames, Finset.mem_insert, Finset.mem_union] at hx
      simp only [rhoCombProcDepth]
      rcases hx with rfl | rfl | rfl | (hxa | hxb) | hxc
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
      · exact le_trans (le_of_lt (iha x hxa)) (le_max_left _ _)
      · exact le_trans (le_of_lt (ihb x hxb)) (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact le_trans (le_of_lt (ihc x hxc)) (le_trans (le_max_right _ _) (le_max_right _ _)))
    (fun a iha x hx ↦ by
      simp only [rhoCombProcSubNames, Finset.mem_insert] at hx
      simp only [rhoCombProcDepth]
      rcases hx with rfl | hxa
      · exact le_rfl
      · exact le_of_lt (iha x hxa))
    (fun P Q ihP ihQ x hx ↦ by
      simp only [rhoCombProcSubNames, Finset.mem_union] at hx
      simp only [rhoCombProcDepth]
      rcases hx with hxP | hxQ
      · exact le_trans (ihP x hxP) (le_max_left _ _)
      · exact le_trans (ihQ x hxQ) (le_max_right _ _))
    (fun P ihP x hx ↦ by
      simp only [rhoCombNameSubNames] at hx
      simp only [rhoCombNameDepth]
      exact Nat.lt_succ_of_le (ihP x hx))
    P

/-- By construction, `@P` cannot occur as a name inside `P` (`main.tex:590-592`). -/
theorem rhoComb_quote_not_mem_subNames (P : RhoCombProc) :
    RhoCombName.quote P ∉ rhoCombProcSubNames P := by
  intro h
  have hle := rhoCombDepth_le_subNames_proc P (.quote P) h
  simp only [rhoCombNameDepth] at hle
  omega

/-- Well-typed left fresh name constructor `x^l := @(b_l(x, @(m(x, *x))))`, correcting the missing
`@` around `m(x, *x)` in `main.tex:586`. -/
def rhoCombNameLeft (x : RhoCombName) : RhoCombName :=
  .quote (.bl x (.quote (.msg x (.deref x))))

/-- Well-typed right fresh name constructor `x^r := @(b_r(x, @(m(x, *x))))`, correcting the
missing `@` around `m(x, *x)` in `main.tex:587`. -/
def rhoCombNameRight (x : RhoCombName) : RhoCombName :=
  .quote (.br x (.quote (.msg x (.deref x))))

/-- Depth of `@0` is `1`. -/
@[simp]
theorem rhoCombNameDepth_quote_zero : rhoCombNameDepth (.quote .zero) = 1 := by
  rfl

/-- `x^l` increases quoting depth by at least `2`. -/
theorem rhoCombNameDepth_left (x : RhoCombName) :
    rhoCombNameDepth x + 2 ≤ rhoCombNameDepth (rhoCombNameLeft x) := by
  simp only [rhoCombNameLeft, rhoCombNameDepth, rhoCombProcDepth]
  omega

/-- `x^r` increases quoting depth by at least `2`. -/
theorem rhoCombNameDepth_right (x : RhoCombName) :
    rhoCombNameDepth x + 2 ≤ rhoCombNameDepth (rhoCombNameRight x) := by
  simp only [rhoCombNameRight, rhoCombNameDepth, rhoCombProcDepth]
  omega

/-- `x^l` has strictly greater quoting depth than `x`, so `x^l ≠ x` (`main.tex:592-598`). -/
theorem rhoCombNameLeft_ne (x : RhoCombName) : rhoCombNameLeft x ≠ x := by
  intro h
  have hle := rhoCombNameDepth_left x
  rw [h] at hle
  omega

/-- `x^r` has strictly greater quoting depth than `x`, so `x^r ≠ x` (`main.tex:592-598`). -/
theorem rhoCombNameRight_ne (x : RhoCombName) : rhoCombNameRight x ≠ x := by
  intro h
  have hle := rhoCombNameDepth_right x
  rw [h] at hle
  omega

/-- Left and right fresh names are never name-equivalent (`b_l` vs `b_r` atoms differ in
`rhoCombFlatQ`). -/
theorem rhoCombNameLeft_not_nameEq_right (x y : RhoCombName) :
    ¬ RhoCombNameEq (rhoCombNameLeft x) (rhoCombNameRight y) := by
  intro h
  have hf := rhoCombNameEq_flatQ h
  simp only [rhoCombNameLeft, rhoCombNameRight, RhoCombName.unquote_quote, rhoCombFlatQ] at hf
  let lhsAtom : RhoCombAtomQ :=
    .bl (toRhoCombNameQ x) (toRhoCombNameQ (.quote (.msg x (.deref x))))
  let rhsAtom : RhoCombAtomQ :=
    .br (toRhoCombNameQ y) (toRhoCombNameQ (.quote (.msg y (.deref y))))
  have hmem : lhsAtom ∈ ({rhsAtom} : Multiset RhoCombAtomQ) := by
    rw [← hf]
    exact Multiset.mem_singleton_self lhsAtom
  rw [Multiset.mem_singleton] at hmem
  dsimp only [lhsAtom, rhsAtom] at hmem
  cases hmem

/-! ### Spontaneous dereference collapse and reduction inversion -/

/-- **Universal dereference collapse**: combining `*(@(Q)) ≡ Q` (`main.tex:480`) with
`*(a) | m(a, P) → P` (`main.tex:467`) allows any process `Q` to consume a message on `@Q`
and reduce to its payload `P`. -/
theorem rhoCombRed_deref_collapse (Q P : RhoCombProc) :
    RhoCombRed (.par Q (.msg (.quote Q) P)) P :=
  .equiv (.par_congr (.symm (.deref_quote Q)) (.refl _)) (.deref (.quote Q) P) (.refl _)

/-- **Spontaneous message collapse on `@0`**: because `0 | m(@0, P) ≡ m(@0, P)` and
`0 ≡ *(@0)`, every message `m(@0, P)` reduces spontaneously in one step to `P` with no receiver. -/
theorem rhoCombRed_msg_quote_zero (P : RhoCombProc) :
    RhoCombRed (.msg (.quote .zero) P) P :=
  .equiv (.symm (.zero_par _)) (rhoCombRed_deref_collapse .zero P) (.refl _)

/-- Exact 7-case multiset-rewrite relation on `rhoCombFlatQ` induced by `RhoCombRed`. -/
def RhoCombFlatStep (M₁ M₂ : Multiset RhoCombAtomQ) : Prop :=
  (∃ a b c P R, M₁ = {.dup a b c, .msg a P} + R ∧ M₂ = {.msg b P, .msg c P} + R) ∨
  (∃ a P R, M₁ = {.kill a, .msg a P} + R ∧ M₂ = R) ∨
  (∃ a b P R, M₁ = {.fw a b, .msg a P} + R ∧ M₂ = {.msg b P} + R) ∨
  (∃ a b P R, M₁ = {.br a b, .msg a P} + R ∧ M₂ = {.fw b (quoteRhoCombQ P)} + R) ∨
  (∃ a b P R, M₁ = {.bl a b, .msg a P} + R ∧ M₂ = {.fw (quoteRhoCombQ P) b} + R) ∨
  (∃ a b c P R, M₁ = {.sync a b c, .msg a P} + R ∧ M₂ = {.fw b c} + R) ∨
  (∃ (A P : RhoCombProc) (R : Multiset RhoCombAtomQ),
    M₁ = rhoCombFlatQ A + {.msg (toRhoCombNameQ (.quote A)) (toRhoCombProcQ P)} + R ∧
    M₂ = rhoCombFlatQ P + R)

/-- Every single-step reduction in the RHO combinator calculus induces a `RhoCombFlatStep` on
`rhoCombFlatQ`. -/
theorem rhoCombRed_flatQ {P Q : RhoCombProc} (h : RhoCombRed P Q) :
    RhoCombFlatStep (rhoCombFlatQ P) (rhoCombFlatQ Q) := by
  induction h with
  | dup a b c P =>
    left
    refine ⟨toRhoCombNameQ a, toRhoCombNameQ b, toRhoCombNameQ c, toRhoCombProcQ P, 0, ?_, ?_⟩ <;>
      simp [rhoCombFlatQ]
  | kill a P =>
    right; left
    refine ⟨toRhoCombNameQ a, toRhoCombProcQ P, 0, ?_, ?_⟩ <;> simp [rhoCombFlatQ]
  | fw a b P =>
    right; right; left
    refine ⟨toRhoCombNameQ a, toRhoCombNameQ b, toRhoCombProcQ P, 0, ?_, ?_⟩ <;>
      simp [rhoCombFlatQ]
  | br a b P =>
    right; right; right; left
    refine ⟨toRhoCombNameQ a, toRhoCombNameQ b, toRhoCombProcQ P, 0, ?_, ?_⟩ <;>
      simp [rhoCombFlatQ, quoteRhoCombQ, toRhoCombProcQ]
  | bl a b P =>
    right; right; right; right; left
    refine ⟨toRhoCombNameQ a, toRhoCombNameQ b, toRhoCombProcQ P, 0, ?_, ?_⟩ <;>
      simp [rhoCombFlatQ, quoteRhoCombQ, toRhoCombProcQ]
  | sync a b c P =>
    right; right; right; right; right; left
    refine ⟨toRhoCombNameQ a, toRhoCombNameQ b, toRhoCombNameQ c, toRhoCombProcQ P, 0, ?_, ?_⟩ <;>
      simp [rhoCombFlatQ]
  | deref a P =>
    cases a with
    | quote A =>
      right; right; right; right; right; right
      refine ⟨A, P, 0, ?_, ?_⟩ <;> simp [rhoCombFlatQ]
  | @par P₁ P₁' Q₁ _ ih =>
    rcases ih with
      ⟨a, b, c, P, R, h₁, h₂⟩ | ⟨a, P, R, h₁, h₂⟩ | ⟨a, b, P, R, h₁, h₂⟩ |
      ⟨a, b, P, R, h₁, h₂⟩ | ⟨a, b, P, R, h₁, h₂⟩ | ⟨a, b, c, P, R, h₁, h₂⟩ |
      ⟨A, P, R, h₁, h₂⟩
    · left
      exact ⟨a, b, c, P, R + rhoCombFlatQ Q₁,
        by simp [rhoCombFlatQ_par, h₁], by simp [rhoCombFlatQ_par, h₂]⟩
    · right; left
      exact ⟨a, P, R + rhoCombFlatQ Q₁,
        by simp [rhoCombFlatQ_par, h₁], by simp [rhoCombFlatQ_par, h₂]⟩
    · right; right; left
      exact ⟨a, b, P, R + rhoCombFlatQ Q₁,
        by simp [rhoCombFlatQ_par, h₁], by simp [rhoCombFlatQ_par, h₂]⟩
    · right; right; right; left
      exact ⟨a, b, P, R + rhoCombFlatQ Q₁,
        by simp [rhoCombFlatQ_par, h₁], by simp [rhoCombFlatQ_par, h₂]⟩
    · right; right; right; right; left
      exact ⟨a, b, P, R + rhoCombFlatQ Q₁,
        by simp [rhoCombFlatQ_par, h₁], by simp [rhoCombFlatQ_par, h₂]⟩
    · right; right; right; right; right; left
      exact ⟨a, b, c, P, R + rhoCombFlatQ Q₁,
        by simp [rhoCombFlatQ_par, h₁], by simp [rhoCombFlatQ_par, h₂]⟩
    · right; right; right; right; right; right
      exact ⟨A, P, R + rhoCombFlatQ Q₁,
        by simp [rhoCombFlatQ_par, h₁, add_assoc], by simp [rhoCombFlatQ_par, h₂, add_assoc]⟩
  | equiv h₁ _ h₂ ih =>
    rw [rhoCombStructCong_flatQ h₁, ← rhoCombStructCong_flatQ h₂]
    exact ih

/-- Any process with empty `rhoCombFlatQ` has no reductions. -/
theorem not_rhoCombRed_of_flatQ_zero {P Q : RhoCombProc} (h0 : rhoCombFlatQ P = 0) :
    ¬ RhoCombRed P Q := by
  intro h
  have hstep := rhoCombRed_flatQ h
  rw [h0] at hstep
  rcases hstep with
    ⟨a, b, c, R₀, R, h₁, _⟩ | ⟨a, R₀, R, h₁, _⟩ | ⟨a, b, R₀, R, h₁, _⟩ |
    ⟨a, b, R₀, R, h₁, _⟩ | ⟨a, b, R₀, R, h₁, _⟩ | ⟨a, b, c, R₀, R, h₁, _⟩ |
    ⟨A, R₀, R, h₁, _⟩
  · have := congrArg Multiset.card h₁; simp at this
  · have := congrArg Multiset.card h₁; simp at this
  · have := congrArg Multiset.card h₁; simp at this
  · have := congrArg Multiset.card h₁; simp at this
  · have := congrArg Multiset.card h₁; simp at this
  · have := congrArg Multiset.card h₁; simp at this
  · have := congrArg Multiset.card h₁; simp at this; omega

/-- Any process whose `rhoCombFlatQ` is a single killer atom has no reductions. -/
theorem not_rhoCombRed_of_flatQ_kill {a : RhoCombNameQ} {P Q : RhoCombProc}
    (hk : rhoCombFlatQ P = {.kill a}) : ¬ RhoCombRed P Q := by
  intro h
  have hstep := rhoCombRed_flatQ h
  rw [hk] at hstep
  have hmem : ∀ (X : RhoCombAtomQ), X ∈ ({.kill a} : Multiset RhoCombAtomQ) → X = .kill a := by
    intro X hX; exact Multiset.mem_singleton.mp hX
  rcases hstep with
    ⟨x, y, z, R₀, R, h₁, _⟩ | ⟨x, R₀, R, h₁, _⟩ | ⟨x, y, R₀, R, h₁, _⟩ |
    ⟨x, y, R₀, R, h₁, _⟩ | ⟨x, y, R₀, R, h₁, _⟩ | ⟨x, y, z, R₀, R, h₁, _⟩ |
    ⟨A, R₀, R, h₁, _⟩
  · have := hmem (.dup x y z) (by rw [h₁]; simp); cases this
  · have := hmem (.msg x R₀) (by rw [h₁]; simp); cases this
  · have := hmem (.fw x y) (by rw [h₁]; simp); cases this
  · have := hmem (.br x y) (by rw [h₁]; simp); cases this
  · have := hmem (.bl x y) (by rw [h₁]; simp); cases this
  · have := hmem (.sync x y z) (by rw [h₁]; simp); cases this
  · have := hmem (.msg (toRhoCombNameQ (.quote A)) (toRhoCombProcQ R₀)) (by rw [h₁]; simp)
    cases this

/-- Every reduction from a process with `rhoCombFlatQ P = {.msg ⟦@0⟧ ⟦0⟧}` yields
`rhoCombFlatQ Q = 0`. -/
theorem rhoCombRed_flatQ_msg_zero {P Q : RhoCombProc}
    (hP : rhoCombFlatQ P = {.msg (toRhoCombNameQ (.quote .zero)) (toRhoCombProcQ .zero)})
    (hred : RhoCombRed P Q) : rhoCombFlatQ Q = 0 := by
  have hstep := rhoCombRed_flatQ hred
  rw [hP] at hstep
  have hcard2 : ∀ (X Y : RhoCombAtomQ) (R : Multiset RhoCombAtomQ),
      ({.msg (toRhoCombNameQ (.quote .zero)) (toRhoCombProcQ .zero)} : Multiset RhoCombAtomQ) ≠
        {X, Y} + R := by
    intro X Y R heq
    have := congrArg Multiset.card heq
    simp at this
  rcases hstep with
    ⟨_, _, _, _, _, h₁, _⟩ | ⟨_, _, _, h₁, _⟩ | ⟨_, _, _, _, h₁, _⟩ |
    ⟨_, _, _, _, h₁, _⟩ | ⟨_, _, _, _, h₁, _⟩ | ⟨_, _, _, _, _, h₁, _⟩ |
    ⟨A, P₀, R, h₁, h₂⟩
  · exact (hcard2 _ _ _ h₁).elim
  · exact (hcard2 _ _ _ h₁).elim
  · exact (hcard2 _ _ _ h₁).elim
  · exact (hcard2 _ _ _ h₁).elim
  · exact (hcard2 _ _ _ h₁).elim
  · exact (hcard2 _ _ _ h₁).elim
  · have hcard := congrArg Multiset.card h₁
    simp only [Multiset.card_singleton, Multiset.card_add] at hcard
    have hA0 : rhoCombFlatQ A = 0 := Multiset.card_eq_zero.mp (by omega)
    have hR0 : R = 0 := Multiset.card_eq_zero.mp (by omega)
    rw [hA0, hR0, zero_add, add_zero] at h₁
    have hmem : RhoCombAtomQ.msg (toRhoCombNameQ (.quote A)) (toRhoCombProcQ P₀) =
        .msg (toRhoCombNameQ (.quote .zero)) (toRhoCombProcQ .zero) :=
      Multiset.mem_singleton.mp (by rw [h₁]; exact Multiset.mem_singleton_self _)
    injection hmem with _ hP0_eq
    have hP0_cong : RhoCombStructCong P₀ .zero := Quotient.exact hP0_eq
    rw [h₂, hR0, add_zero, rhoCombStructCong_flatQ hP0_cong, rhoCombFlatQ_zero]

/-- Every reduction from a process with `rhoCombFlatQ P = {.kill ⟦@0⟧, .msg ⟦@0⟧ ⟦0⟧}` yields
either `rhoCombFlatQ Q = 0` or `rhoCombFlatQ Q = {.kill ⟦@0⟧}`. -/
theorem rhoCombRed_flatQ_kill_msg_zero {P Q : RhoCombProc}
    (hP : rhoCombFlatQ P =
      {.kill (toRhoCombNameQ (.quote .zero)),
       .msg (toRhoCombNameQ (.quote .zero)) (toRhoCombProcQ .zero)})
    (hred : RhoCombRed P Q) :
    rhoCombFlatQ Q = 0 ∨ rhoCombFlatQ Q = {.kill (toRhoCombNameQ (.quote .zero))} := by
  have hstep := rhoCombRed_flatQ hred
  rw [hP] at hstep
  let a0 := toRhoCombNameQ (.quote .zero)
  let p0 := toRhoCombProcQ .zero
  have hmem : ∀ (X : RhoCombAtomQ),
      X ∈ ({.kill a0, .msg a0 p0} : Multiset RhoCombAtomQ) → X = .kill a0 ∨ X = .msg a0 p0 := by
    intro X hX
    simpa [Multiset.mem_cons, Multiset.mem_singleton] using hX
  rcases hstep with
    ⟨x, y, z, R₀, R, h₁, _⟩ | ⟨x, R₀, R, h₁, h₂⟩ | ⟨x, y, R₀, R, h₁, _⟩ |
    ⟨x, y, R₀, R, h₁, _⟩ | ⟨x, y, R₀, R, h₁, _⟩ | ⟨x, y, z, R₀, R, h₁, _⟩ |
    ⟨A, P₀, R, h₁, h₂⟩
  · rcases hmem (.dup x y z) (by rw [h₁]; simp) with h | h <;> cases h
  · left
    have hcard := congrArg Multiset.card h₁
    simp only [Multiset.card_add] at hcard
    have hcard_pair : ∀ (u v : RhoCombAtomQ),
        Multiset.card ({u, v} : Multiset RhoCombAtomQ) = 2 := by
      intro u v
      change Multiset.card (u ::ₘ v ::ₘ 0) = 2
      simp
    rw [hcard_pair, hcard_pair] at hcard
    have hR0 : R = 0 := Multiset.card_eq_zero.mp (by omega)
    rw [h₂, hR0]
  · rcases hmem (.fw x y) (by rw [h₁]; simp) with h | h <;> cases h
  · rcases hmem (.br x y) (by rw [h₁]; simp) with h | h <;> cases h
  · rcases hmem (.bl x y) (by rw [h₁]; simp) with h | h <;> cases h
  · rcases hmem (.sync x y z) (by rw [h₁]; simp) with h | h <;> cases h
  · right
    have hm := hmem (.msg (toRhoCombNameQ (.quote A)) (toRhoCombProcQ P₀)) (by rw [h₁]; simp)
    rcases hm with h | h
    · cases h
    · injection h with hAq hP0q
      have hA_eq : RhoCombNameEq (.quote A) (.quote .zero) := Quotient.exact hAq
      have hP0_eq : RhoCombStructCong P₀ .zero := Quotient.exact hP0q
      have hA0 : rhoCombFlatQ A = 0 := by
        simpa [RhoCombName.unquote_quote, rhoCombFlatQ_zero] using rhoCombNameEq_flatQ hA_eq
      have hP00 : rhoCombFlatQ P₀ = 0 := by
        simpa [rhoCombFlatQ_zero] using rhoCombStructCong_flatQ hP0_eq
      rw [hA0, zero_add] at h₁
      have hmsg_eq : RhoCombAtomQ.msg (toRhoCombNameQ (.quote A)) (toRhoCombProcQ P₀) =
          .msg a0 p0 := by
        rw [hAq, hP0q]
      rw [hmsg_eq] at h₁
      have hpair : ({.kill a0, .msg a0 p0} : Multiset RhoCombAtomQ) =
          {.msg a0 p0} + {.kill a0} := by
        change (RhoCombAtomQ.kill a0 ::ₘ RhoCombAtomQ.msg a0 p0 ::ₘ 0) =
          (RhoCombAtomQ.msg a0 p0 ::ₘ 0) + (RhoCombAtomQ.kill a0 ::ₘ 0)
        rw [Multiset.cons_swap]
        simp
      rw [hpair] at h₁
      have hR : R = {.kill a0} := (add_right_inj ({.msg a0 p0} : Multiset RhoCombAtomQ)).mp h₁.symm
      rw [h₂, hP00, zero_add, hR]

/-- Every reduction from `m(@0, 0) | k(@(k(@0)))` yields `rhoCombFlatQ Q = {.kill ⟦@(k(@0))⟧}`. -/
theorem rhoCombRed_flatQ_msg_zero_kill_c {P Q : RhoCombProc}
    (hP : rhoCombFlatQ P =
      {.msg (toRhoCombNameQ (.quote .zero)) (toRhoCombProcQ .zero),
       .kill (toRhoCombNameQ (.quote (.kill (.quote .zero))))})
    (hred : RhoCombRed P Q) :
    rhoCombFlatQ Q = {.kill (toRhoCombNameQ (.quote (.kill (.quote .zero))))} := by
  let a0 := toRhoCombNameQ (.quote .zero)
  let p0 := toRhoCombProcQ .zero
  let cName := RhoCombName.quote (.kill (.quote .zero))
  let cQ := toRhoCombNameQ cName
  have hc_ne_a0 : cQ ≠ a0 := by
    intro heq
    have hneq : RhoCombNameEq cName (.quote .zero) := Quotient.exact heq
    have hf := rhoCombNameEq_flatQ hneq
    simp [cName] at hf
  have hstep := rhoCombRed_flatQ hred
  rw [hP] at hstep
  have hmem : ∀ (X : RhoCombAtomQ),
      X ∈ ({.msg a0 p0, .kill cQ} : Multiset RhoCombAtomQ) → X = .msg a0 p0 ∨ X = .kill cQ := by
    intro X hX
    simpa [Multiset.mem_cons, Multiset.mem_singleton] using hX
  rcases hstep with
    ⟨x, y, z, R₀, R, h₁, _⟩ | ⟨x, R₀, R, h₁, _⟩ | ⟨x, y, R₀, R, h₁, _⟩ |
    ⟨x, y, R₀, R, h₁, _⟩ | ⟨x, y, R₀, R, h₁, _⟩ | ⟨x, y, z, R₀, R, h₁, _⟩ |
    ⟨A, P₀, R, h₁, h₂⟩
  · rcases hmem (.dup x y z) (by rw [h₁]; simp) with h | h <;> cases h
  · have hk := hmem (.kill x) (by rw [h₁]; simp)
    have hm := hmem (.msg x R₀) (by rw [h₁]; simp)
    rcases hk with h | h <;> [cases h; injection h with hxc]
    rcases hm with h | h <;> [injection h with hxa _; cases h]
    exact (hc_ne_a0 (hxc.symm.trans hxa)).elim
  · rcases hmem (.fw x y) (by rw [h₁]; simp) with h | h <;> cases h
  · rcases hmem (.br x y) (by rw [h₁]; simp) with h | h <;> cases h
  · rcases hmem (.bl x y) (by rw [h₁]; simp) with h | h <;> cases h
  · rcases hmem (.sync x y z) (by rw [h₁]; simp) with h | h <;> cases h
  · have hm := hmem (.msg (toRhoCombNameQ (.quote A)) (toRhoCombProcQ P₀)) (by rw [h₁]; simp)
    rcases hm with h | h
    · injection h with hAq hP0q
      have hA_eq : RhoCombNameEq (.quote A) (.quote .zero) := Quotient.exact hAq
      have hP0_eq : RhoCombStructCong P₀ .zero := Quotient.exact hP0q
      have hA0 : rhoCombFlatQ A = 0 := by
        simpa [RhoCombName.unquote_quote, rhoCombFlatQ_zero] using rhoCombNameEq_flatQ hA_eq
      have hP00 : rhoCombFlatQ P₀ = 0 := by
        simpa [rhoCombFlatQ_zero] using rhoCombStructCong_flatQ hP0_eq
      rw [hA0, zero_add] at h₁
      have hmsg_eq : RhoCombAtomQ.msg (toRhoCombNameQ (.quote A)) (toRhoCombProcQ P₀) =
          .msg a0 p0 := by
        rw [hAq, hP0q]
      rw [hmsg_eq] at h₁
      have hpair : ({.msg a0 p0, .kill cQ} : Multiset RhoCombAtomQ) =
          {.msg a0 p0} + {.kill cQ} := by
        change (RhoCombAtomQ.msg a0 p0 ::ₘ RhoCombAtomQ.kill cQ ::ₘ 0) =
          (RhoCombAtomQ.msg a0 p0 ::ₘ 0) + (RhoCombAtomQ.kill cQ ::ₘ 0)
        simp
      rw [hpair] at h₁
      have hR : R = {.kill cQ} := (add_right_inj ({.msg a0 p0} : Multiset RhoCombAtomQ)).mp h₁.symm
      rw [h₂, hP00, zero_add, hR]
    · cases h

/-! ### Polarity preservation for RHO combinators (`main.tex:671-674`) -/

/-- Polarity well-formedness on the core RHO combinators matching `main.tex:671`
(`m(a⁺, P)`, `d(a⁻, b⁺, c⁺)`, `k(a⁻)`, `fw(a⁻, b⁺)`, `b_l(a⁻, b⁺)`, `b_r(a⁻, b⁻)`,
`s(a⁻, b⁻, c⁺)`), requiring `@P` to carry both polarities `±` on messages. -/
def RhoCombWellPolarized (Γ : PolarityEnv RhoCombName) : RhoCombProc → Prop
  | .zero => True
  | .msg a P => Γ.pos a ∧ Γ.pos (.quote P) ∧ Γ.neg (.quote P)
  | .dup a b c => Γ.neg a ∧ Γ.pos b ∧ Γ.pos c
  | .kill a => Γ.neg a
  | .fw a b => Γ.neg a ∧ Γ.pos b
  | .br a b => Γ.neg a ∧ Γ.neg b
  | .bl a b => Γ.neg a ∧ Γ.pos b
  | .sync a b c => Γ.neg a ∧ Γ.neg b ∧ Γ.pos c
  | .deref _ => True
  | .par P Q => RhoCombWellPolarized Γ P ∧ RhoCombWellPolarized Γ Q

/-- Each of the 6 core RHO combinator interaction rules preserves annotated polarities
(`main.tex:673-674`). -/
theorem rhoComb_core_rules_preserve_polarity (Γ : PolarityEnv RhoCombName) :
    (∀ a b c P, RhoCombWellPolarized Γ (.par (.dup a b c) (.msg a P)) →
      RhoCombWellPolarized Γ (.par (.msg b P) (.msg c P))) ∧
    (∀ a P, RhoCombWellPolarized Γ (.par (.kill a) (.msg a P)) →
      RhoCombWellPolarized Γ .zero) ∧
    (∀ a b P, RhoCombWellPolarized Γ (.par (.fw a b) (.msg a P)) →
      RhoCombWellPolarized Γ (.msg b P)) ∧
    (∀ a b P, RhoCombWellPolarized Γ (.par (.br a b) (.msg a P)) →
      RhoCombWellPolarized Γ (.fw b (.quote P))) ∧
    (∀ a b P, RhoCombWellPolarized Γ (.par (.bl a b) (.msg a P)) →
      RhoCombWellPolarized Γ (.fw (.quote P) b)) ∧
    (∀ a b c P, RhoCombWellPolarized Γ (.par (.sync a b c) (.msg a P)) →
      RhoCombWellPolarized Γ (.fw b c)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ ⟨⟨_, hb, hc⟩, ⟨_, hp1, hp2⟩⟩
    exact ⟨⟨hb, hp1, hp2⟩, ⟨hc, hp1, hp2⟩⟩
  · intro _ _ _; trivial
  · intro _ _ _ ⟨⟨_, hb⟩, ⟨_, hp1, hp2⟩⟩
    exact ⟨hb, hp1, hp2⟩
  · intro _ _ _ ⟨⟨_, hb⟩, ⟨_, hp1, _⟩⟩
    exact ⟨hb, hp1⟩
  · intro _ _ _ ⟨⟨_, hb⟩, ⟨_, _, hp2⟩⟩
    exact ⟨hp2, hb⟩
  · intro _ _ _ _ ⟨⟨_, hb, hc⟩, _⟩
    exact ⟨hb, hc⟩

/-! ### Strict RHO combinator calculus (omitting `*(@(P)) ≡ P`) -/

/-- Strict structural congruence on RHO combinators: only the commutative monoid laws for `|`
with `0` (omitting `*(@(P)) ≡ P`, which eliminates the spontaneous dereference collapse). -/
inductive StrictRhoCombStructCong : RhoCombProc → RhoCombProc → Prop where
  | refl (P : RhoCombProc) : StrictRhoCombStructCong P P
  | symm {P Q : RhoCombProc} : StrictRhoCombStructCong P Q → StrictRhoCombStructCong Q P
  | trans {P Q R : RhoCombProc} :
      StrictRhoCombStructCong P Q → StrictRhoCombStructCong Q R → StrictRhoCombStructCong P R
  | par_comm (P Q : RhoCombProc) : StrictRhoCombStructCong (.par P Q) (.par Q P)
  | par_assoc (P Q R : RhoCombProc) :
      StrictRhoCombStructCong (.par (.par P Q) R) (.par P (.par Q R))
  | par_zero (P : RhoCombProc) : StrictRhoCombStructCong (.par P .zero) P
  | par_congr {P P' Q Q' : RhoCombProc} :
      StrictRhoCombStructCong P P' → StrictRhoCombStructCong Q Q' →
      StrictRhoCombStructCong (.par P Q) (.par P' Q')

/-- Left identity `0 | P ≡_s P` in strict RHO combinator structural congruence. -/
theorem StrictRhoCombStructCong.zero_par (P : RhoCombProc) :
    StrictRhoCombStructCong (.par .zero P) P :=
  .trans (.par_comm .zero P) (.par_zero P)

/-- Single-step reduction in the strict RHO combinator calculus (same 7 rewrite rules, but closed
under `StrictRhoCombStructCong` without `*(@(P)) ≡ P`). -/
inductive StrictRhoCombRed : RhoCombProc → RhoCombProc → Prop where
  | dup (a b c : RhoCombName) (P : RhoCombProc) :
      StrictRhoCombRed (.par (.dup a b c) (.msg a P)) (.par (.msg b P) (.msg c P))
  | kill (a : RhoCombName) (P : RhoCombProc) :
      StrictRhoCombRed (.par (.kill a) (.msg a P)) .zero
  | fw (a b : RhoCombName) (P : RhoCombProc) :
      StrictRhoCombRed (.par (.fw a b) (.msg a P)) (.msg b P)
  | br (a b : RhoCombName) (P : RhoCombProc) :
      StrictRhoCombRed (.par (.br a b) (.msg a P)) (.fw b (.quote P))
  | bl (a b : RhoCombName) (P : RhoCombProc) :
      StrictRhoCombRed (.par (.bl a b) (.msg a P)) (.fw (.quote P) b)
  | sync (a b c : RhoCombName) (P : RhoCombProc) :
      StrictRhoCombRed (.par (.sync a b c) (.msg a P)) (.fw b c)
  | deref (a : RhoCombName) (P : RhoCombProc) :
      StrictRhoCombRed (.par (.deref a) (.msg a P)) P
  | par {P P' Q : RhoCombProc} :
      StrictRhoCombRed P P' → StrictRhoCombRed (.par P Q) (.par P' Q)
  | equiv {P P' Q' Q : RhoCombProc} :
      StrictRhoCombStructCong P P' → StrictRhoCombRed P' Q' → StrictRhoCombStructCong Q' Q →
      StrictRhoCombRed P Q

/-- Observation relation in the strict RHO combinator calculus (syntactic name equality, closed
under `StrictRhoCombStructCong`). -/
inductive StrictRhoCombBarb (N : Set RhoCombName) : RhoCombProc → RhoCombName → Prop where
  | out {x : RhoCombName} {P : RhoCombProc} :
      x ∈ N → StrictRhoCombBarb N (.msg x P) x
  | parL {P Q : RhoCombProc} {x : RhoCombName} :
      StrictRhoCombBarb N P x → StrictRhoCombBarb N (.par P Q) x
  | parR {P Q : RhoCombProc} {x : RhoCombName} :
      StrictRhoCombBarb N Q x → StrictRhoCombBarb N (.par P Q) x
  | equiv {P Q : RhoCombProc} {x : RhoCombName} :
      StrictRhoCombStructCong P Q → StrictRhoCombBarb N Q x → StrictRhoCombBarb N P x

/-- Barbed reduction system for the strict RHO combinator calculus. -/
def strictRhoCombBarbedSystem : BarbedSystem RhoCombProc RhoCombName where
  redSet := {p | StrictRhoCombRed p.1 p.2}
  barbSet := {t | StrictRhoCombBarb t.1 t.2.1 t.2.2}

/-- Reduction relation of `strictRhoCombBarbedSystem`. -/
@[simp]
theorem strictRhoCombBarbedSystem_red (P Q : RhoCombProc) :
    strictRhoCombBarbedSystem.red P Q ↔ StrictRhoCombRed P Q := by
  rfl

/-- Observation relation of `strictRhoCombBarbedSystem`. -/
@[simp]
theorem strictRhoCombBarbedSystem_barb (N : Set RhoCombName) (P : RhoCombProc) (x : RhoCombName) :
    strictRhoCombBarbedSystem.barb N P x ↔ StrictRhoCombBarb N P x := by
  rfl

/-- `N`-barbed bisimilarity in the strict RHO combinator calculus. -/
def strictRhoCombWeakBarbedBisim (N : Set RhoCombName) (P Q : RhoCombProc) : Prop :=
  strictRhoCombBarbedSystem.BarbedBisimilar N P Q

/-- Characterization of `strictRhoCombWeakBarbedBisim`. -/
theorem strictRhoCombWeakBarbedBisim_iff {N : Set RhoCombName} {P Q : RhoCombProc} :
    strictRhoCombWeakBarbedBisim N P Q ↔ strictRhoCombBarbedSystem.BarbedBisimilar N P Q := by
  rfl

private theorem strictRhoCombStructCong_interchange (A B C D : RhoCombProc) :
    StrictRhoCombStructCong (.par (.par A B) (.par C D)) (.par (.par C A) (.par D B)) := by
  refine .trans (.par_assoc A B (.par C D)) ?_
  refine .trans (.par_congr (.refl A) (.symm (.par_assoc B C D))) ?_
  refine .trans (.par_congr (.refl A) (.par_congr (.par_comm B C) (.refl D))) ?_
  refine .trans (.par_congr (.refl A) (.par_assoc C B D)) ?_
  refine .trans (.symm (.par_assoc A C (.par B D))) ?_
  exact .par_congr (.par_comm A C) (.par_comm B D)

/-- Definition 4 (Replication) (`main.tex:518-529`) STILL unfolds in 3 steps in the strict RHO
combinator calculus without `*(@(P)) ≡ P`. -/
theorem strictRhoRep_unfolds (x v w : RhoCombName) (P : RhoCombProc) :
    strictRhoCombBarbedSystem.MultiRed (rhoRep x v w P) (.par (rhoRep x v w P) P) := by
  let D := rhoDupRep x v w
  let Q := RhoCombProc.par D P
  have h1 : StrictRhoCombRed (rhoRep x v w P)
      (.par (.par (.msg v Q) (.msg w Q)) (.par (.fw v x) (.deref w))) := by
    have hc1 : StrictRhoCombStructCong (rhoRep x v w P)
        (.par (.par (.dup x v w) (.msg x Q)) (.par (.fw v x) (.deref w))) := by
      refine .trans (.par_comm _ _) ?_
      refine .trans (.par_assoc _ _ _) ?_
      refine .trans (.par_congr (.refl _) (.par_comm _ _)) ?_
      refine .trans (.symm (.par_assoc _ _ _)) ?_
      refine .trans (.par_congr (.par_assoc _ _ _) (.refl _)) ?_
      refine .trans (.par_congr (.par_congr (.refl _) (.par_comm _ _)) (.refl _)) ?_
      refine .trans (.par_congr (.symm (.par_assoc _ _ _)) (.refl _)) ?_
      exact .par_assoc _ _ _
    exact .equiv hc1 (.par (.dup x v w Q)) (.refl _)
  have h2 : StrictRhoCombRed (.par (.par (.msg v Q) (.msg w Q)) (.par (.fw v x) (.deref w)))
      (.par (.msg x Q) (.par (.deref w) (.msg w Q))) :=
    .equiv (strictRhoCombStructCong_interchange (.msg v Q) (.msg w Q) (.fw v x) (.deref w))
      (.par (.fw v x Q)) (.refl _)
  have h3 : StrictRhoCombRed (.par (.msg x Q) (.par (.deref w) (.msg w Q)))
      (.par (rhoRep x v w P) P) := by
    have hc1 : StrictRhoCombStructCong
        (.par (.msg x Q) (.par (.deref w) (.msg w Q)))
        (.par (.par (.deref w) (.msg w Q)) (.msg x Q)) := .par_comm _ _
    have hc2 : StrictRhoCombStructCong (.par Q (.msg x Q)) (.par (rhoRep x v w P) P) := by
      refine .trans (.par_comm _ _) ?_
      exact .symm (.par_assoc _ _ _)
    exact .equiv hc1 (.par (.deref w Q)) hc2
  exact strictRhoCombBarbedSystem.multiRed_trans
    (strictRhoCombBarbedSystem.multiRed_single h1)
    (strictRhoCombBarbedSystem.multiRed_trans
      (strictRhoCombBarbedSystem.multiRed_single h2)
      (strictRhoCombBarbedSystem.multiRed_single h3))

/-- Predicate asserting that a RHO combinator process has no top-level `deref` (`*a`) outside
message payloads and quotes. -/
def rhoCombIsTopDerefFree : RhoCombProc → Prop
  | .zero => True
  | .msg _ _ => True
  | .dup _ _ _ => True
  | .kill _ => True
  | .fw _ _ => True
  | .br _ _ => True
  | .bl _ _ => True
  | .sync _ _ _ => True
  | .deref _ => False
  | .par P Q => rhoCombIsTopDerefFree P ∧ rhoCombIsTopDerefFree Q

/-- `0` is top-deref-free. -/
@[simp] theorem rhoCombIsTopDerefFree_zero : rhoCombIsTopDerefFree .zero := by trivial
/-- `m(a, P)` is top-deref-free. -/
@[simp] theorem rhoCombIsTopDerefFree_msg (a : RhoCombName) (P : RhoCombProc) :
    rhoCombIsTopDerefFree (.msg a P) := by trivial
/-- `d(a, b, c)` is top-deref-free. -/
@[simp] theorem rhoCombIsTopDerefFree_dup (a b c : RhoCombName) :
    rhoCombIsTopDerefFree (.dup a b c) := by trivial
/-- `k(a)` is top-deref-free. -/
@[simp] theorem rhoCombIsTopDerefFree_kill (a : RhoCombName) :
    rhoCombIsTopDerefFree (.kill a) := by trivial
/-- `fw(a, b)` is top-deref-free. -/
@[simp] theorem rhoCombIsTopDerefFree_fw (a b : RhoCombName) :
    rhoCombIsTopDerefFree (.fw a b) := by trivial
/-- `b_r(a, b)` is top-deref-free. -/
@[simp] theorem rhoCombIsTopDerefFree_br (a b : RhoCombName) :
    rhoCombIsTopDerefFree (.br a b) := by trivial
/-- `b_l(a, b)` is top-deref-free. -/
@[simp] theorem rhoCombIsTopDerefFree_bl (a b : RhoCombName) :
    rhoCombIsTopDerefFree (.bl a b) := by trivial
/-- `s(a, b, c)` is top-deref-free. -/
@[simp] theorem rhoCombIsTopDerefFree_sync (a b c : RhoCombName) :
    rhoCombIsTopDerefFree (.sync a b c) := by trivial
/-- `*a` is not top-deref-free. -/
@[simp] theorem not_rhoCombIsTopDerefFree_deref (a : RhoCombName) :
    ¬ rhoCombIsTopDerefFree (.deref a) := by intro h; exact h
/-- `P | Q` is top-deref-free iff both `P` and `Q` are. -/
@[simp] theorem rhoCombIsTopDerefFree_par (P Q : RhoCombProc) :
    rhoCombIsTopDerefFree (.par P Q) ↔ rhoCombIsTopDerefFree P ∧ rhoCombIsTopDerefFree Q := by rfl

/-- Strict top-level combinator atoms (including `deref`). -/
inductive StrictRhoCombAtom : Type where
  | msg (a : RhoCombName) (P : RhoCombProc) : StrictRhoCombAtom
  | dup (a b c : RhoCombName) : StrictRhoCombAtom
  | kill (a : RhoCombName) : StrictRhoCombAtom
  | fw (a b : RhoCombName) : StrictRhoCombAtom
  | br (a b : RhoCombName) : StrictRhoCombAtom
  | bl (a b : RhoCombName) : StrictRhoCombAtom
  | sync (a b c : RhoCombName) : StrictRhoCombAtom
  | deref (a : RhoCombName) : StrictRhoCombAtom
  deriving DecidableEq

/-- Flatten a RHO combinator process strictly along `|` and `0` (not unfolding `*(@P)`). -/
def strictRhoCombFlat : RhoCombProc → Multiset StrictRhoCombAtom
  | .zero => 0
  | .msg a P => {.msg a P}
  | .dup a b c => {.dup a b c}
  | .kill a => {.kill a}
  | .fw a b => {.fw a b}
  | .br a b => {.br a b}
  | .bl a b => {.bl a b}
  | .sync a b c => {.sync a b c}
  | .deref a => {.deref a}
  | .par P Q => strictRhoCombFlat P + strictRhoCombFlat Q

/-- `strictRhoCombFlat` of `0`. -/
@[simp] theorem strictRhoCombFlat_zero : strictRhoCombFlat .zero = 0 := by rfl
/-- `strictRhoCombFlat` of `m(a, P)`. -/
@[simp] theorem strictRhoCombFlat_msg (a : RhoCombName) (P : RhoCombProc) :
    strictRhoCombFlat (.msg a P) = {.msg a P} := by rfl
/-- `strictRhoCombFlat` of `d(a, b, c)`. -/
@[simp] theorem strictRhoCombFlat_dup (a b c : RhoCombName) :
    strictRhoCombFlat (.dup a b c) = {.dup a b c} := by rfl
/-- `strictRhoCombFlat` of `k(a)`. -/
@[simp] theorem strictRhoCombFlat_kill (a : RhoCombName) :
    strictRhoCombFlat (.kill a) = {.kill a} := by rfl
/-- `strictRhoCombFlat` of `fw(a, b)`. -/
@[simp] theorem strictRhoCombFlat_fw (a b : RhoCombName) :
    strictRhoCombFlat (.fw a b) = {.fw a b} := by rfl
/-- `strictRhoCombFlat` of `b_r(a, b)`. -/
@[simp] theorem strictRhoCombFlat_br (a b : RhoCombName) :
    strictRhoCombFlat (.br a b) = {.br a b} := by rfl
/-- `strictRhoCombFlat` of `b_l(a, b)`. -/
@[simp] theorem strictRhoCombFlat_bl (a b : RhoCombName) :
    strictRhoCombFlat (.bl a b) = {.bl a b} := by rfl
/-- `strictRhoCombFlat` of `s(a, b, c)`. -/
@[simp] theorem strictRhoCombFlat_sync (a b c : RhoCombName) :
    strictRhoCombFlat (.sync a b c) = {.sync a b c} := by rfl
/-- `strictRhoCombFlat` of `P | Q`. -/
@[simp] theorem strictRhoCombFlat_par (P Q : RhoCombProc) :
    strictRhoCombFlat (.par P Q) = strictRhoCombFlat P + strictRhoCombFlat Q := by rfl

/-- Strict structural congruence preserves `rhoCombIsTopDerefFree` and `strictRhoCombFlat`. -/
theorem strictRhoCombStructCong_flat {P Q : RhoCombProc} (h : StrictRhoCombStructCong P Q) :
    (rhoCombIsTopDerefFree P ↔ rhoCombIsTopDerefFree Q) ∧
    strictRhoCombFlat P = strictRhoCombFlat Q := by
  induction h with
  | refl _ => exact ⟨Iff.rfl, rfl⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₁.2.trans ih₂.2⟩
  | par_comm P Q =>
    exact ⟨⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁⟩⟩,
           add_comm (strictRhoCombFlat P) (strictRhoCombFlat Q)⟩
  | par_assoc P Q R =>
    exact ⟨⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨⟨h₁, h₂⟩, h₃⟩⟩,
           add_assoc (strictRhoCombFlat P) (strictRhoCombFlat Q) (strictRhoCombFlat R)⟩
  | par_zero P =>
    exact ⟨⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, trivial⟩⟩, add_zero (strictRhoCombFlat P)⟩
  | par_congr _ _ ih₁ ih₂ =>
    exact ⟨and_congr ih₁.1 ih₂.1, congrArg₂ (· + ·) ih₁.2 ih₂.2⟩

/-- Formalization of Remark 1 (`main.tex:792-802`): in the strict RHO combinator calculus (omitting
`*(@(P)) ≡ P`), no reduction step introduces a top-level `*a` term, so `rhoCombIsTopDerefFree` is
preserved by reduction. -/
theorem strictRhoCombRed_preserves_topDerefFree {P Q : RhoCombProc} (h : StrictRhoCombRed P Q)
    (hP : rhoCombIsTopDerefFree P) : rhoCombIsTopDerefFree Q := by
  induction h with
  | dup _ _ _ _ => exact ⟨trivial, trivial⟩
  | kill _ _ => exact trivial
  | fw _ _ _ => exact trivial
  | br _ _ _ => exact trivial
  | bl _ _ _ => exact trivial
  | sync _ _ _ _ => exact trivial
  | deref _ _ => exact hP.1.elim
  | par _ ih => exact ⟨ih hP.1, hP.2⟩
  | equiv h₁ _ h₂ ih =>
    exact (strictRhoCombStructCong_flat h₂).1.1 (ih ((strictRhoCombStructCong_flat h₁).1.1 hP))

/-- Exact 6-case multiset-rewrite relation on `strictRhoCombFlat` for top-deref-free strict RHO
combinator processes. -/
def StrictRhoCombDerefFreeStep (M₁ M₂ : Multiset StrictRhoCombAtom) : Prop :=
  (∃ a b c P R, M₁ = {.dup a b c, .msg a P} + R ∧ M₂ = {.msg b P, .msg c P} + R) ∨
  (∃ a P R, M₁ = {.kill a, .msg a P} + R ∧ M₂ = R) ∨
  (∃ a b P R, M₁ = {.fw a b, .msg a P} + R ∧ M₂ = {.msg b P} + R) ∨
  (∃ a b P R, M₁ = {.br a b, .msg a P} + R ∧ M₂ = {.fw b (.quote P)} + R) ∨
  (∃ a b P R, M₁ = {.bl a b, .msg a P} + R ∧ M₂ = {.fw (.quote P) b} + R) ∨
  (∃ a b c P R, M₁ = {.sync a b c, .msg a P} + R ∧ M₂ = {.fw b c} + R)

/-- Every strict RHO reduction from a top-deref-free process induces a
`StrictRhoCombDerefFreeStep` on `strictRhoCombFlat`. -/
theorem strictRhoCombRed_derefFreeStep {P Q : RhoCombProc} (h : StrictRhoCombRed P Q)
    (hP : rhoCombIsTopDerefFree P) :
    StrictRhoCombDerefFreeStep (strictRhoCombFlat P) (strictRhoCombFlat Q) := by
  induction h with
  | dup a b c P =>
    left
    refine ⟨a, b, c, P, 0, ?_, ?_⟩ <;> simp [strictRhoCombFlat]
  | kill a P =>
    right; left
    refine ⟨a, P, 0, ?_, ?_⟩ <;> simp [strictRhoCombFlat]
  | fw a b P =>
    right; right; left
    refine ⟨a, b, P, 0, ?_, ?_⟩ <;> simp [strictRhoCombFlat]
  | br a b P =>
    right; right; right; left
    refine ⟨a, b, P, 0, ?_, ?_⟩ <;> simp [strictRhoCombFlat]
  | bl a b P =>
    right; right; right; right; left
    refine ⟨a, b, P, 0, ?_, ?_⟩ <;> simp [strictRhoCombFlat]
  | sync a b c P =>
    right; right; right; right; right
    refine ⟨a, b, c, P, 0, ?_, ?_⟩ <;> simp [strictRhoCombFlat]
  | deref _ _ => exact hP.1.elim
  | @par P₁ P₁' Q₁ _ ih =>
    rcases ih hP.1 with
      ⟨a, b, c, P, R, h₁, h₂⟩ | ⟨a, P, R, h₁, h₂⟩ | ⟨a, b, P, R, h₁, h₂⟩ |
      ⟨a, b, P, R, h₁, h₂⟩ | ⟨a, b, P, R, h₁, h₂⟩ | ⟨a, b, c, P, R, h₁, h₂⟩
    · left
      exact ⟨a, b, c, P, R + strictRhoCombFlat Q₁,
        by simp [strictRhoCombFlat, h₁], by simp [strictRhoCombFlat, h₂]⟩
    · right; left
      exact ⟨a, P, R + strictRhoCombFlat Q₁,
        by simp [strictRhoCombFlat, h₁], by simp [strictRhoCombFlat, h₂]⟩
    · right; right; left
      exact ⟨a, b, P, R + strictRhoCombFlat Q₁,
        by simp [strictRhoCombFlat, h₁], by simp [strictRhoCombFlat, h₂]⟩
    · right; right; right; left
      exact ⟨a, b, P, R + strictRhoCombFlat Q₁,
        by simp [strictRhoCombFlat, h₁], by simp [strictRhoCombFlat, h₂]⟩
    · right; right; right; right; left
      exact ⟨a, b, P, R + strictRhoCombFlat Q₁,
        by simp [strictRhoCombFlat, h₁], by simp [strictRhoCombFlat, h₂]⟩
    · right; right; right; right; right
      exact ⟨a, b, c, P, R + strictRhoCombFlat Q₁,
        by simp [strictRhoCombFlat, h₁], by simp [strictRhoCombFlat, h₂]⟩
  | equiv h₁ _ h₂ ih =>
    have hP' := (strictRhoCombStructCong_flat h₁).1.1 hP
    rw [(strictRhoCombStructCong_flat h₁).2, ← (strictRhoCombStructCong_flat h₂).2]
    exact ih hP'

private theorem strictRhoCombBarb_of_mem_flat {N : Set RhoCombName} {x : RhoCombName}
    (hx : x ∈ N) {R : RhoCombProc} :
    ∀ (P : RhoCombProc), StrictRhoCombAtom.msg x R ∈ strictRhoCombFlat P →
      StrictRhoCombBarb N P x
  | .zero, hR => by simp [strictRhoCombFlat] at hR
  | .msg a Q, hR => by
    simp only [strictRhoCombFlat, Multiset.mem_singleton] at hR
    injection hR with hxa _
    subst hxa
    exact .out hx
  | .dup _ _ _, hR => by simp [strictRhoCombFlat] at hR
  | .kill _, hR => by simp [strictRhoCombFlat] at hR
  | .fw _ _, hR => by simp [strictRhoCombFlat] at hR
  | .br _ _, hR => by simp [strictRhoCombFlat] at hR
  | .bl _ _, hR => by simp [strictRhoCombFlat] at hR
  | .sync _ _ _, hR => by simp [strictRhoCombFlat] at hR
  | .deref _, hR => by simp [strictRhoCombFlat] at hR
  | .par P₁ P₂, hR => by
    simp only [strictRhoCombFlat, Multiset.mem_add] at hR
    rcases hR with h₁ | h₂
    · exact .parL (strictRhoCombBarb_of_mem_flat hx P₁ h₁)
    · exact .parR (strictRhoCombBarb_of_mem_flat hx P₂ h₂)

/-- Exact barb characterization in the strict RHO combinator calculus via `strictRhoCombFlat`. -/
theorem strictRhoCombBarb_iff_flat {N : Set RhoCombName} {P : RhoCombProc} {x : RhoCombName} :
    StrictRhoCombBarb N P x ↔
      (∃ R, StrictRhoCombAtom.msg x R ∈ strictRhoCombFlat P) ∧ x ∈ N := by
  constructor
  · intro h
    induction h with
    | @out x P₀ hx => exact ⟨⟨P₀, by simp [strictRhoCombFlat]⟩, hx⟩
    | parL _ ih =>
      rcases ih with ⟨⟨R, hR⟩, hx⟩
      exact ⟨⟨R, by simp [strictRhoCombFlat, hR]⟩, hx⟩
    | parR _ ih =>
      rcases ih with ⟨⟨R, hR⟩, hx⟩
      exact ⟨⟨R, by simp [strictRhoCombFlat, hR]⟩, hx⟩
    | equiv hcong _ ih =>
      rw [(strictRhoCombStructCong_flat hcong).2]
      exact ih
  · rintro ⟨⟨R, hR⟩, hx⟩
    exact strictRhoCombBarb_of_mem_flat hx P hR

end Papers.arxiv_1703_07054
