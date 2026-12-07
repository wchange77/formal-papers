module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justus Fasse, Bart Jacobs, "Modular
   termination verification with a higher-order concurrent separation logic (Intermediate
   report)", arXiv:2212.14126, https://arxiv.org/abs/2212.14126. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Papers.arxiv_2212_14126.Syntax

/-!
# Operational Semantics of HeapLang^<

This module defines the big-step semantics for atomic blocks (Figure 4), the head-step semantics
(Figure 3 plus standard HeapLang pure head steps), primitive steps via evaluation contexts,
thread-pool steps, and divergence (Definition 2) for HeapLang^< (`arXiv:2212.14126`, Section 2).

## Main definitions

- `BigStep`: big-step evaluation relation `e, σ ⇒ v, σ'` for atomic blocks (Figure 4).
- `HeadStep`: head-step reduction `(e, σ) →_h[κ] (e', σ', efs)` (Figure 3).
- `PrimStep`: primitive reduction lifting `HeadStep` through evaluation contexts `Ectx`.
- `TpStep`: interleaved concurrent thread-pool reduction `ρ →_tp[κ] ρ'`.
- `heapLangLTS`: `Cslib.LTS` instance packaging `TpStep`.
- `Diverges`: existence of an infinite thread-pool execution starting at `ρ` (Definition 2).

## Main results

- `bigStep_deterministic`: the big-step relation `BigStep` is deterministic (Figure 4 caption).
- `bigStep_dom_eq`: big-step evaluation preserves the allocated heap domain.
- `fill_primStep` and `fill_primStep_inv`: evaluation-context lifting and inversion for `PrimStep`.
- `diverges_iff_exists_omegaExecution`: equivalence between `Diverges` and
  `Cslib.LTS.OmegaExecution` on `heapLangLTS`.
-/

public section

namespace Papers.arxiv_2212_14126

/-! ### Big-step evaluation for `AtomicBlock` (Figure 4) -/

/-- Big-step evaluation relation `e, σ ⇒ v, σ'` for the subset of HeapLang^< supported inside
`AtomicBlock` (Figure 4, plus conditional and structural pure constructors used in Section 4).
Evaluation proceeds right-to-left, matching HeapLang^<. -/
public inductive BigStep : Expr → State → Val → State → Prop where
  /-- Value evaluates to itself. -/
  | val (v : Val) (σ : State) : BigStep (.val v) σ v σ
  /-- Recursive function evaluates to a closure value. -/
  | recE (f x : Binder) (e : Expr) (σ : State) : BigStep (.recE f x e) σ (.recV f x e) σ
  /-- Unary operation evaluation. -/
  | unOp {op : UnOp} {e : Expr} {σ σ' : State} {v w : Val}
      (he : BigStep e σ v σ') (hop : unOpEval op v = some w) :
      BigStep (.unOp op e) σ w σ'
  /-- Right-to-left binary operation evaluation. -/
  | binOp {op : BinOp} {e₁ e₂ : Expr} {σ σ' σ'' : State} {v₁ v₂ w : Val}
      (h₂ : BigStep e₂ σ v₂ σ') (h₁ : BigStep e₁ σ' v₁ σ'')
      (hop : binOpEval op v₁ v₂ = some w) :
      BigStep (.binOp op e₁ e₂) σ w σ''
  /-- Conditional true branch (used inside `AtomicBlock` in Figure 16). -/
  | iteTrue {e e₁ e₂ : Expr} {σ σ' σ'' : State} {v : Val}
      (hc : BigStep e σ (boolV true) σ') (h₁ : BigStep e₁ σ' v σ'') :
      BigStep (.ite e e₁ e₂) σ v σ''
  /-- Conditional false branch (used inside `AtomicBlock` in Figure 16). -/
  | iteFalse {e e₁ e₂ : Expr} {σ σ' σ'' : State} {v : Val}
      (hc : BigStep e σ (boolV false) σ') (h₂ : BigStep e₂ σ' v σ'') :
      BigStep (.ite e e₁ e₂) σ v σ''
  /-- Right-to-left pair evaluation. -/
  | pair {e₁ e₂ : Expr} {σ σ' σ'' : State} {v₁ v₂ : Val}
      (h₂ : BigStep e₂ σ v₂ σ') (h₁ : BigStep e₁ σ' v₁ σ'') :
      BigStep (.pair e₁ e₂) σ (.pairV v₁ v₂) σ''
  /-- First projection. -/
  | fst {e : Expr} {σ σ' : State} {v₁ v₂ : Val}
      (he : BigStep e σ (.pairV v₁ v₂) σ') : BigStep (.fst e) σ v₁ σ'
  /-- Second projection. -/
  | snd {e : Expr} {σ σ' : State} {v₁ v₂ : Val}
      (he : BigStep e σ (.pairV v₁ v₂) σ') : BigStep (.snd e) σ v₂ σ'
  /-- Left injection. -/
  | injL {e : Expr} {σ σ' : State} {v : Val}
      (he : BigStep e σ v σ') : BigStep (.injL e) σ (.injLV v) σ'
  /-- Right injection. -/
  | injR {e : Expr} {σ σ' : State} {v : Val}
      (he : BigStep e σ v σ') : BigStep (.injR e) σ (.injRV v) σ'
  /-- Heap load `!e`. -/
  | load {e : Expr} {σ σ' : State} {l : Loc} {v : Val}
      (he : BigStep e σ (locV l) σ') (hl : σ'.heap.lookup l = some v) :
      BigStep (.load e) σ v σ'
  /-- Right-to-left heap store `e₁ ← e₂`. -/
  | store {e₁ e₂ : Expr} {σ σ' σ'' : State} {l : Loc} {v w : Val}
      (h₂ : BigStep e₂ σ w σ') (h₁ : BigStep e₁ σ' (locV l) σ'')
      (hl : σ''.heap.lookup l = some v) :
      BigStep (.store e₁ e₂) σ unitV { σ'' with heap := σ''.heap.insert l w }
  /-- Call-permission burn inside an atomic block. -/
  | burn {e₁ e₂ : Expr} {cp cp' : CP} {n : ℤ} {σ σ' σ'' : State} {v : Val}
      (h₂ : BigStep e₂ σ (intV n) σ') (hn : 0 ≤ n) (hlt : cp' < cp)
      (hmem : cp ∈ σ'.callPerms)
      (h₁ : BigStep e₁ (σ'.burnCallPerm cp n.toNat cp') v σ'') :
      BigStep (.burn e₁ cp e₂ cp') σ v σ''
  /-- Right-to-left function application inside an atomic block. -/
  | app {e₁ e₂ body : Expr} {f x : Binder} {σ σ' σ'' σ''' : State} {v w : Val}
      (h₂ : BigStep e₂ σ v σ') (h₁ : BigStep e₁ σ' (.recV f x body) σ'')
      (hbody : BigStep (subst' f (.recV f x body) (subst' x v body)) σ'' w σ''') :
      BigStep (.app e₁ e₂) σ w σ'''

/-- `BigStep` is deterministic (Figure 4 caption). -/
public theorem bigStep_deterministic {e : Expr} {σ : State} {v₁ v₂ : Val} {σ₁ σ₂ : State}
    (h₁ : BigStep e σ v₁ σ₁) (h₂ : BigStep e σ v₂ σ₂) : v₁ = v₂ ∧ σ₁ = σ₂ := by
  induction h₁ generalizing v₂ σ₂ with
  | val => cases h₂; exact ⟨rfl, rfl⟩
  | recE => cases h₂; exact ⟨rfl, rfl⟩
  | unOp _ hop ih =>
    cases h₂ with | unOp he' hop' =>
      obtain ⟨rfl, rfl⟩ := ih he'
      rw [hop] at hop'
      exact ⟨Option.some.inj hop', rfl⟩
  | binOp _ _ hop ih₂ ih₁ =>
    cases h₂ with | binOp h₂' h₁' hop' =>
      obtain ⟨rfl, rfl⟩ := ih₂ h₂'
      obtain ⟨rfl, rfl⟩ := ih₁ h₁'
      rw [hop] at hop'
      exact ⟨Option.some.inj hop', rfl⟩
  | iteTrue _ _ ihc ih₁ =>
    cases h₂ with
    | iteTrue hc' h₁' =>
      obtain ⟨_, rfl⟩ := ihc hc'
      exact ih₁ h₁'
    | iteFalse hc' _ =>
      obtain ⟨heq, _⟩ := ihc hc'
      cases heq
  | iteFalse _ _ ihc ih₂ =>
    cases h₂ with
    | iteTrue hc' _ =>
      obtain ⟨heq, _⟩ := ihc hc'
      cases heq
    | iteFalse hc' h₂' =>
      obtain ⟨_, rfl⟩ := ihc hc'
      exact ih₂ h₂'
  | pair _ _ ih₂ ih₁ =>
    cases h₂ with | pair h₂' h₁' =>
      obtain ⟨rfl, rfl⟩ := ih₂ h₂'
      obtain ⟨rfl, rfl⟩ := ih₁ h₁'
      exact ⟨rfl, rfl⟩
  | fst _ ih =>
    cases h₂ with | fst he' =>
      obtain ⟨heq, rfl⟩ := ih he'
      cases heq
      exact ⟨rfl, rfl⟩
  | snd _ ih =>
    cases h₂ with | snd he' =>
      obtain ⟨heq, rfl⟩ := ih he'
      cases heq
      exact ⟨rfl, rfl⟩
  | injL _ ih =>
    cases h₂ with | injL he' =>
      obtain ⟨rfl, rfl⟩ := ih he'
      exact ⟨rfl, rfl⟩
  | injR _ ih =>
    cases h₂ with | injR he' =>
      obtain ⟨rfl, rfl⟩ := ih he'
      exact ⟨rfl, rfl⟩
  | load _ hl ih =>
    cases h₂ with | load he' hl' =>
      obtain ⟨heq, rfl⟩ := ih he'
      cases heq
      rw [hl] at hl'
      exact ⟨Option.some.inj hl', rfl⟩
  | store _ _ _ ih₂ ih₁ =>
    cases h₂ with | store h₂' h₁' _ =>
      obtain ⟨rfl, rfl⟩ := ih₂ h₂'
      obtain ⟨heq, rfl⟩ := ih₁ h₁'
      cases heq
      exact ⟨rfl, rfl⟩
  | burn _ _ _ _ _ ih₂ ih₁ =>
    cases h₂ with | burn h₂' _ _ _ h₁' =>
      obtain ⟨heq, rfl⟩ := ih₂ h₂'
      cases heq
      exact ih₁ h₁'
  | app _ _ _ ih₂ ih₁ ihb =>
    cases h₂ with | app h₂' h₁' hbody' =>
      obtain ⟨rfl, rfl⟩ := ih₂ h₂'
      obtain ⟨heq, rfl⟩ := ih₁ h₁'
      cases heq
      exact ihb hbody'

/-- Big-step evaluation preserves the allocated domain of the heap. -/
public theorem bigStep_dom_eq {e : Expr} {σ σ' : State} {v : Val} (h : BigStep e σ v σ') :
    ∀ l : Loc, (σ'.heap.lookup l).isSome ↔ (σ.heap.lookup l).isSome := by
  induction h with
  | val | recE => intro _; rfl
  | unOp _ _ ih | fst _ ih | snd _ ih | injL _ ih | injR _ ih | load _ _ ih => exact ih
  | binOp _ _ _ ih₂ ih₁ | iteTrue _ _ ih₂ ih₁ | iteFalse _ _ ih₂ ih₁ | pair _ _ ih₂ ih₁ =>
    intro l; exact (ih₁ l).trans (ih₂ l)
  | @store _ _ _ _ _ l _ _ _ _ hl ih₂ ih₁ =>
    intro k
    by_cases hkl : k = l
    · subst hkl
      simp only [Heap.lookup_insert_self, Option.isSome_some, true_iff]
      rw [← ih₂, ← ih₁, hl]
      rfl
    · simp only [Heap.lookup_insert_ne hkl]
      exact (ih₁ k).trans (ih₂ k)
  | burn _ _ _ _ _ ih₂ ih₁ =>
    intro l
    rw [State.burnCallPerm_heap] at ih₁
    exact (ih₁ l).trans (ih₂ l)
  | app _ _ _ ih₂ ih₁ ihb =>
    intro l
    exact ((ihb l).trans (ih₁ l)).trans (ih₂ l)

/-- Big-step evaluation leaves the set of prophecy identifiers unchanged. -/
public theorem bigStep_prophs_eq {e : Expr} {σ σ' : State} {v : Val} (h : BigStep e σ v σ') :
    σ'.prophs = σ.prophs := by
  induction h with
  | val | recE => rfl
  | unOp _ _ ih | fst _ ih | snd _ ih | injL _ ih | injR _ ih | load _ _ ih => exact ih
  | binOp _ _ _ ih₂ ih₁ | iteTrue _ _ ih₂ ih₁ | iteFalse _ _ ih₂ ih₁
  | pair _ _ ih₂ ih₁ | store _ _ _ ih₂ ih₁ =>
    exact ih₁.trans ih₂
  | burn _ _ _ _ _ ih₂ ih₁ =>
    rw [State.burnCallPerm_prophs] at ih₁
    exact ih₁.trans ih₂
  | app _ _ _ ih₂ ih₁ ihb =>
    exact (ihb.trans ih₁).trans ih₂

/-! ### Head-step, primitive-step, and thread-pool reduction (Figure 3) -/

/-- Head-step reduction `(e₁, σ₁) →_h[κ] (e₂, σ₂, efs)` of HeapLang^< (Figure 3 plus standard
pure HeapLang head reductions). -/
public inductive HeadStep :
    Expr → State → List Observation → Expr → State → List Expr → Prop where
  /-- Pure recursive function reduction. -/
  | recS (f x : Binder) (e : Expr) (σ : State) :
      HeadStep (.recE f x e) σ [] (.val (.recV f x e)) σ []
  /-- Pure pair value construction. -/
  | pairS (v₁ v₂ : Val) (σ : State) :
      HeadStep (.pair (.val v₁) (.val v₂)) σ [] (.val (.pairV v₁ v₂)) σ []
  /-- Pure left injection value construction. -/
  | injLS (v : Val) (σ : State) :
      HeadStep (.injL (.val v)) σ [] (.val (.injLV v)) σ []
  /-- Pure right injection value construction. -/
  | injRS (v : Val) (σ : State) :
      HeadStep (.injR (.val v)) σ [] (.val (.injRV v)) σ []
  /-- Pure beta reduction of a recursive closure. -/
  | betaS (f x : Binder) (e : Expr) (v : Val) (σ : State) :
      HeadStep (.app (.val (.recV f x e)) (.val v)) σ []
        (subst' f (.recV f x e) (subst' x v e)) σ []
  /-- Pure unary operation evaluation. -/
  | unOpS {op : UnOp} {v w : Val} (σ : State) (h : unOpEval op v = some w) :
      HeadStep (.unOp op (.val v)) σ [] (.val w) σ []
  /-- Pure binary operation evaluation. -/
  | binOpS {op : BinOp} {v₁ v₂ w : Val} (σ : State) (h : binOpEval op v₁ v₂ = some w) :
      HeadStep (.binOp op (.val v₁) (.val v₂)) σ [] (.val w) σ []
  /-- Pure conditional true branch. -/
  | iteTrueS (e₁ e₂ : Expr) (σ : State) :
      HeadStep (.ite (.val (boolV true)) e₁ e₂) σ [] e₁ σ []
  /-- Pure conditional false branch. -/
  | iteFalseS (e₁ e₂ : Expr) (σ : State) :
      HeadStep (.ite (.val (boolV false)) e₁ e₂) σ [] e₂ σ []
  /-- Pure first projection. -/
  | fstS (v₁ v₂ : Val) (σ : State) :
      HeadStep (.fst (.val (.pairV v₁ v₂))) σ [] (.val v₁) σ []
  /-- Pure second projection. -/
  | sndS (v₁ v₂ : Val) (σ : State) :
      HeadStep (.snd (.val (.pairV v₁ v₂))) σ [] (.val v₂) σ []
  /-- Pure sum elimination on `Inl`, reducing to a function application (Figure 6 caption). -/
  | caseLS (v : Val) (e₁ e₂ : Expr) (σ : State) :
      HeadStep (.case (.val (.injLV v)) e₁ e₂) σ [] (.app e₁ (.val v)) σ []
  /-- Pure sum elimination on `Inr`, reducing to a function application (Figure 6 caption). -/
  | caseRS (v : Val) (e₁ e₂ : Expr) (σ : State) :
      HeadStep (.case (.val (.injRV v)) e₁ e₂) σ [] (.app e₂ (.val v)) σ []
  /-- Impure block allocation `Alloc(z, v)` (Figure 3). -/
  | allocS {z : ℤ} {v : Val} {l : Loc} (σ : State) (hz : 0 < z)
      (hfresh : ∀ i : ℤ, 0 ≤ i → i < z → σ.heap.lookup (l + i) = none) :
      HeadStep (.alloc (.val (intV z)) (.val v)) σ [] (.val (locV l))
        { σ with heap := σ.heap.insertRange l z.toNat v } []
  /-- Impure deallocation `Free(l)` (Figure 3). -/
  | freeS {l : Loc} {v : Val} (σ : State) (hl : σ.heap.lookup l = some v) :
      HeadStep (.free (.val (locV l))) σ [] (.val unitV)
        { σ with heap := σ.heap.erase l } []
  /-- Impure load `!l` (Figure 3). -/
  | loadS {l : Loc} {v : Val} (σ : State) (hl : σ.heap.lookup l = some v) :
      HeadStep (.load (.val (locV l))) σ [] (.val v) σ []
  /-- Impure store `l ← w` (Figure 3). -/
  | storeS {l : Loc} {v w : Val} (σ : State) (hl : σ.heap.lookup l = some v) :
      HeadStep (.store (.val (locV l)) (.val w)) σ [] (.val unitV)
        { σ with heap := σ.heap.insert l w } []
  /-- Impure successful `CmpXchg(l, w₁, w₂)` (Figure 3). -/
  | cmpXchgTrueS {l : Loc} {v w₁ w₂ : Val} (σ : State) (hl : σ.heap.lookup l = some v)
      (hsafe : valsCompareSafe v w₁) (heq : v = w₁) :
      HeadStep (.cmpXchg (.val (locV l)) (.val w₁) (.val w₂)) σ []
        (.val (.pairV v (boolV true))) { σ with heap := σ.heap.insert l w₂ } []
  /-- Impure failed `CmpXchg(l, w₁, w₂)` (Figure 3). -/
  | cmpXchgFalseS {l : Loc} {v w₁ w₂ : Val} (σ : State) (hl : σ.heap.lookup l = some v)
      (hsafe : valsCompareSafe v w₁) (hne : v ≠ w₁) :
      HeadStep (.cmpXchg (.val (locV l)) (.val w₁) (.val w₂)) σ []
        (.val (.pairV v (boolV false))) σ []
  /-- Impure atomic exchange `Xchg(l, w)` (Figure 3). -/
  | xchgS {l : Loc} {v w : Val} (σ : State) (hl : σ.heap.lookup l = some v) :
      HeadStep (.xchg (.val (locV l)) (.val w)) σ [] (.val v)
        { σ with heap := σ.heap.insert l w } []
  /-- Impure fetch-and-add `FAA(l, z₂)` (Figure 3). -/
  | faaS {l : Loc} {z₁ z₂ : ℤ} (σ : State) (hl : σ.heap.lookup l = some (intV z₁)) :
      HeadStep (.faa (.val (locV l)) (.val (intV z₂))) σ [] (.val (intV z₁))
        { σ with heap := σ.heap.insert l (intV (z₁ + z₂)) } []
  /-- Call-permission burn step `Burn(e, cp, n, cp')` (Figure 3). -/
  | burnS (e : Expr) {cp cp' : CP} {n : ℤ} (σ : State)
      (hmem : cp ∈ σ.callPerms) (hlt : cp' < cp) (hn : 0 ≤ n) :
      HeadStep (.burn e cp (.val (intV n)) cp') σ [] e
        (σ.burnCallPerm cp n.toNat cp') []
  /-- Atomic block reduction via `BigStep` (Figure 3). -/
  | atomicBlockS {e : Expr} {σ σ' : State} {v : Val} (hbig : BigStep e σ v σ') :
      HeadStep (.atomicBlock e) σ [] (.val v) σ' []
  /-- Thread creation `Fork e` (Figure 3). -/
  | forkS (e : Expr) (σ : State) :
      HeadStep (.fork e) σ [] (.val unitV) σ [e]
  /-- Prophecy allocation `NewProph` (Figure 3). -/
  | newProphS {p : ProphId} (σ : State) (hfresh : p ∉ σ.prophs) :
      HeadStep .newProph σ [] (.val (.litV (.proph p)))
        { σ with prophs := insert p σ.prophs } []
  /-- Prophecy resolution `Resolve e at p to w` (Figure 3). -/
  | resolveS {e : Expr} {σ σ' : State} {κ : List Observation} {v w : Val} {p : ProphId}
      {efs : List Expr} (he : HeadStep e σ κ (.val v) σ' efs) :
      HeadStep (.resolve e (.val (.litV (.proph p))) (.val w)) σ
        (κ ++ [(p, (v, w))]) (.val v) σ' efs

/-- Values never take a head step. -/
public theorem headStep_ne_val {e₁ e₂ : Expr} {σ₁ σ₂ : State} {κ : List Observation}
    {efs : List Expr} (h : HeadStep e₁ σ₁ κ e₂ σ₂ efs) (v : Val) : e₁ ≠ .val v := by
  cases h <;> simp

/-- If `K.fill e` takes a head step for a non-empty evaluation context `K`, then `e` must already
be a value (in fact `K.fill e` can only take a head step when `K` is filled with a value, which
itself cannot happen for non-empty `K` except possibly inside `resolveL` — wait: even for
`resolveL`, the inner `K'` is non-empty, so `e` must be a value!). -/
public theorem headStep_fillNonEmpty_isVal {K : NonEmptyEctx} {e e₂ : Expr} {σ₁ σ₂ : State}
    {κ : List Observation} {efs : List Expr}
    (h : HeadStep (K.fill e) σ₁ κ e₂ σ₂ efs) : ∃ v, e = .val v := by
  generalize heq : K.fill e = e₁ at h
  cases K with
  | resolveL K' v₂ v₃ =>
    cases h with
    | resolveS he =>
      simp only [NonEmptyEctx.fill, Expr.resolve.injEq] at heq
      exact headStep_fillNonEmpty_isVal (heq.1.symm ▸ he)
    | _ => simp only [NonEmptyEctx.fill, reduceCtorEq] at heq
  | _ =>
    cases h <;> simp only [NonEmptyEctx.fill, reduceCtorEq] at heq
    all_goals
      simp only [Expr.app.injEq, Expr.unOp.injEq, Expr.binOp.injEq, Expr.ite.injEq,
        Expr.pair.injEq, Expr.fst.injEq, Expr.snd.injEq, Expr.injL.injEq, Expr.injR.injEq,
        Expr.case.injEq, Expr.alloc.injEq, Expr.free.injEq, Expr.load.injEq, Expr.store.injEq,
        Expr.cmpXchg.injEq, Expr.xchg.injEq, Expr.faa.injEq, Expr.resolve.injEq,
        Expr.burn.injEq] at heq
      first
      | exact ⟨_, (Ectx.fill_eq_val_iff _ e _).mp heq.1 |>.2⟩
      | exact ⟨_, (Ectx.fill_eq_val_iff _ e _).mp heq.2 |>.2⟩
      | exact ⟨_, (Ectx.fill_eq_val_iff _ e _).mp heq.2.1 |>.2⟩
      | exact ⟨_, (Ectx.fill_eq_val_iff _ e _).mp heq.2.2 |>.2⟩
      | exact ⟨_, (Ectx.fill_eq_val_iff _ e _).mp heq.2.2.1 |>.2⟩
      | exact ⟨_, (Ectx.fill_eq_val_iff _ e _).mp heq |>.2⟩

/-- Primitive reduction step lifting `HeadStep` through an evaluation context `Ectx`. -/
public def PrimStep (e₁ : Expr) (σ₁ : State) (κ : List Observation) (e₂ : Expr) (σ₂ : State)
    (efs : List Expr) : Prop :=
  ∃ (K : Ectx) (e₁' e₂' : Expr),
    e₁ = K.fill e₁' ∧ e₂ = K.fill e₂' ∧ HeadStep e₁' σ₁ κ e₂' σ₂ efs

/-- Characterization of `PrimStep` in terms of `Ectx` and `HeadStep`. -/
public theorem primStep_iff {e₁ e₂ : Expr} {σ₁ σ₂ : State} {κ : List Observation}
    {efs : List Expr} :
    PrimStep e₁ σ₁ κ e₂ σ₂ efs ↔
      ∃ (K : Ectx) (e₁' e₂' : Expr),
        e₁ = K.fill e₁' ∧ e₂ = K.fill e₂' ∧ HeadStep e₁' σ₁ κ e₂' σ₂ efs := by
  rfl

/-- An expression `e` is reducible in state `σ` if it can take some primitive step. -/
public def Reducible (e : Expr) (σ : State) : Prop :=
  ∃ κ e' σ' efs, PrimStep e σ κ e' σ' efs

/-- Characterization of `Reducible`. -/
public theorem reducible_iff {e : Expr} {σ : State} :
    Reducible e σ ↔ ∃ κ e' σ' efs, PrimStep e σ κ e' σ' efs := by
  rfl

/-- Values are never primitive-step reducible. -/
public theorem primStep_ne_val {e₁ e₂ : Expr} {σ₁ σ₂ : State} {κ : List Observation}
    {efs : List Expr} (h : PrimStep e₁ σ₁ κ e₂ σ₂ efs) (v : Val) : e₁ ≠ .val v := by
  rintro rfl
  rcases h with ⟨K, e₁', _, heq, _, hhead⟩
  have hkv := (Ectx.fill_eq_val_iff K e₁' v).mp heq.symm
  exact headStep_ne_val hhead v hkv.2

/-- Every head step is a primitive step (with empty context `.hole`). -/
public theorem primStep_of_headStep {e₁ e₂ : Expr} {σ₁ σ₂ : State} {κ : List Observation}
    {efs : List Expr} (h : HeadStep e₁ σ₁ κ e₂ σ₂ efs) : PrimStep e₁ σ₁ κ e₂ σ₂ efs :=
  ⟨.hole, e₁, e₂, rfl, rfl, h⟩

/-- Lifting a primitive step into any evaluation context `K`. -/
public theorem fill_primStep (K : Ectx) {e₁ e₂ : Expr} {σ₁ σ₂ : State} {κ : List Observation}
    {efs : List Expr} (h : PrimStep e₁ σ₁ κ e₂ σ₂ efs) :
    PrimStep (K.fill e₁) σ₁ κ (K.fill e₂) σ₂ efs := by
  rcases h with ⟨K', e₁', e₂', rfl, rfl, hhead⟩
  exact ⟨K.comp K', e₁', e₂', (Ectx.fill_comp K K' e₁').symm,
    (Ectx.fill_comp K K' e₂').symm, hhead⟩

/-- Lifting reducibility into any evaluation context `K`. -/
public theorem fill_reducible (K : Ectx) {e : Expr} {σ : State} (h : Reducible e σ) :
    Reducible (K.fill e) σ := by
  rcases h with ⟨κ, e', σ', efs, hstep⟩
  exact ⟨κ, K.fill e', σ', efs, fill_primStep K hstep⟩

private theorem lift_decompose_eq {f : Ectx → NonEmptyEctx} {K₁ K₂ : Ectx} {e₁ e₂ : Expr}
    (hcomp : ∀ K K', (f K).comp K' = f (K.comp K'))
    (h : (∃ K, K₂ = K₁.comp K ∧ e₁ = K.fill e₂) ∨
         (∃ K : NonEmptyEctx, K₁ = K₂.comp (.cons K) ∧ K.fill e₁ = e₂)) :
    (∃ K, Ectx.cons (f K₂) = (Ectx.cons (f K₁)).comp K ∧ e₁ = K.fill e₂) ∨
    (∃ K : NonEmptyEctx, Ectx.cons (f K₁) = (Ectx.cons (f K₂)).comp (.cons K) ∧
      K.fill e₁ = e₂) := by
  rcases h with ⟨K, rfl, he⟩ | ⟨K, rfl, he⟩
  · exact Or.inl ⟨K, by simp [Ectx.comp, hcomp], he⟩
  · exact Or.inr ⟨K, by simp [Ectx.comp, hcomp], he⟩

mutual
  private theorem ectx_fill_decompose (K₁ K₂ : Ectx) {e₁ e₂ : Expr}
      (hne₁ : ∀ v, e₁ ≠ .val v) (hne₂ : ∀ v, e₂ ≠ .val v)
      (heq : K₁.fill e₁ = K₂.fill e₂) :
      (∃ K, K₂ = K₁.comp K ∧ e₁ = K.fill e₂) ∨
      (∃ K : NonEmptyEctx, K₁ = K₂.comp (.cons K) ∧ K.fill e₁ = e₂) := by
    cases K₁ with
    | hole => exact Or.inl ⟨K₂, rfl, heq⟩
    | cons K₁ => exact nonEmptyEctx_fill_decompose K₁ K₂ hne₁ hne₂ heq

  private theorem nonEmptyEctx_fill_decompose (K₁ : NonEmptyEctx) (K₂ : Ectx) {e₁ e₂ : Expr}
      (hne₁ : ∀ v, e₁ ≠ .val v) (hne₂ : ∀ v, e₂ ≠ .val v)
      (heq : K₁.fill e₁ = K₂.fill e₂) :
      (∃ K, K₂ = (Ectx.cons K₁).comp K ∧ e₁ = K.fill e₂) ∨
      (∃ K : NonEmptyEctx, Ectx.cons K₁ = K₂.comp (.cons K) ∧ K.fill e₁ = e₂) := by
    cases K₂ with
    | hole => exact Or.inr ⟨K₁, rfl, heq⟩
    | cons K₂ =>
      cases K₁ <;> cases K₂ <;> simp only [Ectx.fill, NonEmptyEctx.fill, reduceCtorEq] at heq
      · rename_i e₁' K₁' e₂' K₂'
        obtain ⟨rfl, h⟩ := Expr.app.inj heq
        exact lift_decompose_eq (f := NonEmptyEctx.appR e₁') (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
      · rename_i e₁' K₁' K₂' v₂
        obtain ⟨_, h⟩ := Expr.app.inj heq
        exact absurd ((Ectx.fill_eq_val_iff K₁' e₁ v₂).mp h).2 (hne₁ v₂)
      · rename_i K₁' v₂ e₂' K₂'
        obtain ⟨_, h⟩ := Expr.app.inj heq
        exact absurd ((Ectx.fill_eq_val_iff K₂' e₂ v₂).mp h.symm).2 (hne₂ v₂)
      · rename_i K₁' v₂ K₂' v₂'
        obtain ⟨h, hv⟩ := Expr.app.inj heq
        obtain rfl := Expr.val.inj hv
        exact lift_decompose_eq (f := fun K => NonEmptyEctx.appL K v₂) (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
      · rename_i op₁ K₁' op₂ K₂'
        obtain ⟨rfl, h⟩ := Expr.unOp.inj heq
        exact lift_decompose_eq (f := NonEmptyEctx.unOp op₁) (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
      · rename_i op₁ e₁' K₁' op₂ e₂' K₂'
        obtain ⟨rfl, rfl, h⟩ := Expr.binOp.inj heq
        exact lift_decompose_eq (f := NonEmptyEctx.binOpR op₁ e₁') (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
      · rename_i op₁ e₁' K₁' op₂ K₂' v₂
        obtain ⟨_, _, h⟩ := Expr.binOp.inj heq
        exact absurd ((Ectx.fill_eq_val_iff K₁' e₁ v₂).mp h).2 (hne₁ v₂)
      · rename_i op₁ K₁' v₂ op₂ e₂' K₂'
        obtain ⟨_, _, h⟩ := Expr.binOp.inj heq
        exact absurd ((Ectx.fill_eq_val_iff K₂' e₂ v₂).mp h.symm).2 (hne₂ v₂)
      · rename_i op₁ K₁' v₂ op₂ K₂' v₂'
        obtain ⟨rfl, h, hv⟩ := Expr.binOp.inj heq
        obtain rfl := Expr.val.inj hv
        exact lift_decompose_eq (f := fun K => NonEmptyEctx.binOpL op₁ K v₂) (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
      · rename_i K₁' a₁ b₁ K₂' a₂ b₂
        obtain ⟨h, rfl, rfl⟩ := Expr.ite.inj heq
        exact lift_decompose_eq (f := fun K => NonEmptyEctx.ite K a₁ b₁) (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
      · rename_i e₁' K₁' e₂' K₂'
        obtain ⟨rfl, h⟩ := Expr.pair.inj heq
        exact lift_decompose_eq (f := NonEmptyEctx.pairR e₁') (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
      · rename_i e₁' K₁' K₂' v₂
        obtain ⟨_, h⟩ := Expr.pair.inj heq
        exact absurd ((Ectx.fill_eq_val_iff K₁' e₁ v₂).mp h).2 (hne₁ v₂)
      · rename_i K₁' v₂ e₂' K₂'
        obtain ⟨_, h⟩ := Expr.pair.inj heq
        exact absurd ((Ectx.fill_eq_val_iff K₂' e₂ v₂).mp h.symm).2 (hne₂ v₂)
      · rename_i K₁' v₂ K₂' v₂'
        obtain ⟨h, hv⟩ := Expr.pair.inj heq
        obtain rfl := Expr.val.inj hv
        exact lift_decompose_eq (f := fun K => NonEmptyEctx.pairL K v₂) (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
      · rename_i K₁' K₂'
        have h := Expr.fst.inj heq
        exact lift_decompose_eq (f := NonEmptyEctx.fst) (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
      · rename_i K₁' K₂'
        have h := Expr.snd.inj heq
        exact lift_decompose_eq (f := NonEmptyEctx.snd) (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
      · rename_i K₁' K₂'
        have h := Expr.injL.inj heq
        exact lift_decompose_eq (f := NonEmptyEctx.injL) (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
      · rename_i K₁' K₂'
        have h := Expr.injR.inj heq
        exact lift_decompose_eq (f := NonEmptyEctx.injR) (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
      · rename_i K₁' a₁ b₁ K₂' a₂ b₂
        obtain ⟨h, rfl, rfl⟩ := Expr.case.inj heq
        exact lift_decompose_eq (f := fun K => NonEmptyEctx.case K a₁ b₁) (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
      · rename_i e₁' K₁' e₂' K₂'
        obtain ⟨rfl, h⟩ := Expr.alloc.inj heq
        exact lift_decompose_eq (f := NonEmptyEctx.allocR e₁') (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
      · rename_i e₁' K₁' K₂' v₂
        obtain ⟨_, h⟩ := Expr.alloc.inj heq
        exact absurd ((Ectx.fill_eq_val_iff K₁' e₁ v₂).mp h).2 (hne₁ v₂)
      · rename_i K₁' v₂ e₂' K₂'
        obtain ⟨_, h⟩ := Expr.alloc.inj heq
        exact absurd ((Ectx.fill_eq_val_iff K₂' e₂ v₂).mp h.symm).2 (hne₂ v₂)
      · rename_i K₁' v₂ K₂' v₂'
        obtain ⟨h, hv⟩ := Expr.alloc.inj heq
        obtain rfl := Expr.val.inj hv
        exact lift_decompose_eq (f := fun K => NonEmptyEctx.allocL K v₂) (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
      · rename_i K₁' K₂'
        have h := Expr.free.inj heq
        exact lift_decompose_eq (f := NonEmptyEctx.free) (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
      · rename_i K₁' K₂'
        have h := Expr.load.inj heq
        exact lift_decompose_eq (f := NonEmptyEctx.load) (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
      · rename_i e₁' K₁' e₂' K₂'
        obtain ⟨rfl, h⟩ := Expr.store.inj heq
        exact lift_decompose_eq (f := NonEmptyEctx.storeR e₁') (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
      · rename_i e₁' K₁' K₂' v₂
        obtain ⟨_, h⟩ := Expr.store.inj heq
        exact absurd ((Ectx.fill_eq_val_iff K₁' e₁ v₂).mp h).2 (hne₁ v₂)
      · rename_i K₁' v₂ e₂' K₂'
        obtain ⟨_, h⟩ := Expr.store.inj heq
        exact absurd ((Ectx.fill_eq_val_iff K₂' e₂ v₂).mp h.symm).2 (hne₂ v₂)
      · rename_i K₁' v₂ K₂' v₂'
        obtain ⟨h, hv⟩ := Expr.store.inj heq
        obtain rfl := Expr.val.inj hv
        exact lift_decompose_eq (f := fun K => NonEmptyEctx.storeL K v₂) (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
      · rename_i a₁ b₁ K₁' a₂ b₂ K₂'
        obtain ⟨rfl, rfl, h⟩ := Expr.cmpXchg.inj heq
        exact lift_decompose_eq (f := NonEmptyEctx.cmpXchgR a₁ b₁) (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
      · rename_i a₁ b₁ K₁' a₂ K₂' v₃
        obtain ⟨_, _, h⟩ := Expr.cmpXchg.inj heq
        exact absurd ((Ectx.fill_eq_val_iff K₁' e₁ v₃).mp h).2 (hne₁ v₃)
      · rename_i a₁ b₁ K₁' K₂' v₂ v₃
        obtain ⟨_, _, h⟩ := Expr.cmpXchg.inj heq
        exact absurd ((Ectx.fill_eq_val_iff K₁' e₁ v₃).mp h).2 (hne₁ v₃)
      · rename_i a₁ K₁' v₃ a₂ b₂ K₂'
        obtain ⟨_, _, h⟩ := Expr.cmpXchg.inj heq
        exact absurd ((Ectx.fill_eq_val_iff K₂' e₂ v₃).mp h.symm).2 (hne₂ v₃)
      · rename_i a₁ K₁' v₃ a₂ K₂' v₃'
        obtain ⟨rfl, h, hv⟩ := Expr.cmpXchg.inj heq
        obtain rfl := Expr.val.inj hv
        exact lift_decompose_eq (f := fun K => NonEmptyEctx.cmpXchgM a₁ K v₃) (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
      · rename_i a₁ K₁' v₃ K₂' v₂ v₃'
        obtain ⟨_, h, _⟩ := Expr.cmpXchg.inj heq
        exact absurd ((Ectx.fill_eq_val_iff K₁' e₁ v₂).mp h).2 (hne₁ v₂)
      · rename_i K₁' v₂ v₃ a₂ b₂ K₂'
        obtain ⟨_, _, h⟩ := Expr.cmpXchg.inj heq
        exact absurd ((Ectx.fill_eq_val_iff K₂' e₂ v₃).mp h.symm).2 (hne₂ v₃)
      · rename_i K₁' v₂ v₃ a₂ K₂' v₃'
        obtain ⟨_, h, _⟩ := Expr.cmpXchg.inj heq
        exact absurd ((Ectx.fill_eq_val_iff K₂' e₂ v₂).mp h.symm).2 (hne₂ v₂)
      · rename_i K₁' v₂ v₃ K₂' v₂' v₃'
        obtain ⟨h, hv₂, hv₃⟩ := Expr.cmpXchg.inj heq
        obtain rfl := Expr.val.inj hv₂
        obtain rfl := Expr.val.inj hv₃
        exact lift_decompose_eq (f := fun K => NonEmptyEctx.cmpXchgL K v₂ v₃) (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
      · rename_i e₁' K₁' e₂' K₂'
        obtain ⟨rfl, h⟩ := Expr.xchg.inj heq
        exact lift_decompose_eq (f := NonEmptyEctx.xchgR e₁') (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
      · rename_i e₁' K₁' K₂' v₂
        obtain ⟨_, h⟩ := Expr.xchg.inj heq
        exact absurd ((Ectx.fill_eq_val_iff K₁' e₁ v₂).mp h).2 (hne₁ v₂)
      · rename_i K₁' v₂ e₂' K₂'
        obtain ⟨_, h⟩ := Expr.xchg.inj heq
        exact absurd ((Ectx.fill_eq_val_iff K₂' e₂ v₂).mp h.symm).2 (hne₂ v₂)
      · rename_i K₁' v₂ K₂' v₂'
        obtain ⟨h, hv⟩ := Expr.xchg.inj heq
        obtain rfl := Expr.val.inj hv
        exact lift_decompose_eq (f := fun K => NonEmptyEctx.xchgL K v₂) (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
      · rename_i e₁' K₁' e₂' K₂'
        obtain ⟨rfl, h⟩ := Expr.faa.inj heq
        exact lift_decompose_eq (f := NonEmptyEctx.faaR e₁') (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
      · rename_i e₁' K₁' K₂' v₂
        obtain ⟨_, h⟩ := Expr.faa.inj heq
        exact absurd ((Ectx.fill_eq_val_iff K₁' e₁ v₂).mp h).2 (hne₁ v₂)
      · rename_i K₁' v₂ e₂' K₂'
        obtain ⟨_, h⟩ := Expr.faa.inj heq
        exact absurd ((Ectx.fill_eq_val_iff K₂' e₂ v₂).mp h.symm).2 (hne₂ v₂)
      · rename_i K₁' v₂ K₂' v₂'
        obtain ⟨h, hv⟩ := Expr.faa.inj heq
        obtain rfl := Expr.val.inj hv
        exact lift_decompose_eq (f := fun K => NonEmptyEctx.faaL K v₂) (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
      · rename_i a₁ b₁ K₁' a₂ b₂ K₂'
        obtain ⟨rfl, rfl, h⟩ := Expr.resolve.inj heq
        exact lift_decompose_eq (f := NonEmptyEctx.resolveR a₁ b₁) (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
      · rename_i a₁ b₁ K₁' a₂ K₂' v₃
        obtain ⟨_, _, h⟩ := Expr.resolve.inj heq
        exact absurd ((Ectx.fill_eq_val_iff K₁' e₁ v₃).mp h).2 (hne₁ v₃)
      · rename_i a₁ b₁ K₁' K₂' v₂ v₃
        obtain ⟨_, _, h⟩ := Expr.resolve.inj heq
        exact absurd ((Ectx.fill_eq_val_iff K₁' e₁ v₃).mp h).2 (hne₁ v₃)
      · rename_i a₁ K₁' v₃ a₂ b₂ K₂'
        obtain ⟨_, _, h⟩ := Expr.resolve.inj heq
        exact absurd ((Ectx.fill_eq_val_iff K₂' e₂ v₃).mp h.symm).2 (hne₂ v₃)
      · rename_i a₁ K₁' v₃ a₂ K₂' v₃'
        obtain ⟨rfl, h, hv⟩ := Expr.resolve.inj heq
        obtain rfl := Expr.val.inj hv
        exact lift_decompose_eq (f := fun K => NonEmptyEctx.resolveM a₁ K v₃) (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
      · rename_i a₁ K₁' v₃ K₂' v₂ v₃'
        obtain ⟨_, h, _⟩ := Expr.resolve.inj heq
        exact absurd ((Ectx.fill_eq_val_iff K₁' e₁ v₂).mp h).2 (hne₁ v₂)
      · rename_i K₁' v₂ v₃ a₂ b₂ K₂'
        obtain ⟨_, _, h⟩ := Expr.resolve.inj heq
        exact absurd ((Ectx.fill_eq_val_iff K₂' e₂ v₃).mp h.symm).2 (hne₂ v₃)
      · rename_i K₁' v₂ v₃ a₂ K₂' v₃'
        obtain ⟨_, h, _⟩ := Expr.resolve.inj heq
        exact absurd ((Ectx.fill_eq_val_iff K₂' e₂ v₂).mp h.symm).2 (hne₂ v₂)
      · rename_i K₁' v₂ v₃ K₂' v₂' v₃'
        obtain ⟨h, hv₂, hv₃⟩ := Expr.resolve.inj heq
        obtain rfl := Expr.val.inj hv₂
        obtain rfl := Expr.val.inj hv₃
        rcases nonEmptyEctx_fill_decompose K₁' (.cons K₂') hne₁ hne₂ h with
          ⟨K, hK, he⟩ | ⟨K, hK, he⟩
        · cases hK
          exact Or.inl ⟨K, rfl, he⟩
        · cases hK
          exact Or.inr ⟨K, rfl, he⟩
      · rename_i a₁ cp₁ K₁' cp₁' a₂ cp₂ K₂' cp₂'
        obtain ⟨rfl, rfl, h, rfl⟩ := Expr.burn.inj heq
        exact lift_decompose_eq (f := fun K => NonEmptyEctx.burn a₁ cp₁ K cp₁') (fun _ _ => rfl)
          (ectx_fill_decompose K₁' K₂' hne₁ hne₂ h)
end

/-- Inversion lemma for `PrimStep` inside an evaluation context: if `e` is not a value and
`K.fill e` takes a primitive step, then the step occurs inside `e`. -/
public theorem fill_primStep_inv (K : Ectx) {e e₂' : Expr} {σ₁ σ₂ : State}
    {κ : List Observation} {efs : List Expr} (hne : ∀ v, e ≠ .val v)
    (h : PrimStep (K.fill e) σ₁ κ e₂' σ₂ efs) :
    ∃ e₂, e₂' = K.fill e₂ ∧ PrimStep e σ₁ κ e₂ σ₂ efs := by
  rcases h with ⟨K', e₁', e₂'', heq, rfl, hhead⟩
  rcases ectx_fill_decompose K K' hne (headStep_ne_val hhead) heq with
    ⟨Krem, rfl, rfl⟩ | ⟨Krem, rfl, hrem⟩
  · exact ⟨Krem.fill e₂'', Ectx.fill_comp K Krem e₂'', ⟨Krem, e₁', e₂'', rfl, rfl, hhead⟩⟩
  · rw [← hrem] at hhead
    obtain ⟨v, hv⟩ := headStep_fillNonEmpty_isVal hhead
    exact absurd hv (hne v)

/-! ### Thread-pool reduction, LTS, and divergence (Definition 2) -/

/-- Interleaved concurrent thread-pool reduction `ρ₁ →_tp[κ] ρ₂` of HeapLang^<. -/
public def TpStep (ρ₁ : Cfg) (κ : List Observation) (ρ₂ : Cfg) : Prop :=
  ∃ (t₁ t₂ : List Expr) (e₁ e₂ : Expr) (efs : List Expr),
    ρ₁.threads = t₁ ++ e₁ :: t₂ ∧
    ρ₂.threads = t₁ ++ e₂ :: t₂ ++ efs ∧
    PrimStep e₁ ρ₁.state κ e₂ ρ₂.state efs

/-- Characterization of `TpStep`. -/
public theorem tpStep_iff {ρ₁ ρ₂ : Cfg} {κ : List Observation} :
    TpStep ρ₁ κ ρ₂ ↔
      ∃ (t₁ t₂ : List Expr) (e₁ e₂ : Expr) (efs : List Expr),
        ρ₁.threads = t₁ ++ e₁ :: t₂ ∧
        ρ₂.threads = t₁ ++ e₂ :: t₂ ++ efs ∧
        PrimStep e₁ ρ₁.state κ e₂ ρ₂.state efs := by
  rfl

/-- Labelled transition system (`Cslib.LTS`) associated to HeapLang^< configurations. -/
public def heapLangLTS : Cslib.LTS Cfg (List Observation) where
  Tr := TpStep

/-- Definition 2 (Infinite execution): a configuration `ρ` diverges (`div ρ`) iff there exists an
infinite execution sequence `τ : ℕ → Cfg` starting at `ρ` where consecutive configurations are
related by `TpStep`. -/
public def Diverges (ρ : Cfg) : Prop :=
  ∃ τ : ℕ → Cfg, τ 0 = ρ ∧ ∀ n : ℕ, ∃ κ : List Observation, TpStep (τ n) κ (τ (n + 1))

/-- Characterization of `Diverges`. -/
public theorem diverges_iff {ρ : Cfg} :
    Diverges ρ ↔
      ∃ τ : ℕ → Cfg, τ 0 = ρ ∧ ∀ n : ℕ, ∃ κ : List Observation, TpStep (τ n) κ (τ (n + 1)) := by
  rfl

/-- Divergence coincides with admitting an infinite execution (`Cslib.LTS.OmegaExecution`) in
`heapLangLTS`. -/
public theorem diverges_iff_exists_omegaExecution (ρ : Cfg) :
    Diverges ρ ↔
      ∃ (ss : Cslib.ωSequence Cfg) (κs : Cslib.ωSequence (List Observation)),
        ss 0 = ρ ∧ heapLangLTS.OmegaExecution ss κs := by
  constructor
  · rintro ⟨τ, h0, hstep⟩
    choose κs hκs using hstep
    exact ⟨τ, κs, h0, hκs⟩
  · rintro ⟨ss, κs, h0, hω⟩
    exact ⟨ss, h0, fun n => ⟨κs n, hω n⟩⟩

end Papers.arxiv_2212_14126
