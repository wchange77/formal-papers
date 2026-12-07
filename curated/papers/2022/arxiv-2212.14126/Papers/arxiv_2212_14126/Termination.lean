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

public import Mathlib.Data.Multiset.DershowitzManna
public import Mathlib.Logic.Relation
public import Papers.arxiv_2212_14126.Semantics

import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Replicate
import Mathlib.Order.WellFounded

/-!
# Instrumentation Scheme and Termination Meta-Theory for HeapLang^<

This module formalizes Section 2.3 of `arXiv:2212.14126`:
- the one-step Dershowitz–Manna multiset order `Mult1` and its transitive closure `Mult`
  (Figure 12), proved unconditionally well-founded via
  `Mathlib.Data.Multiset.DershowitzManna.wellFounded_isDershowitzMannaLT`;
- the lexicographic configuration measure `cfgSize` and well-founded order `SizeLT` (Figure 11);
- the syntactic functions `pseudoSize` (Figure 6), `nbUnprotectedApps` (repaired Figure 7),
  `enoughBurnsExpr`/`enoughBurnsVal` (Figure 8), `enoughBurnsHeap` (Figure 9), and
  `enoughBurnsCfg` (Figure 10);
- Lemma 1 (`headStep_pseudoSize_lt`), Lemma 2 (`tpStep_sizeLT_and_enoughBurns`), and
  Theorem 1 (`no_infinite_executions`);
- a self-contained counterexample showing that the literal Figure 7 omission of `+ 1` on `Case`
  (`match`) violates both Lemma 2 and Theorem 1, whereas adding `+ 1` on `Case` repairs both
  unconditionally.
-/

public section

namespace Papers.arxiv_2212_14126

/-! ### Multiset order `Mult1`, `Mult`, and program size order `<_size` (Figures 11–12) -/

/-- One-step Dershowitz–Manna multiset extension `mult1 R` (Figure 12): `A` is obtained from `B`
by replacing one element `y ∈ B` by a finite multiset `X` of strictly `R`-smaller elements. -/
public def Mult1 {α : Type*} (R : α → α → Prop) (A B : Multiset α) : Prop :=
  ∃ (y : α) (B₀ X : Multiset α), B = B₀ + {y} ∧ A = B₀ + X ∧ ∀ x ∈ X, R x y

/-- The multiset order `mult R` (Figure 12), defined as the transitive closure of `Mult1 R`. -/
public def Mult {α : Type*} (R : α → α → Prop) : Multiset α → Multiset α → Prop :=
  Relation.TransGen (Mult1 R)

/-- Every `Mult1 (· < ·)` step implies Mathlib's `Multiset.IsDershowitzMannaLT`. -/
public theorem mult1_implies_isDershowitzMannaLT {α : Type*} [Preorder α] {A B : Multiset α}
    (h : Mult1 (· < ·) A B) : Multiset.IsDershowitzMannaLT A B := by
  rcases h with ⟨y, B₀, X, hB, hA, hlt⟩
  refine ⟨B₀, X, {y}, by simp, hA, hB, fun x hx => ⟨y, by simp, hlt x hx⟩⟩

/-- `Mult (· < ·)` implies `Multiset.IsDershowitzMannaLT`. -/
public theorem mult_implies_isDershowitzMannaLT {α : Type*} [Preorder α] {A B : Multiset α}
    (h : Mult (· < ·) A B) : Multiset.IsDershowitzMannaLT A B :=
  h.trans_induction_on (fun h1 => mult1_implies_isDershowitzMannaLT h1)
    (fun _ _ h₁ h₂ => h₁.trans h₂)

/-- `Mult (· < ·)` coincides with Mathlib's `Multiset.IsDershowitzMannaLT`. -/
public theorem mult_iff_isDershowitzMannaLT {α : Type*} [Preorder α] {A B : Multiset α} :
    Mult (· < ·) A B ↔ Multiset.IsDershowitzMannaLT A B := by
  refine ⟨mult_implies_isDershowitzMannaLT, ?_⟩
  classical
  rintro ⟨X, Y, Z, hZ, hA, hB, hYZ⟩
  induction Z using Multiset.induction_on generalizing X Y A B with
  | empty => exact absurd rfl hZ
  | cons z Z ih =>
    by_cases hZ0 : Z = 0
    · subst hZ0
      refine Relation.TransGen.single ⟨z, X, Y, ?_, hA, ?_⟩
      · simpa [add_comm] using hB
      · intro y hy
        obtain ⟨w, hw, hyw⟩ := hYZ y hy
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hw
        exact hw ▸ hyw
    · let Y' : Multiset α := Y.filter (· < z)
      have hmid : Mult (· < ·) A (X + Y' + Z) := by
        refine ih (X := X + Y') (Y := Y - Y') hZ0 ?_ rfl ?_
        · rw [add_assoc, add_tsub_cancel_of_le (Multiset.filter_le _ _), hA]
        · intro y hy
          have hy' : y ∈ Y.filter (fun a => ¬ a < z) := by
            simpa [Y', Multiset.sub_filter_eq_filter_not] using hy
          rw [Multiset.mem_filter] at hy'
          obtain ⟨w, hw, hyw⟩ := hYZ y hy'.1
          rcases Multiset.mem_cons.mp hw with rfl | hwZ
          · exact absurd hyw hy'.2
          · exact ⟨w, hwZ, hyw⟩
      have hlast : Mult1 (· < ·) (X + Y' + Z) B := by
        refine ⟨z, X + Z, Y', ?_, ?_, ?_⟩
        · rw [hB, ← Multiset.singleton_add, add_comm {z} Z, ← add_assoc]
        · rw [add_right_comm]
        · intro y hy
          exact (Multiset.mem_filter.mp hy).2
      exact Relation.TransGen.tail hmid hlast

/-- Over any well-founded preorder, `Mult (· < ·)` is well-founded (discharging the admitted
well-foundedness in Section 2.3.1 of `arXiv:2212.14126` via Mathlib's Dershowitz–Manna theorem). -/
public theorem wellFounded_mult {α : Type*} [Preorder α] [WellFoundedLT α] :
    WellFounded (Mult (· < · : α → α → Prop)) :=
  Subrelation.wf mult_implies_isDershowitzMannaLT Multiset.wellFounded_isDershowitzMannaLT

/-- Burning a call permission `cp ∈ M` into `n` copies of `cp' < cp` strictly decreases `M` in
`Mult1 (· < ·)`. -/
public theorem mult1_burnCallPerm {M : Multiset CP} {cp cp' : CP} (hmem : cp ∈ M)
    (hlt : cp' < cp) (n : ℕ) :
    Mult1 (· < ·) (M.erase cp + Multiset.replicate n cp') M := by
  refine ⟨cp, M.erase cp, Multiset.replicate n cp', ?_, rfl, ?_⟩
  · rw [add_comm, Multiset.singleton_add, Multiset.cons_erase hmem]
  · intro x hx
    rw [(Multiset.mem_replicate.mp hx).2]
    exact hlt

/-- Burning a call permission strictly decreases `M` in `Mult (· < ·)`. -/
public theorem mult_burnCallPerm {M : Multiset CP} {cp cp' : CP} (hmem : cp ∈ M)
    (hlt : cp' < cp) (n : ℕ) :
    Mult (· < ·) (M.erase cp + Multiset.replicate n cp') M :=
  Relation.TransGen.single (mult1_burnCallPerm hmem hlt n)

/-- Lexicographic order `<_size` on `(Multiset CP × ℕ × ℕ)` (Figure 11). -/
public def SizeLT : (Multiset CP × ℕ × ℕ) → (Multiset CP × ℕ × ℕ) → Prop :=
  Prod.Lex (Mult (· < ·)) (Prod.Lex (· < ·) (· < ·))

/-- `<_size` is well-founded (Figure 11). -/
public theorem wellFounded_sizeLT : WellFounded SizeLT :=
  WellFounded.prod_lex wellFounded_mult (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)

/-! ### Syntactic size and burn-checking functions (Figures 6–10) -/

/-- Pseudo size of an expression (Figure 6). Notice `case` adds `2` because it reduces to an
application `app e₁ (val v)` rather than a strict sub-expression. -/
@[expose] public def pseudoSize : Expr → ℕ
  | .val _ => 0
  | .var _ => 1
  | .atomicBlock _ => 1
  | .newProph => 1
  | .recE _ _ e => 1 + pseudoSize e
  | .app e₁ e₂ => 1 + pseudoSize e₁ + pseudoSize e₂
  | .unOp _ e => 1 + pseudoSize e
  | .binOp _ e₁ e₂ => 1 + pseudoSize e₁ + pseudoSize e₂
  | .ite e e₁ e₂ => 1 + pseudoSize e + pseudoSize e₁ + pseudoSize e₂
  | .pair e₁ e₂ => 1 + pseudoSize e₁ + pseudoSize e₂
  | .fst e => 1 + pseudoSize e
  | .snd e => 1 + pseudoSize e
  | .injL e => 1 + pseudoSize e
  | .injR e => 1 + pseudoSize e
  | .case e e₁ e₂ => 2 + pseudoSize e + pseudoSize e₁ + pseudoSize e₂
  | .alloc e₁ e₂ => 1 + pseudoSize e₁ + pseudoSize e₂
  | .free e => 1 + pseudoSize e
  | .load e => 1 + pseudoSize e
  | .store e₁ e₂ => 1 + pseudoSize e₁ + pseudoSize e₂
  | .cmpXchg e₁ e₂ e₃ => 1 + pseudoSize e₁ + pseudoSize e₂ + pseudoSize e₃
  | .xchg e₁ e₂ => 1 + pseudoSize e₁ + pseudoSize e₂
  | .faa e₁ e₂ => 1 + pseudoSize e₁ + pseudoSize e₂
  | .fork e => 1 + pseudoSize e
  | .resolve e₁ e₂ e₃ => 1 + pseudoSize e₁ + pseudoSize e₂ + pseudoSize e₃
  | .burn e₁ _ e₂ _ => 1 + pseudoSize e₁ + pseudoSize e₂

/-- Overapproximation of the number of unprotected function applications in an expression
(repaired Figure 7: includes `+ 1` on `case` because `case` reduces to a function application;
see `counterexample_literal_diverges` below for the literal Figure 7 omission). -/
@[expose] public def nbUnprotectedApps : Expr → ℕ
  | .recE _ _ _ => 0
  | .burn _ _ e₂ _ => nbUnprotectedApps e₂
  | .app e₁ e₂ => 1 + nbUnprotectedApps e₁ + nbUnprotectedApps e₂
  | .case e e₁ e₂ => 1 + nbUnprotectedApps e + nbUnprotectedApps e₁ + nbUnprotectedApps e₂
  | .val _ => 0
  | .var _ => 0
  | .newProph => 0
  | .unOp _ e => nbUnprotectedApps e
  | .binOp _ e₁ e₂ => nbUnprotectedApps e₁ + nbUnprotectedApps e₂
  | .ite e e₁ e₂ => nbUnprotectedApps e + nbUnprotectedApps e₁ + nbUnprotectedApps e₂
  | .pair e₁ e₂ => nbUnprotectedApps e₁ + nbUnprotectedApps e₂
  | .fst e => nbUnprotectedApps e
  | .snd e => nbUnprotectedApps e
  | .injL e => nbUnprotectedApps e
  | .injR e => nbUnprotectedApps e
  | .alloc e₁ e₂ => nbUnprotectedApps e₁ + nbUnprotectedApps e₂
  | .free e => nbUnprotectedApps e
  | .load e => nbUnprotectedApps e
  | .store e₁ e₂ => nbUnprotectedApps e₁ + nbUnprotectedApps e₂
  | .cmpXchg e₁ e₂ e₃ => nbUnprotectedApps e₁ + nbUnprotectedApps e₂ + nbUnprotectedApps e₃
  | .xchg e₁ e₂ => nbUnprotectedApps e₁ + nbUnprotectedApps e₂
  | .faa e₁ e₂ => nbUnprotectedApps e₁ + nbUnprotectedApps e₂
  | .fork e => nbUnprotectedApps e
  | .resolve e₁ e₂ e₃ => nbUnprotectedApps e₁ + nbUnprotectedApps e₂ + nbUnprotectedApps e₃
  | .atomicBlock e => nbUnprotectedApps e

mutual
  /-- Syntactic check ensuring every recursive function body inside an expression has zero
  unprotected applications (`enough_burns_expr`, Figure 8). -/
  @[expose] public def enoughBurnsExpr : Expr → Bool
    | .val v => enoughBurnsVal v
    | .recE _ _ e => decide (nbUnprotectedApps e = 0) && enoughBurnsExpr e
    | .var _ => true
    | .newProph => true
    | .app e₁ e₂ => enoughBurnsExpr e₁ && enoughBurnsExpr e₂
    | .unOp _ e => enoughBurnsExpr e
    | .binOp _ e₁ e₂ => enoughBurnsExpr e₁ && enoughBurnsExpr e₂
    | .ite e e₁ e₂ => enoughBurnsExpr e && enoughBurnsExpr e₁ && enoughBurnsExpr e₂
    | .pair e₁ e₂ => enoughBurnsExpr e₁ && enoughBurnsExpr e₂
    | .fst e => enoughBurnsExpr e
    | .snd e => enoughBurnsExpr e
    | .injL e => enoughBurnsExpr e
    | .injR e => enoughBurnsExpr e
    | .case e e₁ e₂ => enoughBurnsExpr e && enoughBurnsExpr e₁ && enoughBurnsExpr e₂
    | .alloc e₁ e₂ => enoughBurnsExpr e₁ && enoughBurnsExpr e₂
    | .free e => enoughBurnsExpr e
    | .load e => enoughBurnsExpr e
    | .store e₁ e₂ => enoughBurnsExpr e₁ && enoughBurnsExpr e₂
    | .cmpXchg e₁ e₂ e₃ => enoughBurnsExpr e₁ && enoughBurnsExpr e₂ && enoughBurnsExpr e₃
    | .xchg e₁ e₂ => enoughBurnsExpr e₁ && enoughBurnsExpr e₂
    | .faa e₁ e₂ => enoughBurnsExpr e₁ && enoughBurnsExpr e₂
    | .fork e => enoughBurnsExpr e
    | .resolve e₁ e₂ e₃ => enoughBurnsExpr e₁ && enoughBurnsExpr e₂ && enoughBurnsExpr e₃
    | .burn e₁ _ e₂ _ => enoughBurnsExpr e₁ && enoughBurnsExpr e₂
    | .atomicBlock e => enoughBurnsExpr e

  /-- Syntactic check ensuring every closure inside a value has enough burns
  (`enough_burns_val`, Figure 8). -/
  @[expose] public def enoughBurnsVal : Val → Bool
    | .litV _ => true
    | .recV _ _ e => decide (nbUnprotectedApps e = 0) && enoughBurnsExpr e
    | .pairV v₁ v₂ => enoughBurnsVal v₁ && enoughBurnsVal v₂
    | .injLV v => enoughBurnsVal v
    | .injRV v => enoughBurnsVal v
end

/-- Heap burn check (`enough_burns_heap`, Figure 9): every value stored in the heap satisfies
`enoughBurnsVal`. -/
public def enoughBurnsHeap (σ : State) : Prop :=
  ∀ (l : Loc) (v : Val), σ.heap.lookup l = some v → enoughBurnsVal v = true

/-- Configuration burn check (`enough_burns_cfg`, Figure 10): every thread expression and every
heap value satisfies the syntactic burn check. -/
public def enoughBurnsCfg (ρ : Cfg) : Prop :=
  (∀ e ∈ ρ.threads, enoughBurnsExpr e = true) ∧ enoughBurnsHeap ρ.state

/-- Characterization of `enoughBurnsCfg`. -/
public theorem enoughBurnsCfg_iff {ρ : Cfg} :
    enoughBurnsCfg ρ ↔ (∀ e ∈ ρ.threads, enoughBurnsExpr e = true) ∧
      ∀ (l : Loc) (v : Val), ρ.state.heap.lookup l = some v → enoughBurnsVal v = true := by
  rfl

/-- Program configuration termination measure `(callPerms, Σ nbUnprotectedApps, Σ pseudoSize)`
(Figure 11). -/
public def cfgSize (ρ : Cfg) : Multiset CP × ℕ × ℕ :=
  (ρ.state.callPerms, (ρ.threads.map nbUnprotectedApps).sum, (ρ.threads.map pseudoSize).sum)

/-! ### Lemma 1: Pseudo size decreases -/

/-- Lemma 1 (Pseudo size decreases, Section 2.3.1): for every expression other than a function
application, a successful head step strictly decreases `pseudoSize` (in fact, even accounting for
any forked threads `efs`). -/
public theorem headStep_pseudoSize_add_efs_lt {e₁ e₂ : Expr} {σ₁ σ₂ : State}
    {κ : List Observation} {efs : List Expr} (hstep : HeadStep e₁ σ₁ κ e₂ σ₂ efs)
    (hnotApp : ∀ f a, e₁ ≠ .app f a) :
    pseudoSize e₂ + (efs.map pseudoSize).sum < pseudoSize e₁ := by
  induction hstep with
  | betaS f x e v σ => exact absurd rfl (hnotApp _ _)
  | @resolveS e _ _ _ _ _ _ _ he ih =>
    simp only [pseudoSize, add_zero] at *
    by_cases happ : ∃ f a, e = Expr.app f a
    · rcases happ with ⟨f, a, heq⟩
      rw [heq] at he
      generalize hres : Expr.val _ = e' at he
      cases he with
      | betaS =>
        simp only [List.map_nil, List.sum_nil]
        omega
    · push Not at happ
      have := ih happ
      omega
  | _ =>
    simp only [pseudoSize, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons]
    omega

/-- Lemma 1 (Pseudo size decreases, exact statement from Section 2.3.1): for all expressions
except function application, a head step from `e₁` to `e₂` strictly decreases `pseudoSize`. -/
public theorem headStep_pseudoSize_lt {e₁ e₂ : Expr} {σ₁ σ₂ : State}
    {κ : List Observation} {efs : List Expr} (hstep : HeadStep e₁ σ₁ κ e₂ σ₂ efs)
    (hnotApp : ∀ f a, e₁ ≠ .app f a) :
    pseudoSize e₂ < pseudoSize e₁ := by
  have h := headStep_pseudoSize_add_efs_lt hstep hnotApp
  omega

/-! ### Substitution, evaluation-context, and big-step helper lemmas -/

/-- Value substitution preserves `nbUnprotectedApps` identically. -/
public theorem nbUnprotectedApps_subst (x : String) (v : Val) (e : Expr) :
    nbUnprotectedApps (subst x v e) = nbUnprotectedApps e := by
  cases e with
  | val _ | newProph | recE _ _ _ => rfl
  | var y =>
    rw [subst_var]
    split_ifs <;> rfl
  | unOp _ e | fst e | snd e | injL e | injR e | free e | load e | fork e | atomicBlock e =>
    exact nbUnprotectedApps_subst x v e
  | burn _ _ e₂ _ =>
    exact nbUnprotectedApps_subst x v e₂
  | app e₁ e₂ | binOp _ e₁ e₂ | pair e₁ e₂ | alloc e₁ e₂ | store e₁ e₂ | xchg e₁ e₂ | faa e₁ e₂ =>
    simp [nbUnprotectedApps, nbUnprotectedApps_subst x v e₁, nbUnprotectedApps_subst x v e₂]
  | ite e e₁ e₂ | case e e₁ e₂ | cmpXchg e e₁ e₂ | resolve e e₁ e₂ =>
    simp [nbUnprotectedApps, nbUnprotectedApps_subst x v e,
      nbUnprotectedApps_subst x v e₁, nbUnprotectedApps_subst x v e₂]

/-- Binder substitution preserves `nbUnprotectedApps` identically. -/
public theorem nbUnprotectedApps_subst' (b : Binder) (v : Val) (e : Expr) :
    nbUnprotectedApps (subst' b v e) = nbUnprotectedApps e := by
  cases b with
  | anon => rfl
  | named x => exact nbUnprotectedApps_subst x v e

/-- Value substitution preserves `enoughBurnsExpr`. -/
public theorem enoughBurnsExpr_subst (x : String) (v : Val) (e : Expr)
    (he : enoughBurnsExpr e = true) (hv : enoughBurnsVal v = true) :
    enoughBurnsExpr (subst x v e) = true := by
  cases e with
  | val w => exact he
  | var y =>
    rw [subst_var]
    split_ifs
    · exact hv
    · rfl
  | recE f y body =>
    rw [subst_recE]
    simp only [enoughBurnsExpr, Bool.and_eq_true, decide_eq_true_eq] at he ⊢
    split_ifs
    · exact he
    · exact ⟨by rw [nbUnprotectedApps_subst]; exact he.1, enoughBurnsExpr_subst x v body he.2 hv⟩
  | newProph => rfl
  | unOp _ e | fst e | snd e | injL e | injR e
  | free e | load e | fork e | atomicBlock e =>
    exact enoughBurnsExpr_subst x v e he hv
  | app e₁ e₂ | binOp _ e₁ e₂ | pair e₁ e₂
  | alloc e₁ e₂ | store e₁ e₂ | xchg e₁ e₂
  | faa e₁ e₂ | burn e₁ _ e₂ _ =>
    simp only [enoughBurnsExpr, Bool.and_eq_true] at he
    simp [enoughBurnsExpr, enoughBurnsExpr_subst x v e₁ he.1 hv,
      enoughBurnsExpr_subst x v e₂ he.2 hv]
  | ite e e₁ e₂ | case e e₁ e₂
  | cmpXchg e e₁ e₂ | resolve e e₁ e₂ =>
    simp only [enoughBurnsExpr, Bool.and_eq_true] at he
    simp [enoughBurnsExpr, enoughBurnsExpr_subst x v e he.1.1 hv,
      enoughBurnsExpr_subst x v e₁ he.1.2 hv, enoughBurnsExpr_subst x v e₂ he.2 hv]

/-- Binder substitution preserves `enoughBurnsExpr`. -/
public theorem enoughBurnsExpr_subst' (b : Binder) (v : Val) (e : Expr)
    (he : enoughBurnsExpr e = true) (hv : enoughBurnsVal v = true) :
    enoughBurnsExpr (subst' b v e) = true := by
  cases b with
  | anon => exact he
  | named x => exact enoughBurnsExpr_subst x v e he hv

mutual
  /-- Additive `pseudoSize` offset contributed by an evaluation context `K`. -/
  public def Ectx.pseudoSizeOffset : Ectx → ℕ
    | .hole => 0
    | .cons K => K.pseudoSizeOffset

  /-- Additive `pseudoSize` offset contributed by a non-empty evaluation context `K`. -/
  public def NonEmptyEctx.pseudoSizeOffset : NonEmptyEctx → ℕ
    | .appR e₁ K => 1 + pseudoSize e₁ + K.pseudoSizeOffset
    | .appL K _ => 1 + K.pseudoSizeOffset
    | .unOp _ K => 1 + K.pseudoSizeOffset
    | .binOpR _ e₁ K => 1 + pseudoSize e₁ + K.pseudoSizeOffset
    | .binOpL _ K _ => 1 + K.pseudoSizeOffset
    | .ite K e₁ e₂ => 1 + K.pseudoSizeOffset + pseudoSize e₁ + pseudoSize e₂
    | .pairR e₁ K => 1 + pseudoSize e₁ + K.pseudoSizeOffset
    | .pairL K _ => 1 + K.pseudoSizeOffset
    | .fst K => 1 + K.pseudoSizeOffset
    | .snd K => 1 + K.pseudoSizeOffset
    | .injL K => 1 + K.pseudoSizeOffset
    | .injR K => 1 + K.pseudoSizeOffset
    | .case K e₁ e₂ => 2 + K.pseudoSizeOffset + pseudoSize e₁ + pseudoSize e₂
    | .allocR e₁ K => 1 + pseudoSize e₁ + K.pseudoSizeOffset
    | .allocL K _ => 1 + K.pseudoSizeOffset
    | .free K => 1 + K.pseudoSizeOffset
    | .load K => 1 + K.pseudoSizeOffset
    | .storeR e₁ K => 1 + pseudoSize e₁ + K.pseudoSizeOffset
    | .storeL K _ => 1 + K.pseudoSizeOffset
    | .cmpXchgR e₁ e₂ K => 1 + pseudoSize e₁ + pseudoSize e₂ + K.pseudoSizeOffset
    | .cmpXchgM e₁ K _ => 1 + pseudoSize e₁ + K.pseudoSizeOffset
    | .cmpXchgL K _ _ => 1 + K.pseudoSizeOffset
    | .xchgR e₁ K => 1 + pseudoSize e₁ + K.pseudoSizeOffset
    | .xchgL K _ => 1 + K.pseudoSizeOffset
    | .faaR e₁ K => 1 + pseudoSize e₁ + K.pseudoSizeOffset
    | .faaL K _ => 1 + K.pseudoSizeOffset
    | .resolveR e₁ e₂ K => 1 + pseudoSize e₁ + pseudoSize e₂ + K.pseudoSizeOffset
    | .resolveM e₁ K _ => 1 + pseudoSize e₁ + K.pseudoSizeOffset
    | .resolveL K _ _ => 1 + K.pseudoSizeOffset
    | .burn e₁ _ K _ => 1 + pseudoSize e₁ + K.pseudoSizeOffset
end

mutual
  /-- Filling an evaluation context shifts `pseudoSize` by a constant offset. -/
  public theorem pseudoSize_fill (K : Ectx) (e : Expr) :
      pseudoSize (K.fill e) = K.pseudoSizeOffset + pseudoSize e := by
    cases K with
    | hole => simp [Ectx.fill, Ectx.pseudoSizeOffset]
    | cons K => exact pseudoSize_fillNonEmpty K e

  /-- Filling a non-empty evaluation context shifts `pseudoSize` by a constant offset. -/
  public theorem pseudoSize_fillNonEmpty (K : NonEmptyEctx) (e : Expr) :
      pseudoSize (K.fill e) = K.pseudoSizeOffset + pseudoSize e := by
    cases K with
    | resolveL K _ _ =>
      simp only [NonEmptyEctx.fill, NonEmptyEctx.pseudoSizeOffset, pseudoSize,
        pseudoSize_fillNonEmpty K e]
      omega
    | _ =>
      simp only [NonEmptyEctx.fill, NonEmptyEctx.pseudoSizeOffset, pseudoSize,
        pseudoSize_fill _ e]
      omega
end

mutual
  /-- Additive `nbUnprotectedApps` offset contributed by an evaluation context `K`. -/
  public def Ectx.nbAppsOffset : Ectx → ℕ
    | .hole => 0
    | .cons K => K.nbAppsOffset

  /-- Additive `nbUnprotectedApps` offset contributed by a non-empty evaluation context `K`. -/
  public def NonEmptyEctx.nbAppsOffset : NonEmptyEctx → ℕ
    | .appR e₁ K => 1 + nbUnprotectedApps e₁ + K.nbAppsOffset
    | .appL K _ => 1 + K.nbAppsOffset
    | .unOp _ K => K.nbAppsOffset
    | .binOpR _ e₁ K => nbUnprotectedApps e₁ + K.nbAppsOffset
    | .binOpL _ K _ => K.nbAppsOffset
    | .ite K e₁ e₂ => K.nbAppsOffset + nbUnprotectedApps e₁ + nbUnprotectedApps e₂
    | .pairR e₁ K => nbUnprotectedApps e₁ + K.nbAppsOffset
    | .pairL K _ => K.nbAppsOffset
    | .fst K => K.nbAppsOffset
    | .snd K => K.nbAppsOffset
    | .injL K => K.nbAppsOffset
    | .injR K => K.nbAppsOffset
    | .case K e₁ e₂ => 1 + K.nbAppsOffset + nbUnprotectedApps e₁ + nbUnprotectedApps e₂
    | .allocR e₁ K => nbUnprotectedApps e₁ + K.nbAppsOffset
    | .allocL K _ => K.nbAppsOffset
    | .free K => K.nbAppsOffset
    | .load K => K.nbAppsOffset
    | .storeR e₁ K => nbUnprotectedApps e₁ + K.nbAppsOffset
    | .storeL K _ => K.nbAppsOffset
    | .cmpXchgR e₁ e₂ K => nbUnprotectedApps e₁ + nbUnprotectedApps e₂ + K.nbAppsOffset
    | .cmpXchgM e₁ K _ => nbUnprotectedApps e₁ + K.nbAppsOffset
    | .cmpXchgL K _ _ => K.nbAppsOffset
    | .xchgR e₁ K => nbUnprotectedApps e₁ + K.nbAppsOffset
    | .xchgL K _ => K.nbAppsOffset
    | .faaR e₁ K => nbUnprotectedApps e₁ + K.nbAppsOffset
    | .faaL K _ => K.nbAppsOffset
    | .resolveR e₁ e₂ K => nbUnprotectedApps e₁ + nbUnprotectedApps e₂ + K.nbAppsOffset
    | .resolveM e₁ K _ => nbUnprotectedApps e₁ + K.nbAppsOffset
    | .resolveL K _ _ => K.nbAppsOffset
    | .burn _ _ K _ => K.nbAppsOffset
end

mutual
  /-- Filling an evaluation context shifts `nbUnprotectedApps` by a constant offset. -/
  public theorem nbUnprotectedApps_fill (K : Ectx) (e : Expr) :
      nbUnprotectedApps (K.fill e) = K.nbAppsOffset + nbUnprotectedApps e := by
    cases K with
    | hole => simp [Ectx.fill, Ectx.nbAppsOffset]
    | cons K => exact nbUnprotectedApps_fillNonEmpty K e

  /-- Filling a non-empty evaluation context shifts `nbUnprotectedApps` by a constant offset. -/
  public theorem nbUnprotectedApps_fillNonEmpty (K : NonEmptyEctx) (e : Expr) :
      nbUnprotectedApps (K.fill e) = K.nbAppsOffset + nbUnprotectedApps e := by
    cases K with
    | resolveL K _ _ =>
      simp only [NonEmptyEctx.fill, NonEmptyEctx.nbAppsOffset, nbUnprotectedApps,
        nbUnprotectedApps_fillNonEmpty K e]
      omega
    | unOp _ K | fst K | snd K | injL K | injR K | free K | load K | burn _ _ K _ =>
      simp only [NonEmptyEctx.fill, NonEmptyEctx.nbAppsOffset, nbUnprotectedApps,
        nbUnprotectedApps_fill K e]
    | _ =>
      simp only [NonEmptyEctx.fill, NonEmptyEctx.nbAppsOffset, nbUnprotectedApps,
        nbUnprotectedApps_fill _ e]
      omega
end

mutual
  /-- Burn-check decomposition for an evaluation context `K`. -/
  public theorem enoughBurnsExpr_fill_replace (K : Ectx) {e₁ e₂ : Expr}
      (h₁ : enoughBurnsExpr (K.fill e₁) = true)
      (h₂ : enoughBurnsExpr e₁ = true → enoughBurnsExpr e₂ = true) :
      enoughBurnsExpr e₁ = true ∧ enoughBurnsExpr (K.fill e₂) = true := by
    cases K with
    | hole => exact ⟨h₁, h₂ h₁⟩
    | cons K => exact enoughBurnsExpr_fillNonEmpty_replace K h₁ h₂

  /-- Burn-check decomposition for a non-empty evaluation context `K`. -/
  public theorem enoughBurnsExpr_fillNonEmpty_replace (K : NonEmptyEctx) {e₁ e₂ : Expr}
      (h₁ : enoughBurnsExpr (K.fill e₁) = true)
      (h₂ : enoughBurnsExpr e₁ = true → enoughBurnsExpr e₂ = true) :
      enoughBurnsExpr e₁ = true ∧ enoughBurnsExpr (K.fill e₂) = true := by
    cases K with
    | resolveL K v₂ v₃ =>
      simp only [NonEmptyEctx.fill, enoughBurnsExpr, Bool.and_eq_true] at h₁ ⊢
      obtain ⟨he₁, he₂⟩ := enoughBurnsExpr_fillNonEmpty_replace K h₁.1.1 h₂
      exact ⟨he₁, ⟨⟨he₂, h₁.1.2⟩, h₁.2⟩⟩
    | appR _ K | binOpR _ _ K | pairR _ K | allocR _ K | storeR _ K
    | xchgR _ K | faaR _ K | burn _ _ K _ =>
      simp only [NonEmptyEctx.fill, enoughBurnsExpr, Bool.and_eq_true] at h₁ ⊢
      obtain ⟨he₁, he₂⟩ := enoughBurnsExpr_fill_replace K h₁.2 h₂
      exact ⟨he₁, ⟨h₁.1, he₂⟩⟩
    | appL K _ | binOpL _ K _ | pairL K _ | allocL K _ | storeL K _
    | xchgL K _ | faaL K _ =>
      simp only [NonEmptyEctx.fill, enoughBurnsExpr, Bool.and_eq_true] at h₁ ⊢
      obtain ⟨he₁, he₂⟩ := enoughBurnsExpr_fill_replace K h₁.1 h₂
      exact ⟨he₁, ⟨he₂, h₁.2⟩⟩
    | unOp _ K | fst K | snd K | injL K | injR K | free K | load K =>
      simp only [NonEmptyEctx.fill, enoughBurnsExpr] at h₁ ⊢
      exact enoughBurnsExpr_fill_replace K h₁ h₂
    | ite K _ _ | case K _ _ | cmpXchgL K _ _ =>
      simp only [NonEmptyEctx.fill, enoughBurnsExpr, Bool.and_eq_true] at h₁ ⊢
      obtain ⟨he₁, he₂⟩ := enoughBurnsExpr_fill_replace K h₁.1.1 h₂
      exact ⟨he₁, ⟨⟨he₂, h₁.1.2⟩, h₁.2⟩⟩
    | cmpXchgR _ _ K | resolveR _ _ K =>
      simp only [NonEmptyEctx.fill, enoughBurnsExpr, Bool.and_eq_true] at h₁ ⊢
      obtain ⟨he₁, he₂⟩ := enoughBurnsExpr_fill_replace K h₁.2 h₂
      exact ⟨he₁, ⟨h₁.1, he₂⟩⟩
    | cmpXchgM _ K _ | resolveM _ K _ =>
      simp only [NonEmptyEctx.fill, enoughBurnsExpr, Bool.and_eq_true] at h₁ ⊢
      obtain ⟨he₁, he₂⟩ := enoughBurnsExpr_fill_replace K h₁.1.2 h₂
      exact ⟨he₁, ⟨⟨h₁.1.1, he₂⟩, h₁.2⟩⟩
end

/-- Big-step evaluation either leaves `callPerms` unchanged or strictly decreases it in `Mult`. -/
public theorem bigStep_callPerms_eq_or_mult {e : Expr} {σ σ' : State} {v : Val}
    (h : BigStep e σ v σ') :
    σ'.callPerms = σ.callPerms ∨ Mult (· < ·) σ'.callPerms σ.callPerms := by
  induction h with
  | val | recE => exact Or.inl rfl
  | unOp _ _ ih | fst _ ih | snd _ ih | injL _ ih | injR _ ih | load _ _ ih => exact ih
  | binOp _ _ _ ih₂ ih₁ | iteTrue _ _ ih₂ ih₁ | iteFalse _ _ ih₂ ih₁
  | pair _ _ ih₂ ih₁ | store _ _ _ ih₂ ih₁ =>
    rcases ih₁ with h₁ | h₁ <;> rcases ih₂ with h₂ | h₂
    · exact Or.inl (h₁.trans h₂)
    · exact Or.inr (h₁ ▸ h₂)
    · exact Or.inr (h₂ ▸ h₁)
    · exact Or.inr (h₁.trans h₂)
  | @burn _ _ cp cp' n σ₀ σ' _ _ _ _ hlt hmem _ ih₂ ih₁ =>
    have hburn : Mult (· < ·) (σ'.burnCallPerm cp n.toNat cp').callPerms σ'.callPerms := by
      rw [State.burnCallPerm_callPerms]
      exact mult_burnCallPerm hmem hlt n.toNat
    have hmid : Mult (· < ·) (σ'.burnCallPerm cp n.toNat cp').callPerms σ₀.callPerms := by
      rcases ih₂ with h₂ | h₂
      · exact h₂ ▸ hburn
      · exact hburn.trans h₂
    rcases ih₁ with h₁ | h₁
    · exact Or.inr (h₁ ▸ hmid)
    · exact Or.inr (h₁.trans hmid)
  | @app _ _ _ _ _ σ₀ _ σ'' _ _ _ _ _ _ ih₂ ih₁ ihb =>
    have h₁₂ : σ''.callPerms = σ₀.callPerms ∨ Mult (· < ·) σ''.callPerms σ₀.callPerms := by
      rcases ih₁ with h₁ | h₁ <;> rcases ih₂ with h₂ | h₂
      · exact Or.inl (h₁.trans h₂)
      · exact Or.inr (h₁ ▸ h₂)
      · exact Or.inr (h₂ ▸ h₁)
      · exact Or.inr (h₁.trans h₂)
    rcases ihb with hb | hb <;> rcases h₁₂ with h₁₂ | h₁₂
    · exact Or.inl (hb.trans h₁₂)
    · exact Or.inr (hb ▸ h₁₂)
    · exact Or.inr (h₁₂ ▸ hb)
    · exact Or.inr (hb.trans h₁₂)

private theorem enoughBurnsHeap_insert {σ : State} {l : Loc} {w : Val}
    (hheap : enoughBurnsHeap σ) (hw : enoughBurnsVal w = true) :
    enoughBurnsHeap { σ with heap := σ.heap.insert l w } := by
  intro k v hk
  by_cases hkl : k = l
  · subst hkl
    rw [Heap.lookup_insert_self] at hk
    exact Option.some.inj hk ▸ hw
  · rw [Heap.lookup_insert_ne hkl] at hk
    exact hheap k v hk

private theorem enoughBurnsHeap_erase {σ : State} {l : Loc} (hheap : enoughBurnsHeap σ) :
    enoughBurnsHeap { σ with heap := σ.heap.erase l } := by
  intro k v hk
  by_cases hkl : k = l
  · subst hkl
    simp [Heap.lookup_erase_self] at hk
  · rw [Heap.lookup_erase_ne hkl] at hk
    exact hheap k v hk

private theorem enoughBurnsHeap_insertRange {σ : State} {l : Loc} {n : ℕ} {w : Val}
    (hheap : enoughBurnsHeap σ) (hw : enoughBurnsVal w = true) :
    enoughBurnsHeap { σ with heap := σ.heap.insertRange l n w } := by
  intro k v hk
  by_cases hmem : l ≤ k ∧ k < l + n
  · rw [Heap.lookup_insertRange_of_mem hmem.1 hmem.2] at hk
    exact Option.some.inj hk ▸ hw
  · rw [Heap.lookup_insertRange_of_not_mem hmem] at hk
    exact hheap k v hk

/-- Big-step evaluation preserves `enoughBurnsVal` and `enoughBurnsHeap`. -/
public theorem bigStep_enoughBurns {e : Expr} {σ σ' : State} {v : Val}
    (h : BigStep e σ v σ') (he : enoughBurnsExpr e = true) (hheap : enoughBurnsHeap σ) :
    enoughBurnsVal v = true ∧ enoughBurnsHeap σ' := by
  induction h with
  | val => exact ⟨he, hheap⟩
  | recE => exact ⟨he, hheap⟩
  | unOp _ hop ih =>
    obtain ⟨_, hheap'⟩ := ih he hheap
    obtain ⟨l, rfl⟩ := unOpEval_isLit hop
    exact ⟨rfl, hheap'⟩
  | binOp _ _ hop ih₂ ih₁ =>
    simp only [enoughBurnsExpr, Bool.and_eq_true] at he
    obtain ⟨_, hheap'⟩ := ih₂ he.2 hheap
    obtain ⟨_, hheap''⟩ := ih₁ he.1 hheap'
    obtain ⟨l, rfl⟩ := binOpEval_isLit hop
    exact ⟨rfl, hheap''⟩
  | iteTrue _ _ ihc ih₁ =>
    simp only [enoughBurnsExpr, Bool.and_eq_true] at he
    obtain ⟨_, hheap'⟩ := ihc he.1.1 hheap
    exact ih₁ he.1.2 hheap'
  | iteFalse _ _ ihc ih₂ =>
    simp only [enoughBurnsExpr, Bool.and_eq_true] at he
    obtain ⟨_, hheap'⟩ := ihc he.1.1 hheap
    exact ih₂ he.2 hheap'
  | pair _ _ ih₂ ih₁ =>
    simp only [enoughBurnsExpr, Bool.and_eq_true] at he
    obtain ⟨hv₂, hheap'⟩ := ih₂ he.2 hheap
    obtain ⟨hv₁, hheap''⟩ := ih₁ he.1 hheap'
    exact ⟨by simp [enoughBurnsVal, hv₁, hv₂], hheap''⟩
  | fst _ ih =>
    obtain ⟨hv, hheap'⟩ := ih he hheap
    simp only [enoughBurnsVal, Bool.and_eq_true] at hv
    exact ⟨hv.1, hheap'⟩
  | snd _ ih =>
    obtain ⟨hv, hheap'⟩ := ih he hheap
    simp only [enoughBurnsVal, Bool.and_eq_true] at hv
    exact ⟨hv.2, hheap'⟩
  | injL _ ih =>
    obtain ⟨hv, hheap'⟩ := ih he hheap
    exact ⟨hv, hheap'⟩
  | injR _ ih =>
    obtain ⟨hv, hheap'⟩ := ih he hheap
    exact ⟨hv, hheap'⟩
  | load _ hl ih =>
    obtain ⟨_, hheap'⟩ := ih he hheap
    exact ⟨hheap' _ _ hl, hheap'⟩
  | store _ _ _ ih₂ ih₁ =>
    simp only [enoughBurnsExpr, Bool.and_eq_true] at he
    obtain ⟨hw, hheap'⟩ := ih₂ he.2 hheap
    obtain ⟨_, hheap''⟩ := ih₁ he.1 hheap'
    exact ⟨rfl, enoughBurnsHeap_insert hheap'' hw⟩
  | @burn _ _ cp cp' n _ σ' _ _ _ _ _ _ _ ih₂ ih₁ =>
    simp only [enoughBurnsExpr, Bool.and_eq_true] at he
    obtain ⟨_, hheap'⟩ := ih₂ he.2 hheap
    have hheap'' : enoughBurnsHeap (σ'.burnCallPerm cp n.toNat cp') := by
      intro k v hk
      rw [State.burnCallPerm_heap] at hk
      exact hheap' k v hk
    exact ih₁ he.1 hheap''
  | @app _ _ body f x _ _ _ _ v _ _ _ _ ih₂ ih₁ ihb =>
    simp only [enoughBurnsExpr, Bool.and_eq_true] at he
    obtain ⟨hv, hheap'⟩ := ih₂ he.2 hheap
    obtain ⟨hrec, hheap''⟩ := ih₁ he.1 hheap'
    have hbody : enoughBurnsExpr (subst' f (.recV f x body) (subst' x v body)) = true := by
      simp only [enoughBurnsVal, Bool.and_eq_true] at hrec
      exact enoughBurnsExpr_subst' f _ _ (enoughBurnsExpr_subst' x _ _ hrec.2 hv)
        (by simp [enoughBurnsVal, hrec.1, hrec.2])
    exact ihb hbody hheap''

/-! ### Lemma 2 & Theorem 1: Size decrease, burn preservation, and termination -/

/-- Head steps preserve `enoughBurns` and strictly decrease `(callPerms, nbUnprotectedApps,
pseudoSize)` (accounting for any forked threads `efs`). -/
public theorem headStep_sizeLT_and_enoughBurns {e₁ e₂ : Expr} {σ₁ σ₂ : State}
    {κ : List Observation} {efs : List Expr} (hstep : HeadStep e₁ σ₁ κ e₂ σ₂ efs)
    (he₁ : enoughBurnsExpr e₁ = true) (hheap₁ : enoughBurnsHeap σ₁) :
    SizeLT (σ₂.callPerms, nbUnprotectedApps e₂ + (efs.map nbUnprotectedApps).sum,
        pseudoSize e₂ + (efs.map pseudoSize).sum)
      (σ₁.callPerms, nbUnprotectedApps e₁, pseudoSize e₁) ∧
    enoughBurnsExpr e₂ = true ∧
    (∀ ef ∈ efs, enoughBurnsExpr ef = true) ∧
    enoughBurnsHeap σ₂ := by
  induction hstep with
  | recS f x e σ =>
    refine ⟨Prod.Lex.right _ (Prod.Lex.right _ (by simp [pseudoSize])), he₁, by simp, hheap₁⟩
  | pairS v₁ v₂ σ =>
    simp only [enoughBurnsExpr, Bool.and_eq_true] at he₁
    refine ⟨Prod.Lex.right _ (Prod.Lex.right _ (by simp [pseudoSize])),
      by simp [enoughBurnsExpr, enoughBurnsVal, he₁], by simp, hheap₁⟩
  | injLS v σ =>
    refine ⟨Prod.Lex.right _ (Prod.Lex.right _ (by simp [pseudoSize])), he₁, by simp, hheap₁⟩
  | injRS v σ =>
    refine ⟨Prod.Lex.right _ (Prod.Lex.right _ (by simp [pseudoSize])), he₁, by simp, hheap₁⟩
  | betaS f x e v σ =>
    simp only [enoughBurnsExpr, enoughBurnsVal, Bool.and_eq_true, decide_eq_true_eq] at he₁
    have hnb : nbUnprotectedApps (subst' f (.recV f x e) (subst' x v e)) = 0 := by
      rw [nbUnprotectedApps_subst', nbUnprotectedApps_subst', he₁.1.1]
    have heb : enoughBurnsExpr (subst' f (.recV f x e) (subst' x v e)) = true :=
      enoughBurnsExpr_subst' f _ _ (enoughBurnsExpr_subst' x _ _ he₁.1.2 he₁.2)
        (by simp [enoughBurnsVal, he₁.1.1, he₁.1.2])
    refine ⟨Prod.Lex.right _ (Prod.Lex.left _ _ (by simp [nbUnprotectedApps, hnb])),
      heb, by simp, hheap₁⟩
  | unOpS σ hop =>
    obtain ⟨l, rfl⟩ := unOpEval_isLit hop
    refine ⟨Prod.Lex.right _ (Prod.Lex.right _ (by simp [pseudoSize])), rfl, by simp, hheap₁⟩
  | binOpS σ hop =>
    obtain ⟨l, rfl⟩ := binOpEval_isLit hop
    refine ⟨Prod.Lex.right _ (Prod.Lex.right _ (by simp [pseudoSize])), rfl, by simp, hheap₁⟩
  | iteTrueS e₁ e₂ σ =>
    simp only [enoughBurnsExpr, Bool.and_eq_true] at he₁
    refine ⟨?_, he₁.1.2, by simp, hheap₁⟩
    by_cases h0 : nbUnprotectedApps e₂ = 0
    · refine Prod.Lex.right _ ?_
      have hnb : nbUnprotectedApps e₁ + 0 =
          nbUnprotectedApps (.ite (.val (boolV true)) e₁ e₂) := by
        simp [nbUnprotectedApps, h0]
      rw [List.map_nil, List.sum_nil, hnb]
      exact Prod.Lex.right _ (by simp [pseudoSize]; omega)
    · refine Prod.Lex.right _ (Prod.Lex.left _ _ ?_)
      simp [nbUnprotectedApps]
      omega
  | iteFalseS e₁ e₂ σ =>
    simp only [enoughBurnsExpr, Bool.and_eq_true] at he₁
    refine ⟨?_, he₁.2, by simp, hheap₁⟩
    by_cases h0 : nbUnprotectedApps e₁ = 0
    · refine Prod.Lex.right _ ?_
      have hnb : nbUnprotectedApps e₂ + 0 =
          nbUnprotectedApps (.ite (.val (boolV false)) e₁ e₂) := by
        simp [nbUnprotectedApps, h0]
      rw [List.map_nil, List.sum_nil, hnb]
      exact Prod.Lex.right _ (by simp [pseudoSize])
    · refine Prod.Lex.right _ (Prod.Lex.left _ _ ?_)
      simp [nbUnprotectedApps]
      omega
  | fstS v₁ v₂ σ =>
    simp only [enoughBurnsExpr, enoughBurnsVal, Bool.and_eq_true] at he₁
    refine ⟨Prod.Lex.right _ (Prod.Lex.right _ (by simp [pseudoSize])), he₁.1, by simp, hheap₁⟩
  | sndS v₁ v₂ σ =>
    simp only [enoughBurnsExpr, enoughBurnsVal, Bool.and_eq_true] at he₁
    refine ⟨Prod.Lex.right _ (Prod.Lex.right _ (by simp [pseudoSize])), he₁.2, by simp, hheap₁⟩
  | caseLS v e₁ e₂ σ =>
    simp only [enoughBurnsExpr, enoughBurnsVal, Bool.and_eq_true] at he₁
    refine ⟨?_, by simp [enoughBurnsExpr, he₁.1.1, he₁.1.2], by simp, hheap₁⟩
    by_cases h0 : nbUnprotectedApps e₂ = 0
    · refine Prod.Lex.right _ ?_
      have hnb : nbUnprotectedApps (.app e₁ (.val v)) + 0 =
          nbUnprotectedApps (.case (.val (.injLV v)) e₁ e₂) := by
        simp [nbUnprotectedApps, h0]
      rw [List.map_nil, List.sum_nil, hnb]
      exact Prod.Lex.right _ (by simp [pseudoSize]; omega)
    · refine Prod.Lex.right _ (Prod.Lex.left _ _ ?_)
      simp [nbUnprotectedApps]
      omega
  | caseRS v e₁ e₂ σ =>
    simp only [enoughBurnsExpr, enoughBurnsVal, Bool.and_eq_true] at he₁
    refine ⟨?_, by simp [enoughBurnsExpr, he₁.1.1, he₁.2], by simp, hheap₁⟩
    by_cases h0 : nbUnprotectedApps e₁ = 0
    · refine Prod.Lex.right _ ?_
      have hnb : nbUnprotectedApps (.app e₂ (.val v)) + 0 =
          nbUnprotectedApps (.case (.val (.injRV v)) e₁ e₂) := by
        simp [nbUnprotectedApps, h0]
      rw [List.map_nil, List.sum_nil, hnb]
      exact Prod.Lex.right _ (by simp [pseudoSize]; omega)
    · refine Prod.Lex.right _ (Prod.Lex.left _ _ ?_)
      simp [nbUnprotectedApps]
      omega
  | allocS σ _ _ =>
    simp only [enoughBurnsExpr, Bool.and_eq_true] at he₁
    refine ⟨Prod.Lex.right _ (Prod.Lex.right _ (by simp [pseudoSize])), rfl, by simp,
      enoughBurnsHeap_insertRange hheap₁ he₁.2⟩
  | freeS σ _ =>
    refine ⟨Prod.Lex.right _ (Prod.Lex.right _ (by simp [pseudoSize])), rfl, by simp,
      enoughBurnsHeap_erase hheap₁⟩
  | loadS σ hl =>
    refine ⟨Prod.Lex.right _ (Prod.Lex.right _ (by simp [pseudoSize])),
      hheap₁ _ _ hl, by simp, hheap₁⟩
  | storeS σ _ =>
    simp only [enoughBurnsExpr, Bool.and_eq_true] at he₁
    refine ⟨Prod.Lex.right _ (Prod.Lex.right _ (by simp [pseudoSize])), rfl, by simp,
      enoughBurnsHeap_insert hheap₁ he₁.2⟩
  | cmpXchgTrueS σ hl _ _ =>
    simp only [enoughBurnsExpr, Bool.and_eq_true] at he₁
    refine ⟨Prod.Lex.right _ (Prod.Lex.right _ (by simp [pseudoSize])),
      by simp [enoughBurnsExpr, enoughBurnsVal, hheap₁ _ _ hl], by simp,
      enoughBurnsHeap_insert hheap₁ he₁.2⟩
  | cmpXchgFalseS σ hl _ _ =>
    refine ⟨Prod.Lex.right _ (Prod.Lex.right _ (by simp [pseudoSize])),
      by simp [enoughBurnsExpr, enoughBurnsVal, hheap₁ _ _ hl], by simp, hheap₁⟩
  | xchgS σ hl =>
    simp only [enoughBurnsExpr, Bool.and_eq_true] at he₁
    refine ⟨Prod.Lex.right _ (Prod.Lex.right _ (by simp [pseudoSize])),
      hheap₁ _ _ hl, by simp, enoughBurnsHeap_insert hheap₁ he₁.2⟩
  | faaS σ _ =>
    refine ⟨Prod.Lex.right _ (Prod.Lex.right _ (by simp [pseudoSize])), rfl, by simp,
      enoughBurnsHeap_insert hheap₁ rfl⟩
  | burnS e σ hmem hlt _ =>
    simp only [enoughBurnsExpr, Bool.and_eq_true] at he₁
    refine ⟨Prod.Lex.left _ _ ?_, he₁.1, by simp, ?_⟩
    · rw [State.burnCallPerm_callPerms]
      exact mult_burnCallPerm hmem hlt _
    · intro k v hk
      rw [State.burnCallPerm_heap] at hk
      exact hheap₁ k v hk
  | @atomicBlockS e₀ _ _ _ hbig =>
    obtain ⟨hv, hheap₂⟩ := bigStep_enoughBurns hbig he₁ hheap₁
    refine ⟨?_, hv, by simp, hheap₂⟩
    rcases bigStep_callPerms_eq_or_mult hbig with heq | hlt
    · rw [heq]
      refine Prod.Lex.right _ ?_
      by_cases h0 : nbUnprotectedApps e₀ = 0
      · simp only [nbUnprotectedApps, List.map_nil, List.sum_nil, add_zero] at h0 ⊢
        rw [h0]
        exact Prod.Lex.right _ (by simp [pseudoSize])
      · refine Prod.Lex.left _ _ ?_
        simp only [nbUnprotectedApps, List.map_nil, List.sum_nil, add_zero] at h0 ⊢
        omega
    · exact Prod.Lex.left _ _ hlt
  | forkS e σ =>
    have he' : enoughBurnsExpr e = true := he₁
    refine ⟨?_, rfl, by simp [he'], hheap₁⟩
    refine Prod.Lex.right _ ?_
    have hnb : nbUnprotectedApps (.val unitV) + ([e].map nbUnprotectedApps).sum =
        nbUnprotectedApps (.fork e) := by
      simp [nbUnprotectedApps]
    rw [hnb]
    exact Prod.Lex.right _ (by simp [pseudoSize])
  | newProphS σ _ =>
    refine ⟨Prod.Lex.right _ (Prod.Lex.right _ (by simp [pseudoSize])), rfl, by simp, hheap₁⟩
  | @resolveS e₀ _ _ _ _ w p _ he ih =>
    simp only [enoughBurnsExpr, Bool.and_eq_true] at he₁
    obtain ⟨hsize, hv, hefs, hheap₂⟩ := ih he₁.1.1 hheap₁
    refine ⟨?_, hv, hefs, hheap₂⟩
    simp only [SizeLT, Prod.lex_iff, nbUnprotectedApps, pseudoSize] at hsize ⊢
    rcases hsize with hlt | ⟨heq1, hlt | ⟨heq2, hlt⟩⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨heq1, Or.inl (by omega)⟩
    · exact Or.inr ⟨heq1, Or.inr ⟨by omega, by omega⟩⟩

/-- Primitive steps preserve `enoughBurns` and strictly decrease `(callPerms, nbUnprotectedApps,
pseudoSize)`. -/
public theorem primStep_sizeLT_and_enoughBurns {e₁ e₂ : Expr} {σ₁ σ₂ : State}
    {κ : List Observation} {efs : List Expr} (hstep : PrimStep e₁ σ₁ κ e₂ σ₂ efs)
    (he₁ : enoughBurnsExpr e₁ = true) (hheap₁ : enoughBurnsHeap σ₁) :
    SizeLT (σ₂.callPerms, nbUnprotectedApps e₂ + (efs.map nbUnprotectedApps).sum,
        pseudoSize e₂ + (efs.map pseudoSize).sum)
      (σ₁.callPerms, nbUnprotectedApps e₁, pseudoSize e₁) ∧
    enoughBurnsExpr e₂ = true ∧
    (∀ ef ∈ efs, enoughBurnsExpr ef = true) ∧
    enoughBurnsHeap σ₂ := by
  rcases primStep_iff.mp hstep with ⟨K, e₁', e₂', rfl, rfl, hhead⟩
  have he₁' : enoughBurnsExpr e₁' = true :=
    (enoughBurnsExpr_fill_replace K he₁ id).1
  obtain ⟨hsize, he₂', hefs, hheap₂⟩ := headStep_sizeLT_and_enoughBurns hhead he₁' hheap₁
  have he₂ : enoughBurnsExpr (K.fill e₂') = true :=
    (enoughBurnsExpr_fill_replace K he₁ (fun _ => he₂')).2
  refine ⟨?_, he₂, hefs, hheap₂⟩
  rw [nbUnprotectedApps_fill K e₁', nbUnprotectedApps_fill K e₂',
    pseudoSize_fill K e₁', pseudoSize_fill K e₂']
  simp only [SizeLT, Prod.lex_iff] at hsize ⊢
  rcases hsize with hlt | ⟨heq1, hlt | ⟨heq2, hlt⟩⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨heq1, Or.inl (by omega)⟩
  · exact Or.inr ⟨heq1, Or.inr ⟨by omega, by omega⟩⟩

/-- Lemma 2 (Program steps decrease the program size and preserve enough burns, Section 2.3.1):
every thread-pool step from a configuration satisfying `enoughBurnsCfg` strictly decreases
`cfgSize` under `SizeLT` and preserves `enoughBurnsCfg`. -/
public theorem tpStep_sizeLT_and_enoughBurns {ρ ρ' : Cfg} {κ : List Observation}
    (hburn : enoughBurnsCfg ρ) (hstep : TpStep ρ κ ρ') :
    SizeLT (cfgSize ρ') (cfgSize ρ) ∧ enoughBurnsCfg ρ' := by
  rcases tpStep_iff.mp hstep with ⟨t₁, t₂, e₁, e₂, efs, hth₁, hth₂, hprim⟩
  have he₁ : enoughBurnsExpr e₁ = true := by
    apply hburn.1
    rw [hth₁]
    simp
  obtain ⟨hsize, he₂, hefs, hheap'⟩ := primStep_sizeLT_and_enoughBurns hprim he₁ hburn.2
  refine ⟨?_, ?_, hheap'⟩
  · simp only [cfgSize, hth₁, hth₂, List.map_append, List.map_cons, List.sum_append,
      List.sum_cons, SizeLT, Prod.lex_iff] at hsize ⊢
    rcases hsize with hlt | ⟨heq1, hlt | ⟨heq2, hlt⟩⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨heq1, Or.inl (by omega)⟩
    · exact Or.inr ⟨heq1, Or.inr ⟨by omega, by omega⟩⟩
  · intro e he
    rw [hth₂] at he
    simp only [List.mem_append, List.mem_cons] at he
    rcases he with (ht₁ | heq | ht₂) | hef
    · exact hburn.1 e (by rw [hth₁]; simp [ht₁])
    · rw [heq]; exact he₂
    · exact hburn.1 e (by rw [hth₁]; simp [ht₂])
    · exact hefs e hef

/-- Theorem 1 (No infinite executions, Section 2.3.1): every configuration satisfying
`enoughBurnsCfg` does not diverge. -/
public theorem no_infinite_executions (ρ : Cfg) (hburn : enoughBurnsCfg ρ) :
    ¬ Diverges ρ := by
  intro hdiv
  rcases diverges_iff.mp hdiv with ⟨τ, h0, hsteps⟩
  have hinv : ∀ n, enoughBurnsCfg (τ n) := by
    intro n
    induction n with
    | zero => rwa [h0]
    | succ n ih =>
      obtain ⟨κ, hstep⟩ := hsteps n
      exact (tpStep_sizeLT_and_enoughBurns ih hstep).2
  have hdec : ∀ n, SizeLT (cfgSize (τ (n + 1))) (cfgSize (τ n)) := by
    intro n
    obtain ⟨κ, hstep⟩ := hsteps n
    exact (tpStep_sizeLT_and_enoughBurns (hinv n) hstep).1
  have hno : ∀ s, ∀ n, cfgSize (τ n) = s → False := by
    intro s
    induction s using wellFounded_sizeLT.induction with
    | h s ih =>
      intro n hn
      exact ih (cfgSize (τ (n + 1))) (hn ▸ hdec n) (n + 1) rfl
  exact hno (cfgSize (τ 0)) 0 rfl

/-- Equivalent `Cslib.LTS` form of Theorem 1: no `Cslib.LTS.OmegaExecution` starts from a
configuration satisfying `enoughBurnsCfg`. -/
public theorem no_omegaExecution_of_enoughBurns (ρ : Cfg) (hburn : enoughBurnsCfg ρ)
    (ss : Cslib.ωSequence Cfg) (κs : Cslib.ωSequence (List Observation)) (h0 : ss 0 = ρ) :
    ¬ heapLangLTS.OmegaExecution ss κs := by
  intro hω
  exact no_infinite_executions ρ hburn
    ((diverges_iff_exists_omegaExecution ρ).mpr ⟨ss, κs, h0, hω⟩)

/-! ### Formalization Note: Counterexample to Literal Figure 7 (`Case` without `+ 1`)

In Figure 7 of `arXiv:2212.14126`, `nb_unprotected_apps` only adds `+ 1` for explicit `App`,
falling through to the generic sum of sub-expressions for `Case` (`match`). Since `Case` reduces
to a function application `App e₁ (Val v)` (Figure 6 caption), the literal Figure 7 definition
admits a burn-free infinite loop, refuting both Lemma 2 and Theorem 1 under the literal wording.
Adding `+ 1` on `Case` (as done in `nbUnprotectedApps` above) is the sharp repair. -/

/-- Literal Figure 7 definition of `nb_unprotected_apps`, omitting `+ 1` on `Case`. -/
@[expose] public def nbUnprotectedAppsLiteral : Expr → ℕ
  | .recE _ _ _ => 0
  | .burn _ _ e₂ _ => nbUnprotectedAppsLiteral e₂
  | .app e₁ e₂ => 1 + nbUnprotectedAppsLiteral e₁ + nbUnprotectedAppsLiteral e₂
  | .val _ => 0
  | .var _ => 0
  | .newProph => 0
  | .unOp _ e => nbUnprotectedAppsLiteral e
  | .binOp _ e₁ e₂ => nbUnprotectedAppsLiteral e₁ + nbUnprotectedAppsLiteral e₂
  | .ite e e₁ e₂ =>
      nbUnprotectedAppsLiteral e + nbUnprotectedAppsLiteral e₁ + nbUnprotectedAppsLiteral e₂
  | .pair e₁ e₂ => nbUnprotectedAppsLiteral e₁ + nbUnprotectedAppsLiteral e₂
  | .fst e => nbUnprotectedAppsLiteral e
  | .snd e => nbUnprotectedAppsLiteral e
  | .injL e => nbUnprotectedAppsLiteral e
  | .injR e => nbUnprotectedAppsLiteral e
  | .case e e₁ e₂ =>
      nbUnprotectedAppsLiteral e + nbUnprotectedAppsLiteral e₁ + nbUnprotectedAppsLiteral e₂
  | .alloc e₁ e₂ => nbUnprotectedAppsLiteral e₁ + nbUnprotectedAppsLiteral e₂
  | .free e => nbUnprotectedAppsLiteral e
  | .load e => nbUnprotectedAppsLiteral e
  | .store e₁ e₂ => nbUnprotectedAppsLiteral e₁ + nbUnprotectedAppsLiteral e₂
  | .cmpXchg e₁ e₂ e₃ =>
      nbUnprotectedAppsLiteral e₁ + nbUnprotectedAppsLiteral e₂ + nbUnprotectedAppsLiteral e₃
  | .xchg e₁ e₂ => nbUnprotectedAppsLiteral e₁ + nbUnprotectedAppsLiteral e₂
  | .faa e₁ e₂ => nbUnprotectedAppsLiteral e₁ + nbUnprotectedAppsLiteral e₂
  | .fork e => nbUnprotectedAppsLiteral e
  | .resolve e₁ e₂ e₃ =>
      nbUnprotectedAppsLiteral e₁ + nbUnprotectedAppsLiteral e₂ + nbUnprotectedAppsLiteral e₃
  | .atomicBlock e => nbUnprotectedAppsLiteral e

mutual
  /-- Expression burn check using the literal Figure 7 `nbUnprotectedAppsLiteral`. -/
  @[expose] public def enoughBurnsExprLiteral : Expr → Bool
    | .val v => enoughBurnsValLiteral v
    | .recE _ _ e => decide (nbUnprotectedAppsLiteral e = 0) && enoughBurnsExprLiteral e
    | .var _ => true
    | .newProph => true
    | .app e₁ e₂ => enoughBurnsExprLiteral e₁ && enoughBurnsExprLiteral e₂
    | .unOp _ e => enoughBurnsExprLiteral e
    | .binOp _ e₁ e₂ => enoughBurnsExprLiteral e₁ && enoughBurnsExprLiteral e₂
    | .ite e e₁ e₂ =>
        enoughBurnsExprLiteral e && enoughBurnsExprLiteral e₁ && enoughBurnsExprLiteral e₂
    | .pair e₁ e₂ => enoughBurnsExprLiteral e₁ && enoughBurnsExprLiteral e₂
    | .fst e => enoughBurnsExprLiteral e
    | .snd e => enoughBurnsExprLiteral e
    | .injL e => enoughBurnsExprLiteral e
    | .injR e => enoughBurnsExprLiteral e
    | .case e e₁ e₂ =>
        enoughBurnsExprLiteral e && enoughBurnsExprLiteral e₁ && enoughBurnsExprLiteral e₂
    | .alloc e₁ e₂ => enoughBurnsExprLiteral e₁ && enoughBurnsExprLiteral e₂
    | .free e => enoughBurnsExprLiteral e
    | .load e => enoughBurnsExprLiteral e
    | .store e₁ e₂ => enoughBurnsExprLiteral e₁ && enoughBurnsExprLiteral e₂
    | .cmpXchg e₁ e₂ e₃ =>
        enoughBurnsExprLiteral e₁ && enoughBurnsExprLiteral e₂ && enoughBurnsExprLiteral e₃
    | .xchg e₁ e₂ => enoughBurnsExprLiteral e₁ && enoughBurnsExprLiteral e₂
    | .faa e₁ e₂ => enoughBurnsExprLiteral e₁ && enoughBurnsExprLiteral e₂
    | .fork e => enoughBurnsExprLiteral e
    | .resolve e₁ e₂ e₃ =>
        enoughBurnsExprLiteral e₁ && enoughBurnsExprLiteral e₂ && enoughBurnsExprLiteral e₃
    | .burn e₁ _ e₂ _ => enoughBurnsExprLiteral e₁ && enoughBurnsExprLiteral e₂
    | .atomicBlock e => enoughBurnsExprLiteral e

  /-- Value burn check using the literal Figure 7 `nbUnprotectedAppsLiteral`. -/
  @[expose] public def enoughBurnsValLiteral : Val → Bool
    | .litV _ => true
    | .recV _ _ e => decide (nbUnprotectedAppsLiteral e = 0) && enoughBurnsExprLiteral e
    | .pairV v₁ v₂ => enoughBurnsValLiteral v₁ && enoughBurnsValLiteral v₂
    | .injLV v => enoughBurnsValLiteral v
    | .injRV v => enoughBurnsValLiteral v
end

/-- Configuration burn check under literal Figure 7. -/
public def enoughBurnsCfgLiteral (ρ : Cfg) : Prop :=
  (∀ e ∈ ρ.threads, enoughBurnsExprLiteral e = true) ∧
  (∀ l v, ρ.state.heap.lookup l = some v → enoughBurnsValLiteral v = true)

/-- Configuration size triple under literal Figure 7. -/
public def cfgSizeLiteral (ρ : Cfg) : Multiset CP × ℕ × ℕ :=
  (ρ.state.callPerms, (ρ.threads.map nbUnprotectedAppsLiteral).sum, (ρ.threads.map pseudoSize).sum)

/-- Concrete burn-free recursive closure `rec f(x) = match Inl () with Inl => f | Inr => ()`
exploiting `Case` to loop indefinitely without any `Burn`. -/
@[expose] public def literalLoopFun : Val :=
  .recV (.named "f") (.named "x") (.case (.val (.injLV unitV)) (.var "f") (.val unitV))

/-- Diverging configuration starting at `literalLoopFun ()` with empty state. -/
@[expose] public def literalLoopCfg0 : Cfg :=
  ⟨[.app (.val literalLoopFun) (.val unitV)], State.empty⟩

/-- Second state in the 2-cycle of `literalLoopCfg0`. -/
@[expose] public def literalLoopCfg1 : Cfg :=
  ⟨[.case (.val (.injLV unitV)) (.val literalLoopFun) (.val unitV)], State.empty⟩

/-- `literalLoopCfg0` satisfies the literal Figure 7 burn check. -/
public theorem counterexample_literal_enoughBurnsCfg :
    enoughBurnsCfgLiteral literalLoopCfg0 := by
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [literalLoopCfg0, List.mem_singleton] at he
    subst he
    rfl
  · intro l v hl
    simp [literalLoopCfg0] at hl

/-- `literalLoopCfg0` diverges in a 2-step cycle without using any call permissions or `Burn`. -/
public theorem counterexample_literal_diverges : Diverges literalLoopCfg0 := by
  rw [diverges_iff]
  refine ⟨fun n => if n % 2 = 0 then literalLoopCfg0 else literalLoopCfg1, rfl, fun n => ?_⟩
  by_cases hpar : n % 2 = 0
  · have hnext : (n + 1) % 2 ≠ 0 := by omega
    simp only [hpar, ↓reduceIte, hnext]
    refine ⟨[], tpStep_iff.mpr ⟨[], [], .app (.val literalLoopFun) (.val unitV),
      .case (.val (.injLV unitV)) (.val literalLoopFun) (.val unitV), [],
      rfl, rfl, primStep_of_headStep ?_⟩⟩
    simpa [literalLoopCfg0, literalLoopCfg1, literalLoopFun] using
      HeadStep.betaS (.named "f") (.named "x")
        (.case (.val (.injLV unitV)) (.var "f") (.val unitV)) unitV State.empty
  · have hnext : (n + 1) % 2 = 0 := by omega
    simp only [hpar, ↓reduceIte, hnext]
    refine ⟨[], tpStep_iff.mpr ⟨[], [],
      .case (.val (.injLV unitV)) (.val literalLoopFun) (.val unitV),
      .app (.val literalLoopFun) (.val unitV), [],
      rfl, rfl, primStep_of_headStep (HeadStep.caseLS unitV (.val literalLoopFun)
        (.val unitV) State.empty)⟩⟩

/-- Refutation of Theorem 1 under the literal Figure 7 `nb_unprotected_apps` (omitting `+ 1` on
`Case`). -/
public theorem counterexample_literal_theorem1_false :
    ¬ (∀ ρ, enoughBurnsCfgLiteral ρ → ¬ Diverges ρ) :=
  fun h => h literalLoopCfg0 counterexample_literal_enoughBurnsCfg counterexample_literal_diverges

/-- Refutation of Lemma 2 under the literal Figure 7 `nb_unprotected_apps`: the `Case` step from
`literalLoopCfg1` to `literalLoopCfg0` strictly increases `nbUnprotectedAppsLiteral` from `0` to
`1` while leaving `callPerms` empty. -/
public theorem counterexample_literal_lemma2_false :
    ¬ (∀ ρ ρ' κ, enoughBurnsCfgLiteral ρ → TpStep ρ κ ρ' →
        SizeLT (cfgSizeLiteral ρ') (cfgSizeLiteral ρ) ∧ enoughBurnsCfgLiteral ρ') := by
  intro h
  have hburn1 : enoughBurnsCfgLiteral literalLoopCfg1 := by
    refine ⟨?_, fun l v hl => by simp [literalLoopCfg1] at hl⟩
    intro e he
    simp only [literalLoopCfg1, List.mem_singleton] at he
    subst he
    rfl
  have hstep : TpStep literalLoopCfg1 [] literalLoopCfg0 :=
    tpStep_iff.mpr ⟨[], [], .case (.val (.injLV unitV)) (.val literalLoopFun) (.val unitV),
      .app (.val literalLoopFun) (.val unitV), [], rfl, rfl,
      primStep_of_headStep (HeadStep.caseLS unitV (.val literalLoopFun) (.val unitV) State.empty)⟩
  have hlt := (h literalLoopCfg1 literalLoopCfg0 [] hburn1 hstep).1
  cases hlt with
  | left _ _ hmult =>
    have hdm := mult_implies_isDershowitzMannaLT hmult
    rcases hdm with ⟨X, Y, Z, hZ, _, hB, _⟩
    simp only [literalLoopCfg1, State.empty_callPerms] at hB
    exact hZ (add_eq_zero.mp hB.symm).2
  | right _ h2 =>
    cases h2 with
    | left _ _ hnat =>
      simp [literalLoopCfg0, literalLoopCfg1, nbUnprotectedAppsLiteral] at hnat

end Papers.arxiv_2212_14126
