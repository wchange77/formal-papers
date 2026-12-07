module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Runge, Tabea Bordis, Alex Potanin,
   Thomas Thüm, Ina Schaefer, "Flexible Correct-by-Construction Programming", arXiv:2211.15261,
   https://arxiv.org/abs/2211.15261v2, DOI: https://doi.org/10.46298/lmcs-19(2:16)2023. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.HoareRefinement.GuardedCommand
public import PaperLib.Logic.HoareRefinement.Refinement
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Set.Defs

/-!
# Classic CbC Refinement Rules, CbC-Block Contracts, and Hygienic Block Translation

Formalizes Section 2 and Section 3.2 (with `Rule 1` and `Rule 2`) of Runge, Bordis, Potanin,
Thüm, and Schaefer (*Flexible Correct-by-Construction Programming*, `arXiv:2211.15261`,
LMCS 19(2:16), 2023) on top of `PaperLib.Logic.HoareRefinement.GuardedCommand` and
`PaperLib.Logic.HoareRefinement.Refinement`.

## Main declarations

- `Papers.arxiv_2211_15261.VarProcSpec`, `Papers.arxiv_2211_15261.cbc_skip_iff`,
  `Papers.arxiv_2211_15261.cbc_varAssign_iff`, `Papers.arxiv_2211_15261.cbc_seq_iff`,
  `Papers.arxiv_2211_15261.cbc_cond_iff`, `Papers.arxiv_2211_15261.cbc_loop_sound`,
  `Papers.arxiv_2211_15261.cbc_loop_iff_of_det`, `Papers.arxiv_2211_15261.cbc_weakenPre`,
  `Papers.arxiv_2211_15261.cbc_strengthenPost`, `Papers.arxiv_2211_15261.cbc_varProcCall_iff`,
  `Papers.arxiv_2211_15261.varProcCall_inc_witness`: the eight classic Correctness-by-Construction
  (CbC) refinement rules (`def:refinementRules`).
- `Papers.arxiv_2211_15261.blockIntro_iff`, `Papers.arxiv_2211_15261.blockFramedIntro_iff`,
  `Papers.arxiv_2211_15261.blockIntro_sound`,
  `Papers.arxiv_2211_15261.blockFramedIntro_sound`, `Papers.arxiv_2211_15261.blockInst_sound`,
  `Papers.arxiv_2211_15261.blockFramedInst_sound`,
  `Papers.arxiv_2211_15261.blockInst_diamond_of_det`,
  `Papers.arxiv_2211_15261.blockInst_iff_of_det`,
  `Papers.arxiv_2211_15261.blockInst_expand_sound`: CbC-Block introduction and instantiation
  rules (`Block-Introduction`, `Block-Instantiation`) and occurrence-scoped recursive block
  expansion.
- `Papers.arxiv_2211_15261.BlockExpr`, `Papers.arxiv_2211_15261.BlockStmt`,
  `Papers.arxiv_2211_15261.BlockStmt.alphaConvert`,
  `Papers.arxiv_2211_15261.blockExec_alphaConvert`,
  `Papers.arxiv_2211_15261.BlockTranslation`,
  `Papers.arxiv_2211_15261.BlockTranslation.methodView`,
  `Papers.arxiv_2211_15261.BlockTranslation.writeAssignable`,
  `Papers.arxiv_2211_15261.BlockTranslation.Valid`,
  `Papers.arxiv_2211_15261.BlockTranslation.toMethodSpec`,
  `Papers.arxiv_2211_15261.blockTranslation_call_iff`,
  `Papers.arxiv_2211_15261.swapBlock_valid`,
  `Papers.arxiv_2211_15261.swapBlock_call_valid`,
  `Papers.arxiv_2211_15261.readOnlyOffset_valid`,
  `Papers.arxiv_2211_15261.readOnlyOffset_call_valid`: hygiene-preserving $\alpha$-conversion
  for local variables and scoped translation of named blocks with read-only `accessible` parameters
  and mutable `assignable` fields into `HoareRefinement.MethodSpec`s (Section 3.2).
-/

public section

namespace Papers.arxiv_2211_15261

open HoareRefinement

universe u v

section ClassicCbCRules

variable {State : Type u} (env : String → MethodSpec State)

/-- **Skip rule** (`def:refinementRules`): `{P} skip {Q}` holds if and only if `P` implies `Q`.
-/
theorem cbc_skip_iff (P Q : State → Prop) :
    HoareValid env P .skip Q ↔ ∀ σ, P σ → Q σ :=
  hoareValid_skip_iff env P Q

/-- **State-assignment rule** (`def:refinementRules`): `{P} assign f {Q}` holds if and only if
`P σ` implies `Q (f σ)`. -/
theorem cbc_assign_iff (P : State → Prop) (f : State → State) (Q : State → Prop) :
    HoareValid env P (.assign f) Q ↔ ∀ σ, P σ → Q (f σ) :=
  hoareValid_assign_iff env P f Q

/-- **Variable-assignment rule** (`def:refinementRules`): `{P} x := E {Q}` holds on variable
stores `Var → Val` if and only if `P` implies `Q[x := E]`. -/
theorem cbc_varAssign_iff {Var : Type u} {Val : Type v} [DecidableEq Var]
    (env' : String → MethodSpec (Var → Val)) (P : (Var → Val) → Prop)
    (x : Var) (E : (Var → Val) → Val) (Q : (Var → Val) → Prop) :
    HoareValid env' P (Stmt.varAssign x E) Q ↔
      ∀ σ, P σ → Q (fun y ↦ if y = x then E σ else σ y) :=
  hoareValid_varAssign_iff env' P x E Q

/-- **Composition rule** (`def:refinementRules`): `{P} S₁ ; S₂ {Q}` holds if and only if there
exists an intermediate condition `M` such that `{P} S₁ {M}` and `{M} S₂ {Q}` hold. -/
theorem cbc_seq_iff (P : State → Prop) (S₁ S₂ : Stmt State) (Q : State → Prop) :
    HoareValid env P (.seq S₁ S₂) Q ↔
      ∃ M : State → Prop, HoareValid env P S₁ M ∧ HoareValid env M S₂ Q :=
  hoareValid_seq_iff env P S₁ S₂ Q

/-- **Selection rule** (`def:refinementRules`): `{P} if G₁ → S₁ elseif ... Gₙ → Sₙ fi {Q}` holds
if and only if `P` implies `G₁ ∨ ... ∨ Gₙ` and every branch `{P ∧ Gᵢ} Sᵢ {Q}` holds. -/
theorem cbc_cond_iff (P : State → Prop)
    (branches : List ((State → Prop) × Stmt State)) (Q : State → Prop) :
    HoareValid env P (.cond branches) Q ↔
      (∀ σ, P σ → ∃ b ∈ branches, b.1 σ) ∧
      (∀ b ∈ branches, HoareValid env (fun σ ↦ P σ ∧ b.1 σ) b.2 Q) :=
  hoareValid_cond_iff env P branches Q

/-- **Repetition rule soundness** (`def:refinementRules`): `{P} do [I, V] G → S od {Q}` holds
whenever `P ⟹ I`, `I ∧ ¬G ⟹ Q`, `{I ∧ G} S {I}`, and `∀ V₀, {I ∧ G ∧ V = V₀} S {0 ≤ V < V₀}`.
-/
theorem cbc_loop_sound (P I : State → Prop) (V : State → Int) (G : State → Prop)
    (body : Stmt State) (Q : State → Prop)
    (hinit : ∀ σ, P σ → I σ)
    (hexit : ∀ σ, I σ ∧ ¬ G σ → Q σ)
    (hinv : HoareValid env (fun σ ↦ I σ ∧ G σ) body I)
    (hvar : ∀ V₀ : Int, HoareValid env (fun σ ↦ I σ ∧ G σ ∧ V σ = V₀) body
      (fun σ ↦ 0 ≤ V σ ∧ V σ < V₀)) :
    HoareValid env P (.loop I V G body) Q :=
  hoareValid_loop_of_invariant env P I V G body Q hinit hexit hinv hvar

/-- **Repetition rule equivalence** (`def:refinementRules`): for structurally deterministic concrete
loop bodies, `{P} do [I₀, V₀] G → S od {Q}` holds if and only if an invariant `I` and variant `V`
exist satisfying all four repetition side conditions. -/
theorem cbc_loop_iff_of_det (P I₀ : State → Prop) (V₀ : State → Int) (G : State → Prop)
    (body : Stmt State) (Q : State → Prop)
    (hconc : body.IsConcrete) (hdet : body.IsStructDet env) :
    HoareValid env P (.loop I₀ V₀ G body) Q ↔
      ∃ (I : State → Prop) (V : State → Int),
        (∀ σ, P σ → I σ) ∧
        (∀ σ, I σ ∧ ¬ G σ → Q σ) ∧
        HoareValid env (fun σ ↦ I σ ∧ G σ) body I ∧
        (∀ v : Int, HoareValid env (fun σ ↦ I σ ∧ G σ ∧ V σ = v) body
          (fun σ ↦ I σ ∧ 0 ≤ V σ ∧ V σ < v)) :=
  hoareValid_loop_iff_of_det env P I₀ V₀ G body Q hconc hdet

/-- **Weaken-precondition rule** (`def:refinementRules`): if `P ⟹ P'` and `{P'} S {Q}`, then
`{P} S {Q}`. -/
theorem cbc_weakenPre (P P' : State → Prop) (S : Stmt State) (Q : State → Prop)
    (himp : ∀ σ, P σ → P' σ) (hvalid : HoareValid env P' S Q) :
    HoareValid env P S Q :=
  hoareValid_weakenPre env P P' S Q himp hvalid

/-- **Strengthen-postcondition rule** (`def:refinementRules`): if `{P} S {Q'}` and `Q' ⟹ Q`,
then `{P} S {Q}`. -/
theorem cbc_strengthenPost (P : State → Prop) (S : Stmt State) (Q' Q : State → Prop)
    (himp : ∀ σ, Q' σ → Q σ) (hvalid : HoareValid env P S Q') :
    HoareValid env P S Q :=
  hoareValid_strengthenPost env P S Q' Q himp hvalid

/-- **Method-call rule** (`def:refinementRules`): `{P} call m {Q}` holds if and only if `P`
implies `(env m).pre` and `(env m).post` implies `Q`. -/
theorem cbc_call_iff (P : State → Prop) (m : String) (Q : State → Prop) :
    HoareValid env P (.call m) Q ↔
      (∀ σ, P σ → (env m).pre σ) ∧ (∀ σ₀ σ₁, P σ₀ → (env m).post σ₀ σ₁ → Q σ₁) :=
  hoareValid_call_iff env P m Q

/-- Formal procedure specification `{P'} m(p₁, ..., pₙ) → r {Q'}` over variable stores
`Var → Val`, relating formal parameter valuations to return values `r : Val`. -/
structure VarProcSpec (Var : Type u) (Val : Type v) where
  /-- Formal parameter names `(p₁, ..., pₙ)`. -/
  params : List Var
  /-- Formal return variable name `r`. -/
  retVar : Var
  /-- Precondition `P'` over formal parameter store. -/
  pre : Set (Var → Val)
  /-- Postcondition `Q'` relating pre-state formal parameter store and post-state with `r`. -/
  post : Set ((Var → Val) × (Var → Val))
  /-- Operational evaluation relation producing return value `r : Val` from formal parameters. -/
  exec : Set ((Var → Val) × Val)
  /-- Every execution on valid formal arguments terminates and satisfies `post`. -/
  sound : ∀ σₚ ∈ pre, (∃ r, (σₚ, r) ∈ exec) ∧ ∀ r, (σₚ, r) ∈ exec →
    ∃ σ', σ' retVar = r ∧ (σₚ, σ') ∈ post

/-- Substitutes actual argument expressions `a₁, ..., aₙ` for formal parameters `p₁, ..., pₙ`
in a variable store `σ : Var → Val`. -/
@[expose] def bindActualArgs {Var : Type u} {Val : Type v} [DecidableEq Var]
    (params : List Var) (actuals : List ((Var → Val) → Val)) (σ : Var → Val) : Var → Val :=
  match params, actuals with
  | p :: ps, a :: as => fun y ↦ if y = p then a σ else bindActualArgs ps as σ y
  | _, _ => σ

/-- Updates variable `b` with return value `r` in caller store `σ`. -/
@[expose] def writeReturnVar {Var : Type u} {Val : Type v} [DecidableEq Var]
    (b : Var) (σ : Var → Val) (r : Val) : Var → Val :=
  fun y ↦ if y = b then r else σ y

/-- Lifts a `VarProcSpec` together with actual argument expressions `actuals` into a `ProcSpec`
over caller stores `Var → Val` (`[pᵢ \ aᵢ]` and `[old(pᵢ) \ old(aᵢ), r \ b]`). -/
@[expose] def VarProcSpec.toProcSpec {Var : Type u} {Val : Type v} [DecidableEq Var]
    (spec : VarProcSpec Var Val) (actuals : List ((Var → Val) → Val)) :
    ProcSpec (Var → Val) Val where
  pre := fun σ ↦ bindActualArgs spec.params actuals σ ∈ spec.pre
  post := fun σ₀ r ↦ ∃ σ', σ' spec.retVar = r ∧
    (bindActualArgs spec.params actuals σ₀, σ') ∈ spec.post
  exec := fun σ₀ r ↦ (bindActualArgs spec.params actuals σ₀, r) ∈ spec.exec
  sound := fun σ₀ hpre ↦ spec.sound (bindActualArgs spec.params actuals σ₀) hpre

/-- **Parameterized variable-store method-call rule** (`def:refinementRules`): calling
`m(a₁,...,aₙ) → b` against `{P'} m(p₁,...,pₙ) → r {Q'}` satisfies `{P} call m {Q}` if and only if
`P ⟹ P'[pᵢ \ aᵢ]` and `Q'[old(pᵢ) \ old(aᵢ), r \ b] ⟹ Q`. -/
theorem cbc_varProcCall_iff {Var : Type u} {Val : Type v} [DecidableEq Var]
    (env' : String → MethodSpec (Var → Val))
    (spec : VarProcSpec Var Val) (actuals : List ((Var → Val) → Val)) (b : Var)
    (m : String)
    (hm : env' m = (spec.toProcSpec actuals).toMethodSpec (fun σ ↦ σ) (writeReturnVar b))
    (P Q : (Var → Val) → Prop) :
    HoareValid env' P (.call m) Q ↔
      (∀ σ, P σ → bindActualArgs spec.params actuals σ ∈ spec.pre) ∧
      (∀ σ₀ r σ', P σ₀ → σ' spec.retVar = r →
        (bindActualArgs spec.params actuals σ₀, σ') ∈ spec.post → Q (writeReturnVar b σ₀ r)) := by
  rw [hoareValid_procCall_iff env' (spec.toProcSpec actuals) (fun σ ↦ σ) (writeReturnVar b) m hm]
  simp only [VarProcSpec.toProcSpec]
  constructor
  · rintro ⟨hpre, hpost⟩
    exact ⟨hpre, fun σ₀ r σ' hp hr hpost' ↦ hpost σ₀ r hp ⟨σ', hr, hpost'⟩⟩
  · rintro ⟨hpre, hpost⟩
    refine ⟨hpre, ?_⟩
    rintro σ₀ r hp ⟨σ', hr, hpost'⟩
    exact hpost σ₀ r σ' hp hr hpost'

/-- Non-vacuous intended-domain witness instantiating `VarProcSpec`, `VarProcSpec.toProcSpec`,
and `cbc_varProcCall_iff`: an integer increment procedure `inc(x) → r` returning `x + 1` invoked
via `inc(a) → b`. -/
theorem varProcCall_inc_witness (n : Int) (hn : 0 ≤ n)
    (env' : String → MethodSpec (String → Int))
    (hm : env' "inc" =
      (({ params := ["x"]
          retVar := "r"
          pre := {σ | 0 ≤ σ "x"}
          post := {p | p.2 "r" = p.1 "x" + 1}
          exec := {p | p.2 = p.1 "x" + 1}
          sound := fun σₚ _ ↦
            ⟨⟨σₚ "x" + 1, rfl⟩, fun r hr ↦
              ⟨fun y ↦ if y = "r" then r else σₚ y, rfl, hr⟩⟩ } :
          VarProcSpec String Int).toProcSpec [fun σ ↦ σ "a"]).toMethodSpec
        (fun σ ↦ σ) (writeReturnVar "b")) :
    HoareValid env' (fun σ ↦ σ "a" = n) (.call "inc") (fun σ ↦ σ "b" = n + 1) := by
  rw [cbc_varProcCall_iff env' _ [fun σ ↦ σ "a"] "b" "inc" hm]
  refine ⟨fun σ ha ↦ ?_, fun σ₀ r σ' ha hr hpost ↦ ?_⟩
  · simp [bindActualArgs, ha, hn]
  · simp only [bindActualArgs, ↓reduceIte, Set.mem_ofPred_eq] at hpost
    simp [writeReturnVar, ← hr, hpost, ha]

end ClassicCbCRules

section CbCBlockRules

variable {State : Type u} (env : String → MethodSpec State)

/-- **Block-Introduction characterization** (`Block-Introduction`, single-state postcondition):
`{P} Block B {Q}` holds if and only if `P ⟹ P'` and, whenever `P` is satisfiable, `Q' ⟹ Q`. -/
theorem blockIntro_iff (P : State → Prop) (name : String) (P' Q' Q : State → Prop) :
    HoareValid env P (.block name P' (fun _ ↦ Q')) Q ↔
      (∀ σ, P σ → P' σ) ∧ ((∃ σ₀, P σ₀) → ∀ σ, Q' σ → Q σ) := by
  rw [hoareValid_block_iff]
  constructor
  · rintro ⟨hpre, hpost⟩
    exact ⟨hpre, fun ⟨σ₀, hp₀⟩ σ hq' ↦ hpost σ₀ hp₀ σ hq'⟩
  · rintro ⟨hpre, hpost⟩
    exact ⟨hpre, fun σ₀ hp₀ σ hq' ↦ hpost ⟨σ₀, hp₀⟩ σ hq'⟩

/-- **Framed Block-Introduction characterization** (`Block-Introduction`, relational
postcondition): `{P} Block B {Q}` holds if and only if `P ⟹ P'` and `P σ₀ → Q' σ₀ σ₁ → Q σ₁`.
-/
theorem blockFramedIntro_iff (P : State → Prop) (name : String) (P' : State → Prop)
    (Q' : State → State → Prop) (Q : State → Prop) :
    HoareValid env P (.block name P' Q') Q ↔
      (∀ σ, P σ → P' σ) ∧ ∀ σ₀, P σ₀ → ∀ σ₁, Q' σ₀ σ₁ → Q σ₁ :=
  hoareValid_block_iff env P name P' Q' Q

/-- **Block-Introduction rule** (`Block-Introduction`, single-state postcondition): `{P} S {Q}`
is refinable to `{P'} Block B {Q'}` whenever `P ⟹ P'` and `Q' ⟹ Q`. -/
theorem blockIntro_sound (P P' Q' Q : State → Prop) (name : String)
    (hpre : ∀ σ, P σ → P' σ) (hpost : ∀ σ, Q' σ → Q σ) :
    HoareValid env P (.block name P' (fun _ ↦ Q')) Q :=
  hoareValid_of_blockIntro_unary env P P' Q' Q name hpre hpost

/-- **Framed Block-Introduction rule** (`Block-Introduction`, relational postcondition):
`{P} S {Q}` is refinable to `{P'} Block B {Q'}` whenever `P ⟹ P'` and `P σ₀ → Q' σ₀ σ₁ → Q σ₁`.
-/
theorem blockFramedIntro_sound (P P' : State → Prop) (Q' : State → State → Prop)
    (Q : State → Prop) (name : String)
    (hpre : ∀ σ, P σ → P' σ) (hpost : ∀ σ₀ σ₁, P σ₀ → Q' σ₀ σ₁ → Q σ₁) :
    HoareValid env P (.block name P' Q') Q :=
  hoareValid_of_blockIntro env P P' Q' Q name hpre hpost

/-- **Block-Instantiation rule (Hoare validity)** (`Block-Instantiation`, single-state
postcondition): if `body` satisfies `{P'} body {Q'}` and `{P} Block B {Q}` holds, then
`{P} body {Q}` holds. -/
theorem blockInst_sound (P P' Q' Q : State → Prop) (name : String) (body : Stmt State)
    (hinst : HoareValid env P' body Q')
    (href : HoareValid env P (.block name P' (fun _ ↦ Q')) Q) :
    HoareValid env P body Q :=
  hoareValid_of_blockInst_unary env P P' Q' Q name body hinst href

/-- **Framed Block-Instantiation rule (Hoare validity)** (`Block-Instantiation`, relational
postcondition): if `body` satisfies `{fun σ ↦ σ = σ₀ ∧ P' σ} body {Q' σ₀}` for every `σ₀` and
`{P} Block B {Q}` holds, then `{P} body {Q}` holds. -/
theorem blockFramedInst_sound (P P' : State → Prop) (Q' : State → State → Prop)
    (Q : State → Prop) (name : String) (body : Stmt State)
    (hinst : ∀ σ₀, HoareValid env (fun σ ↦ σ = σ₀ ∧ P' σ) body (Q' σ₀))
    (href : HoareValid env P (.block name P' Q') Q) :
    HoareValid env P body Q :=
  hoareValid_of_blockInst env P P' Q' Q name body hinst href

/-- **Block-Instantiation rule (dynamic-logic diamond form)** (`Block-Instantiation`): when
`body` is concrete and structurally deterministic, `P' ⟹ ⟨body⟩ Q'` together with `{P} Block B {Q}`
establishes `{P} body {Q}` and `P ⟹ ⟨body⟩ Q`. -/
theorem blockInst_diamond_of_det (P P' Q' Q : State → Prop) (name : String) (body : Stmt State)
    (hconc : body.IsConcrete) (hdet : body.IsStructDet env)
    (hdiam : Diamond env P' body Q')
    (href : HoareValid env P (.block name P' (fun _ ↦ Q')) Q) :
    HoareValid env P body Q ∧ Diamond env P body Q := by
  have hvalid : HoareValid env P' body Q' :=
    (diamond_iff_hoareValid_of_det env hconc hdet).1 hdiam
  have hbody : HoareValid env P body Q := blockInst_sound env P P' Q' Q name body hvalid href
  exact ⟨hbody, hoareValid_imp_diamond env hconc hbody⟩

/-- **Block-Instantiation equivalence (dynamic-logic diamond form)** (`Rule 2`,
`Block-Instantiation`): for a concrete, structurally deterministic statement `body`,
`{P} body {Q}` holds if and only if `P ⟹ ⟨body⟩ Q`. -/
theorem blockInst_iff_of_det (P : State → Prop) (body : Stmt State) (Q : State → Prop)
    (hconc : body.IsConcrete) (hdet : body.IsStructDet env) :
    HoareValid env P body Q ↔ Diamond env P body Q :=
  (diamond_iff_hoareValid_of_det env hconc hdet).symm

/-- **Occurrence-scoped recursive Block-Instantiation soundness** (`Block-Instantiation` with
nested blocks): instantiating all blocks occurring in a hole-free statement `body` via concrete
implementations satisfying each occurring block's relational contract produces a concrete statement
`body.expandBlocks impls` satisfying both `{P} · {Q}` and `P ⟹ ⟨·⟩ Q`. -/
theorem blockInst_expand_sound
    (impls : String → (State → Prop) → (State → State → Prop) → Stmt State)
    {P Q : State → Prop} {body : Stmt State} (hhf : body.IsHoleFree)
    (hconcImpls : body.BlocksSatisfy fun name P'' Q'' ↦ (impls name P'' Q'').IsConcrete)
    (hvalidImpls : body.BlocksSatisfy fun name P'' Q'' ↦
      ∀ σ₀, HoareValid env (fun σ ↦ σ = σ₀ ∧ P'' σ) (impls name P'' Q'') (Q'' σ₀))
    (hbody : HoareValid env P body Q) :
    HoareValid env P (body.expandBlocks impls) Q ∧
      Diamond env P (body.expandBlocks impls) Q := by
  have hexp : HoareValid env P (body.expandBlocks impls) Q :=
    Stmt.expandBlocks_sound env impls hvalidImpls hbody
  exact ⟨hexp, hoareValid_imp_diamond env (Stmt.expandBlocks_isConcrete impls hhf hconcImpls) hexp⟩

end CbCBlockRules

section BlockTranslationAndAlphaRenaming

/-- Arithmetic expressions over integer variables used in structured imperative blocks. -/
inductive BlockExpr : Type where
  /-- Integer literal constant. -/
  | lit : Int → BlockExpr
  /-- Variable reference `x`. -/
  | var : String → BlockExpr
  /-- Integer addition `e₁ + e₂`. -/
  | add : BlockExpr → BlockExpr → BlockExpr
  /-- Integer subtraction `e₁ - e₂`. -/
  | sub : BlockExpr → BlockExpr → BlockExpr
  deriving DecidableEq, Repr

/-- Evaluates a `BlockExpr` in a variable valuation `σ : String → Int`. -/
@[expose] def BlockExpr.eval (σ : String → Int) : BlockExpr → Int
  | .lit n => n
  | .var x => σ x
  | .add e₁ e₂ => e₁.eval σ + e₂.eval σ
  | .sub e₁ e₂ => e₁.eval σ - e₂.eval σ

@[simp, grind =]
theorem BlockExpr.eval_lit (σ : String → Int) (n : Int) : (BlockExpr.lit n).eval σ = n :=
  rfl

@[simp, grind =]
theorem BlockExpr.eval_var (σ : String → Int) (x : String) : (BlockExpr.var x).eval σ = σ x :=
  rfl

@[simp, grind =]
theorem BlockExpr.eval_add (σ : String → Int) (e₁ e₂ : BlockExpr) :
    (BlockExpr.add e₁ e₂).eval σ = e₁.eval σ + e₂.eval σ :=
  rfl

@[simp, grind =]
theorem BlockExpr.eval_sub (σ : String → Int) (e₁ e₂ : BlockExpr) :
    (BlockExpr.sub e₁ e₂).eval σ = e₁.eval σ - e₂.eval σ :=
  rfl

/-- Renames variable occurrences `old ↦ new` inside a `BlockExpr`. -/
@[expose] def BlockExpr.renameVar (old new : String) : BlockExpr → BlockExpr
  | .lit n => .lit n
  | .var x => .var (if x = old then new else x)
  | .add e₁ e₂ => .add (e₁.renameVar old new) (e₂.renameVar old new)
  | .sub e₁ e₂ => .sub (e₁.renameVar old new) (e₂.renameVar old new)

/-- All variable names occurring in a `BlockExpr`. -/
@[expose] def BlockExpr.vars : BlockExpr → List String
  | .lit _ => []
  | .var x => [x]
  | .add e₁ e₂ => e₁.vars ++ e₂.vars
  | .sub e₁ e₂ => e₁.vars ++ e₂.vars

/-- Structured imperative block statements supporting scoped local variable declarations
(`localDecl x e body`) as in Section 3.2 of `arXiv:2211.15261`. -/
inductive BlockStmt : Type where
  /-- Empty statement `skip`. -/
  | skip : BlockStmt
  /-- Assignment `x := e` to an existing variable or field. -/
  | assign : String → BlockExpr → BlockStmt
  /-- Scoped local variable declaration `int x = e; body` (subject to capture-avoiding
  $\alpha$-conversion when translating blocks to methods). -/
  | localDecl : String → BlockExpr → BlockStmt → BlockStmt
  /-- Sequential composition `s₁ ; s₂`. -/
  | seq : BlockStmt → BlockStmt → BlockStmt
  /-- Conditional branch `if (e > 0) s₁ else s₂`. -/
  | ifPos : BlockExpr → BlockStmt → BlockStmt → BlockStmt
  deriving DecidableEq, Repr

/-- All variable names (free or bound) appearing in a `BlockStmt`. -/
@[expose] def BlockStmt.vars : BlockStmt → List String
  | .skip => []
  | .assign x e => x :: e.vars
  | .localDecl x e body => x :: (e.vars ++ body.vars)
  | .seq s₁ s₂ => s₁.vars ++ s₂.vars
  | .ifPos e s₁ s₂ => e.vars ++ s₁.vars ++ s₂.vars

/-- Renames free occurrences of `old` to `new` inside a `BlockStmt`, stopping at inner
binders for `old`. -/
@[expose] def BlockStmt.renameFree (old new : String) : BlockStmt → BlockStmt
  | .skip => .skip
  | .assign x e => .assign (if x = old then new else x) (e.renameVar old new)
  | .localDecl x e body =>
      let e' := e.renameVar old new
      if x = old then .localDecl x e' body else .localDecl x e' (body.renameFree old new)
  | .seq s₁ s₂ => .seq (s₁.renameFree old new) (s₂.renameFree old new)
  | .ifPos e s₁ s₂ => .ifPos (e.renameVar old new) (s₁.renameFree old new) (s₂.renameFree old new)

/-- Capture-avoiding $\alpha$-conversion of scoped local variable binders `old ↦ new` across
a `BlockStmt` (`barendregt1984lambda`, `kohlbecker1986hygienic`, Section 3.2). -/
@[expose] def BlockStmt.alphaConvert (old new : String) : BlockStmt → BlockStmt
  | .skip => .skip
  | .assign x e => .assign x e
  | .localDecl x e body =>
      let body' := body.alphaConvert old new
      if x = old then .localDecl new e (body'.renameFree old new) else .localDecl x e body'
  | .seq s₁ s₂ => .seq (s₁.alphaConvert old new) (s₂.alphaConvert old new)
  | .ifPos e s₁ s₂ => .ifPos e (s₁.alphaConvert old new) (s₂.alphaConvert old new)

/-- Big-step operational evaluation `BlockExec s σ σ'` for structured `BlockStmt`s, restoring
caller variable bindings upon exiting each `localDecl` block scope. -/
inductive BlockExec : BlockStmt → (String → Int) → (String → Int) → Prop where
  /-- `skip` leaves the state unchanged. -/
  | skip (σ : String → Int) : BlockExec .skip σ σ
  /-- `assign x e` updates `x` to `e.eval σ`. -/
  | assign (x : String) (e : BlockExpr) (σ : String → Int) :
      BlockExec (.assign x e) σ (fun y ↦ if y = x then e.eval σ else σ y)
  /-- `localDecl x e body` binds `x` to `e.eval σ` during `body` and restores caller's `σ x`
  upon block exit. -/
  | localDecl (x : String) (e : BlockExpr) (body : BlockStmt) (σ σ₁ : String → Int) :
      BlockExec body (fun y ↦ if y = x then e.eval σ else σ y) σ₁ →
      BlockExec (.localDecl x e body) σ (fun y ↦ if y = x then σ x else σ₁ y)
  /-- `seq s₁ s₂` executes `s₁` followed by `s₂`. -/
  | seq {s₁ s₂ : BlockStmt} {σ₀ σ₁ σ₂ : String → Int} :
      BlockExec s₁ σ₀ σ₁ → BlockExec s₂ σ₁ σ₂ → BlockExec (.seq s₁ s₂) σ₀ σ₂
  /-- `ifPos e s₁ s₂` takes `s₁` when `0 < e.eval σ`. -/
  | ifTrue {e : BlockExpr} {s₁ s₂ : BlockStmt} {σ σ' : String → Int} :
      0 < e.eval σ → BlockExec s₁ σ σ' → BlockExec (.ifPos e s₁ s₂) σ σ'
  /-- `ifPos e s₁ s₂` takes `s₂` when `e.eval σ ≤ 0`. -/
  | ifFalse {e : BlockExpr} {s₁ s₂ : BlockStmt} {σ σ' : String → Int} :
      e.eval σ ≤ 0 → BlockExec s₂ σ σ' → BlockExec (.ifPos e s₁ s₂) σ σ'

/-- Big-step execution `BlockExec` of structured block statements is deterministic. -/
theorem blockExec_det {s : BlockStmt} {σ σ₁ σ₂ : String → Int}
    (h₁ : BlockExec s σ σ₁) (h₂ : BlockExec s σ σ₂) : σ₁ = σ₂ := by
  induction h₁ generalizing σ₂ with
  | skip => cases h₂; rfl
  | assign => cases h₂; rfl
  | localDecl x e body σ σ₁' _ ih =>
      cases h₂ with
      | localDecl _ _ _ _ σ₂' hb₂ =>
          have heq := ih hb₂
          subst heq
          rfl
  | seq _ _ ih₁ ih₂ =>
      cases h₂ with
      | seq ha hb =>
          have heq := ih₁ ha
          exact ih₂ (heq ▸ hb)
  | ifTrue hp _ ih =>
      cases h₂ with
      | ifTrue _ hb => exact ih hb
      | ifFalse hl _ => omega
  | ifFalse hl _ ih =>
      cases h₂ with
      | ifTrue hp _ => omega
      | ifFalse _ hb => exact ih hb

/-- Free variable names appearing in a `BlockStmt` (read or written outside local bindings). -/
@[expose] def BlockStmt.freeVars : BlockStmt → List String
  | .skip => []
  | .assign x e => x :: e.vars
  | .localDecl x e body => e.vars ++ body.freeVars.filter (· != x)
  | .seq s₁ s₂ => s₁.freeVars ++ s₂.freeVars
  | .ifPos e s₁ s₂ => e.vars ++ s₁.freeVars ++ s₂.freeVars

private theorem blockExpr_renameVar_eq_self {old new : String} (e : BlockExpr)
    (hold : old ∉ e.vars) : e.renameVar old new = e := by
  induction e with
  | lit _ => rfl
  | var x =>
      simp only [BlockExpr.vars, List.mem_singleton] at hold
      simp [BlockExpr.renameVar, Ne.symm hold]
  | add e₁ e₂ ih₁ ih₂ =>
      simp only [BlockExpr.vars, List.mem_append, not_or] at hold
      simp [BlockExpr.renameVar, ih₁ hold.1, ih₂ hold.2]
  | sub e₁ e₂ ih₁ ih₂ =>
      simp only [BlockExpr.vars, List.mem_append, not_or] at hold
      simp [BlockExpr.renameVar, ih₁ hold.1, ih₂ hold.2]

private theorem blockExpr_not_mem_vars_renameVar {old new : String} (hne : old ≠ new)
    (e : BlockExpr) : old ∉ (e.renameVar old new).vars := by
  induction e with
  | lit _ => simp [BlockExpr.renameVar, BlockExpr.vars]
  | var x =>
      simp only [BlockExpr.renameVar]
      split_ifs with h
      · simp [BlockExpr.vars, hne]
      · simp [BlockExpr.vars, Ne.symm h]
  | add e₁ e₂ ih₁ ih₂ =>
      simp [BlockExpr.renameVar, BlockExpr.vars, ih₁, ih₂]
  | sub e₁ e₂ ih₁ ih₂ =>
      simp [BlockExpr.renameVar, BlockExpr.vars, ih₁, ih₂]

private theorem blockStmt_renameFree_eq_self {old new : String} :
    ∀ (s : BlockStmt), old ∉ s.freeVars → s.renameFree old new = s
  | .skip, _ => rfl
  | .assign x e, hold => by
      simp only [BlockStmt.freeVars, List.mem_cons, not_or] at hold
      simp [BlockStmt.renameFree, Ne.symm hold.1, blockExpr_renameVar_eq_self e hold.2]
  | .localDecl x e body, hold => by
      simp only [BlockStmt.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, not_or,
        not_and] at hold
      have he : e.renameVar old new = e := blockExpr_renameVar_eq_self e hold.1
      simp only [BlockStmt.renameFree, he]
      split_ifs with hx
      · rfl
      · rw [blockStmt_renameFree_eq_self body (fun hmem ↦ hold.2 hmem (Ne.symm hx))]
  | .seq s₁ s₂, hold => by
      simp only [BlockStmt.freeVars, List.mem_append, not_or] at hold
      simp [BlockStmt.renameFree, blockStmt_renameFree_eq_self s₁ hold.1,
        blockStmt_renameFree_eq_self s₂ hold.2]
  | .ifPos e s₁ s₂, hold => by
      simp only [BlockStmt.freeVars, List.mem_append, not_or] at hold
      simp [BlockStmt.renameFree, blockExpr_renameVar_eq_self e hold.1.1,
        blockStmt_renameFree_eq_self s₁ hold.1.2, blockStmt_renameFree_eq_self s₂ hold.2]

private theorem blockStmt_not_mem_freeVars_renameFree {old new : String} (hne : old ≠ new) :
    ∀ (s : BlockStmt), old ∉ (s.renameFree old new).freeVars
  | .skip => by simp [BlockStmt.renameFree, BlockStmt.freeVars]
  | .assign x e => by
      simp only [BlockStmt.renameFree, BlockStmt.freeVars, List.mem_cons, not_or]
      refine ⟨?_, blockExpr_not_mem_vars_renameVar hne e⟩
      split_ifs with h
      · exact hne
      · exact Ne.symm h
  | .localDecl x e body => by
      simp only [BlockStmt.renameFree]
      split_ifs with hx
      · subst hx
        simp [BlockStmt.freeVars, blockExpr_not_mem_vars_renameVar hne e]
      · simp only [BlockStmt.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, not_or,
          not_and]
        exact ⟨blockExpr_not_mem_vars_renameVar hne e,
          fun hmem _ ↦ blockStmt_not_mem_freeVars_renameFree hne body hmem⟩
  | .seq s₁ s₂ => by
      simp [BlockStmt.renameFree, BlockStmt.freeVars,
        blockStmt_not_mem_freeVars_renameFree hne s₁,
        blockStmt_not_mem_freeVars_renameFree hne s₂]
  | .ifPos e s₁ s₂ => by
      simp [BlockStmt.renameFree, BlockStmt.freeVars, blockExpr_not_mem_vars_renameVar hne e,
        blockStmt_not_mem_freeVars_renameFree hne s₁,
        blockStmt_not_mem_freeVars_renameFree hne s₂]

private def NoCapture (old new : String) : BlockStmt → Prop
  | .skip => True
  | .assign x e => x ≠ new ∧ new ∉ e.vars
  | .localDecl x e body =>
      new ∉ e.vars ∧
        if x = old then new ∉ body.vars
        else if x = new then old ∉ body.freeVars
        else NoCapture old new body
  | .seq s₁ s₂ => NoCapture old new s₁ ∧ NoCapture old new s₂
  | .ifPos e s₁ s₂ => new ∉ e.vars ∧ NoCapture old new s₁ ∧ NoCapture old new s₂

private theorem noCapture_alphaConvert {old new : String} (hne : old ≠ new) :
    ∀ (s : BlockStmt), new ∉ s.vars → NoCapture old new (s.alphaConvert old new)
  | .skip, _ => trivial
  | .assign x e, hnew => by
      simp only [BlockStmt.vars, List.mem_cons, not_or] at hnew
      exact ⟨Ne.symm hnew.1, hnew.2⟩
  | .localDecl x e body, hnew => by
      simp only [BlockStmt.vars, List.mem_cons, List.mem_append, not_or] at hnew
      rcases hnew with ⟨hnx, hne', hnb⟩
      simp only [BlockStmt.alphaConvert]
      split_ifs with hx
      · simp only [NoCapture, hne.symm, ↓reduceIte]
        exact ⟨hne', blockStmt_not_mem_freeVars_renameFree hne (body.alphaConvert old new)⟩
      · simp only [NoCapture, hx, Ne.symm hnx, ↓reduceIte]
        exact ⟨hne', noCapture_alphaConvert hne body hnb⟩
  | .seq s₁ s₂, hnew => by
      simp only [BlockStmt.vars, List.mem_append, not_or] at hnew
      exact ⟨noCapture_alphaConvert hne s₁ hnew.1, noCapture_alphaConvert hne s₂ hnew.2⟩
  | .ifPos e s₁ s₂, hnew => by
      simp only [BlockStmt.vars, List.mem_append, not_or] at hnew
      exact ⟨hnew.1.1, noCapture_alphaConvert hne s₁ hnew.1.2,
        noCapture_alphaConvert hne s₂ hnew.2⟩

private def RenamedState (σ₀ : String → Int) (old new : String)
    (σ_ren σ_orig : String → Int) : Prop :=
  σ_ren new = σ_orig old ∧ σ_ren old = σ₀ old ∧ ∀ y, y ≠ old → y ≠ new → σ_ren y = σ_orig y

private theorem renamedState_update {σ₀ : String → Int} {old new x : String}
    {σ_ren σ_orig : String → Int} (hne : old ≠ new) (hxnew : x ≠ new)
    (hrel : RenamedState σ₀ old new σ_ren σ_orig) {v_ren v_orig : Int} (hev : v_ren = v_orig) :
    RenamedState σ₀ old new
      (fun y ↦ if y = (if x = old then new else x) then v_ren else σ_ren y)
      (fun y ↦ if y = x then v_orig else σ_orig y) := by
  refine ⟨?_, ?_, ?_⟩
  · by_cases hx : x = old
    · subst hx; simp [hev]
    · simp [hx, Ne.symm hx, Ne.symm hxnew, hrel.1]
  · by_cases hx : x = old
    · subst hx; simp [hne, hrel.2.1]
    · simp [hx, Ne.symm hx, hrel.2.1]
  · intro y hyold hynew
    by_cases hx : x = old
    · subst hx; simp [hyold, hynew, hrel.2.2 y hyold hynew]
    · by_cases hyx : y = x
      · subst hyx; simp [hx, hev]
      · simp [hx, hyx, hrel.2.2 y hyold hynew]

private theorem blockExpr_eval_of_renamedState {σ₀ : String → Int} {old new : String}
    {σ_ren σ_orig : String → Int} (hrel : RenamedState σ₀ old new σ_ren σ_orig)
    (e : BlockExpr) (hnew : new ∉ e.vars) :
    (e.renameVar old new).eval σ_ren = e.eval σ_orig := by
  induction e with
  | lit _ => rfl
  | var x =>
      simp only [BlockExpr.vars, List.mem_singleton] at hnew
      simp only [BlockExpr.renameVar, BlockExpr.eval]
      split_ifs with hx
      · subst hx; exact hrel.1
      · exact hrel.2.2 x hx (fun h ↦ hnew h.symm)
  | add e₁ e₂ ih₁ ih₂ =>
      simp only [BlockExpr.vars, List.mem_append, not_or] at hnew
      simp only [BlockExpr.renameVar, BlockExpr.eval, ih₁ hnew.1, ih₂ hnew.2]
  | sub e₁ e₂ ih₁ ih₂ =>
      simp only [BlockExpr.vars, List.mem_append, not_or] at hnew
      simp only [BlockExpr.renameVar, BlockExpr.eval, ih₁ hnew.1, ih₂ hnew.2]

private theorem blockExpr_eval_eq_of_eq_on {e : BlockExpr} {σ₁ σ₂ : String → Int}
    (heq : ∀ v ∈ e.vars, σ₁ v = σ₂ v) : e.eval σ₁ = e.eval σ₂ := by
  induction e with
  | lit _ => rfl
  | var x => exact heq x (List.mem_singleton.2 rfl)
  | add e₁ e₂ ih₁ ih₂ =>
      simp only [BlockExpr.vars, List.mem_append] at heq
      simp only [BlockExpr.eval, ih₁ (fun v hv ↦ heq v (Or.inl hv)),
        ih₂ (fun v hv ↦ heq v (Or.inr hv))]
  | sub e₁ e₂ ih₁ ih₂ =>
      simp only [BlockExpr.vars, List.mem_append] at heq
      simp only [BlockExpr.eval, ih₁ (fun v hv ↦ heq v (Or.inl hv)),
        ih₂ (fun v hv ↦ heq v (Or.inr hv))]

private theorem blockExec_preserves_not_mem_vars {s : BlockStmt} {σ σ' : String → Int}
    (hex : BlockExec s σ σ') {v : String} (hv : v ∉ s.vars) : σ' v = σ v := by
  induction hex with
  | skip => rfl
  | assign x e σ =>
      simp only [BlockStmt.vars, List.mem_cons, not_or] at hv
      simp [hv.1]
  | localDecl x e body σ σ₁ _ ih =>
      simp only [BlockStmt.vars, List.mem_cons, List.mem_append, not_or] at hv
      simp [hv.1, ih hv.2.2]
  | seq _ _ ih₁ ih₂ =>
      simp only [BlockStmt.vars, List.mem_append, not_or] at hv
      rw [ih₂ hv.2, ih₁ hv.1]
  | ifTrue _ _ ih =>
      simp only [BlockStmt.vars, List.mem_append, not_or] at hv
      exact ih hv.1.2
  | ifFalse _ _ ih =>
      simp only [BlockStmt.vars, List.mem_append, not_or] at hv
      exact ih hv.2

private theorem blockExec_preserves_not_mem_freeVars {s : BlockStmt} {σ σ' : String → Int}
    (hex : BlockExec s σ σ') {v : String} (hv : v ∉ s.freeVars) : σ' v = σ v := by
  induction hex with
  | skip => rfl
  | assign x e σ =>
      simp only [BlockStmt.freeVars, List.mem_cons, not_or] at hv
      simp [hv.1]
  | localDecl x e body σ σ₁ _ ih =>
      simp only [BlockStmt.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, not_or,
        not_and] at hv
      by_cases hvx : v = x
      · subst hvx; simp
      · simp [hvx, ih (fun hmem ↦ hv.2 hmem hvx)]
  | seq _ _ ih₁ ih₂ =>
      simp only [BlockStmt.freeVars, List.mem_append, not_or] at hv
      rw [ih₂ hv.2, ih₁ hv.1]
  | ifTrue _ _ ih =>
      simp only [BlockStmt.freeVars, List.mem_append, not_or] at hv
      exact ih hv.1.2
  | ifFalse _ _ ih =>
      simp only [BlockStmt.freeVars, List.mem_append, not_or] at hv
      exact ih hv.2

private theorem blockExec_agreeOff {w : String} :
    ∀ {s : BlockStmt}, w ∉ s.vars → ∀ {σ₁ σ₂ σ'₁ : String → Int},
      (∀ y, y ≠ w → σ₁ y = σ₂ y) → BlockExec s σ₁ σ'₁ →
      ∃ σ'₂, BlockExec s σ₂ σ'₂ ∧ (∀ y, y ≠ w → σ'₁ y = σ'₂ y) ∧ σ'₂ w = σ₂ w := by
  intro s
  induction s with
  | skip =>
      intro _ σ₁ σ₂ σ'₁ hag hex
      cases hex
      exact ⟨σ₂, BlockExec.skip σ₂, hag, rfl⟩
  | assign x e =>
      intro hw σ₁ σ₂ σ'₁ hag hex
      simp only [BlockStmt.vars, List.mem_cons, not_or] at hw
      cases hex
      have hev : e.eval σ₁ = e.eval σ₂ :=
        blockExpr_eval_eq_of_eq_on (fun v hv ↦ hag v (fun h ↦ hw.2 (h ▸ hv)))
      refine ⟨_, BlockExec.assign x e σ₂, fun y hy ↦ ?_, by simp [hw.1]⟩
      by_cases hyx : y = x
      · subst hyx; simp [hev]
      · simp [hyx, hag y hy]
  | localDecl x e body ih =>
      intro hw σ₁ σ₂ σ'₁ hag hex
      simp only [BlockStmt.vars, List.mem_cons, List.mem_append, not_or] at hw
      rcases hw with ⟨hnx, hwe, hwb⟩
      cases hex with
      | localDecl _ _ _ _ σm hbody =>
          have hev : e.eval σ₁ = e.eval σ₂ :=
            blockExpr_eval_eq_of_eq_on (fun v hv ↦ hag v (fun h ↦ hwe (h ▸ hv)))
          obtain ⟨σm', hbody', hagm, _⟩ :=
            ih hwb (σ₂ := fun y ↦ if y = x then e.eval σ₂ else σ₂ y) (fun y hy ↦ by
              by_cases hyx : y = x
              · simp [hyx, hev]
              · simp [hyx, hag y hy]) hbody
          refine ⟨_, BlockExec.localDecl x e body σ₂ σm' hbody', fun y hy ↦ ?_, ?_⟩
          · change (if y = x then σ₁ x else σm y) = (if y = x then σ₂ x else σm' y)
            by_cases hyx : y = x
            · simp [hyx, hag x (Ne.symm hnx)]
            · simp [hyx, hagm y hy]
          · simp only [hnx, ↓reduceIte]
            have hpres := blockExec_preserves_not_mem_vars hbody' hwb
            simp only [hnx, ↓reduceIte] at hpres
            exact hpres
  | seq s₁ s₂ ih₁ ih₂ =>
      intro hw σ₁ σ₂ σ'₁ hag hex
      simp only [BlockStmt.vars, List.mem_append, not_or] at hw
      cases hex with
      | seq h₁ h₂ =>
          obtain ⟨σm, hex₁, hagm, hwm⟩ := ih₁ hw.1 hag h₁
          obtain ⟨σ'₂, hex₂, hag', hww⟩ := ih₂ hw.2 hagm h₂
          exact ⟨σ'₂, BlockExec.seq hex₁ hex₂, hag', hww.trans hwm⟩
  | ifPos e s₁ s₂ ih₁ ih₂ =>
      intro hw σ₁ σ₂ σ'₁ hag hex
      simp only [BlockStmt.vars, List.mem_append, not_or] at hw
      have hev : e.eval σ₁ = e.eval σ₂ :=
        blockExpr_eval_eq_of_eq_on (fun v hv ↦ hag v (fun h ↦ hw.1.1 (h ▸ hv)))
      cases hex with
      | ifTrue hp h₁ =>
          obtain ⟨σ'₂, hex₁, hag', hww⟩ := ih₁ hw.1.2 hag h₁
          exact ⟨σ'₂, BlockExec.ifTrue (hev ▸ hp) hex₁, hag', hww⟩
      | ifFalse hl h₂ =>
          obtain ⟨σ'₂, hex₂, hag', hww⟩ := ih₂ hw.2 hag h₂
          exact ⟨σ'₂, BlockExec.ifFalse (hev ▸ hl) hex₂, hag', hww⟩

private theorem blockExec_agreeOnFree :
    ∀ {s : BlockStmt} {σ₁ σ₂ σ'₁ : String → Int},
      (∀ y ∈ s.freeVars, σ₁ y = σ₂ y) → BlockExec s σ₁ σ'₁ →
      ∃ σ'₂, BlockExec s σ₂ σ'₂ ∧ ∀ y ∈ s.freeVars, σ'₁ y = σ'₂ y := by
  intro s
  induction s with
  | skip =>
      intro σ₁ σ₂ σ'₁ hag hex
      cases hex
      exact ⟨σ₂, BlockExec.skip σ₂, hag⟩
  | assign x e =>
      intro σ₁ σ₂ σ'₁ hag hex
      simp only [BlockStmt.freeVars, List.mem_cons] at hag ⊢
      cases hex
      have hev : e.eval σ₁ = e.eval σ₂ :=
        blockExpr_eval_eq_of_eq_on (fun v hv ↦ hag v (Or.inr hv))
      refine ⟨_, BlockExec.assign x e σ₂, fun y hy ↦ ?_⟩
      by_cases hyx : y = x
      · subst hyx; simp [hev]
      · simp [hyx, hag y hy]
  | localDecl x e body ih =>
      intro σ₁ σ₂ σ'₁ hag hex
      simp only [BlockStmt.freeVars, List.mem_append, List.mem_filter, bne_iff_ne] at hag ⊢
      cases hex with
      | localDecl _ _ _ _ σm hbody =>
          have hev : e.eval σ₁ = e.eval σ₂ :=
            blockExpr_eval_eq_of_eq_on (fun v hv ↦ hag v (Or.inl hv))
          obtain ⟨σm', hbody', hagm⟩ :=
            ih (σ₂ := fun y ↦ if y = x then e.eval σ₂ else σ₂ y) (fun y hy ↦ by
              by_cases hyx : y = x
              · simp [hyx, hev]
              · simp [hyx, hag y (Or.inr ⟨hy, hyx⟩)]) hbody
          refine ⟨_, BlockExec.localDecl x e body σ₂ σm' hbody', fun y hy ↦ ?_⟩
          change (if y = x then σ₁ x else σm y) = (if y = x then σ₂ x else σm' y)
          by_cases hyx : y = x
          · subst hyx
            rcases hy with hye | ⟨_, hne⟩
            · simp [hag y (Or.inl hye)]
            · exact False.elim (hne rfl)
          · simp only [hyx, ↓reduceIte]
            by_cases hyb : y ∈ body.freeVars
            · exact hagm y hyb
            · rw [blockExec_preserves_not_mem_freeVars hbody hyb,
                blockExec_preserves_not_mem_freeVars hbody' hyb]
              simp [hyx, hag y hy]
  | seq s₁ s₂ ih₁ ih₂ =>
      intro σ₁ σ₂ σ'₁ hag hex
      simp only [BlockStmt.freeVars, List.mem_append] at hag ⊢
      cases hex with
      | seq h₁ h₂ =>
          obtain ⟨σm, hex₁, hagm⟩ := ih₁ (fun y hy ↦ hag y (Or.inl hy)) h₁
          obtain ⟨σ'₂, hex₂, hag'⟩ := ih₂ (fun y hy ↦ by
            by_cases hy₁ : y ∈ s₁.freeVars
            · exact hagm y hy₁
            · rw [blockExec_preserves_not_mem_freeVars h₁ hy₁,
                blockExec_preserves_not_mem_freeVars hex₁ hy₁]
              exact hag y (Or.inr hy)) h₂
          exact ⟨σ'₂, BlockExec.seq hex₁ hex₂, fun y hy ↦ by
            rcases hy with hy₁ | hy₂
            · by_cases hy₂ : y ∈ s₂.freeVars
              · exact hag' y hy₂
              · rw [blockExec_preserves_not_mem_freeVars h₂ hy₂,
                  blockExec_preserves_not_mem_freeVars hex₂ hy₂]
                exact hagm y hy₁
            · exact hag' y hy₂⟩
  | ifPos e s₁ s₂ ih₁ ih₂ =>
      intro σ₁ σ₂ σ'₁ hag hex
      simp only [BlockStmt.freeVars, List.mem_append] at hag ⊢
      have hev : e.eval σ₁ = e.eval σ₂ :=
        blockExpr_eval_eq_of_eq_on (fun v hv ↦ hag v (Or.inl (Or.inl hv)))
      cases hex with
      | ifTrue hp h₁ =>
          obtain ⟨σ'₂, hex₁, hag'⟩ := ih₁ (fun y hy ↦ hag y (Or.inl (Or.inr hy))) h₁
          refine ⟨σ'₂, BlockExec.ifTrue (hev ▸ hp) hex₁, fun y hy ↦ ?_⟩
          by_cases hy₁ : y ∈ s₁.freeVars
          · exact hag' y hy₁
          · rw [blockExec_preserves_not_mem_freeVars h₁ hy₁,
              blockExec_preserves_not_mem_freeVars hex₁ hy₁]
            exact hag y hy
      | ifFalse hl h₂ =>
          obtain ⟨σ'₂, hex₂, hag'⟩ := ih₂ (fun y hy ↦ hag y (Or.inr hy)) h₂
          refine ⟨σ'₂, BlockExec.ifFalse (hev ▸ hl) hex₂, fun y hy ↦ ?_⟩
          by_cases hy₂ : y ∈ s₂.freeVars
          · exact hag' y hy₂
          · rw [blockExec_preserves_not_mem_freeVars h₂ hy₂,
              blockExec_preserves_not_mem_freeVars hex₂ hy₂]
            exact hag y hy

private theorem blockExec_total : ∀ (s : BlockStmt) (σ : String → Int), ∃ σ', BlockExec s σ σ'
  | .skip, σ => ⟨σ, BlockExec.skip σ⟩
  | .assign x e, σ => ⟨_, BlockExec.assign x e σ⟩
  | .localDecl x e body, σ => by
      obtain ⟨σ₁, hb⟩ := blockExec_total body (fun y ↦ if y = x then e.eval σ else σ y)
      exact ⟨_, BlockExec.localDecl x e body σ σ₁ hb⟩
  | .seq s₁ s₂, σ => by
      obtain ⟨σ₁, h₁⟩ := blockExec_total s₁ σ
      obtain ⟨σ₂, h₂⟩ := blockExec_total s₂ σ₁
      exact ⟨σ₂, BlockExec.seq h₁ h₂⟩
  | .ifPos e s₁ s₂, σ => by
      by_cases hp : 0 < e.eval σ
      · obtain ⟨σ₁, h₁⟩ := blockExec_total s₁ σ
        exact ⟨σ₁, BlockExec.ifTrue hp h₁⟩
      · obtain ⟨σ₂, h₂⟩ := blockExec_total s₂ σ
        exact ⟨σ₂, BlockExec.ifFalse (Int.not_lt.1 hp) h₂⟩

private theorem blockExec_renameFree_forward {σ₀ : String → Int} {old new : String}
    (hne : old ≠ new) :
    ∀ {s : BlockStmt} {σ_ren σ_orig σ_orig' : String → Int},
      NoCapture old new s → RenamedState σ₀ old new σ_ren σ_orig → BlockExec s σ_orig σ_orig' →
      ∃ σ_ren', BlockExec (s.renameFree old new) σ_ren σ_ren' ∧
        RenamedState σ₀ old new σ_ren' σ_orig'
  | .skip, σ_ren, σ_orig, _, _, hrel, .skip _ => ⟨σ_ren, BlockExec.skip σ_ren, hrel⟩
  | .assign x e, σ_ren, σ_orig, _, ⟨hxnew, hnewe⟩, hrel, .assign _ _ _ =>
      ⟨_, BlockExec.assign _ _ σ_ren,
        renamedState_update hne hxnew hrel (blockExpr_eval_of_renamedState hrel e hnewe)⟩
  | .seq s₁ s₂, σ_ren, σ_orig, _, ⟨hnc₁, hnc₂⟩, hrel, .seq h₁ h₂ => by
      obtain ⟨σ_ren₁, hr₁, hrel₁⟩ := blockExec_renameFree_forward hne hnc₁ hrel h₁
      obtain ⟨σ_ren₂, hr₂, hrel₂⟩ := blockExec_renameFree_forward hne hnc₂ hrel₁ h₂
      exact ⟨σ_ren₂, BlockExec.seq hr₁ hr₂, hrel₂⟩
  | .ifPos e s₁ s₂, σ_ren, σ_orig, _, ⟨hnewe, hnc₁, hnc₂⟩, hrel, hex => by
      have hev := blockExpr_eval_of_renamedState hrel e hnewe
      cases hex with
      | ifTrue hp h₁ =>
          obtain ⟨σ_ren', hr₁, hrel'⟩ := blockExec_renameFree_forward hne hnc₁ hrel h₁
          exact ⟨σ_ren', BlockExec.ifTrue (hev ▸ hp) hr₁, hrel'⟩
      | ifFalse hl h₂ =>
          obtain ⟨σ_ren', hr₂, hrel'⟩ := blockExec_renameFree_forward hne hnc₂ hrel h₂
          exact ⟨σ_ren', BlockExec.ifFalse (hev ▸ hl) hr₂, hrel'⟩
  | .localDecl x e body, σ_ren, σ_orig, _, ⟨hnewe, hncb⟩, hrel, hex => by
      have hev := blockExpr_eval_of_renamedState hrel e hnewe
      cases hex with
      | localDecl _ _ _ _ σm hbody =>
          by_cases hxold : x = old
          · subst x
            simp only [↓reduceIte] at hncb
            simp only [BlockStmt.renameFree, ↓reduceIte]
            let σ_ren₁ : String → Int :=
              fun y ↦ if y = old then (e.renameVar old new).eval σ_ren else σ_ren y
            have hag₁ : ∀ y, y ≠ new →
                (fun y ↦ if y = old then e.eval σ_orig else σ_orig y) y = σ_ren₁ y := by
              intro y hynew
              by_cases hyold : y = old
              · subst hyold; simp [σ_ren₁, hev]
              · simp [σ_ren₁, hyold, hrel.2.2 y hyold hynew]
            obtain ⟨σ_ren', hbody', hag', hnew'⟩ := blockExec_agreeOff hncb hag₁ hbody
            have hnew'' : σ_ren' new = σ_orig old := by
              simpa [σ_ren₁, hne.symm, hrel.1] using hnew'
            refine ⟨_, BlockExec.localDecl old (e.renameVar old new) body σ_ren σ_ren' hbody',
              by simp [hne.symm, hnew''], by simp [hrel.2.1],
              fun y hyold hynew ↦ by simp [hyold, (hag' y hynew).symm]⟩
          · by_cases hxnew : x = new
            · subst x
              simp only [hxold, ↓reduceIte] at hncb
              simp only [BlockStmt.renameFree, hxold, ↓reduceIte,
                blockStmt_renameFree_eq_self body hncb]
              let σ_ren₁ : String → Int :=
                fun y ↦ if y = new then (e.renameVar old new).eval σ_ren else σ_ren y
              have hag₁ : ∀ y ∈ body.freeVars,
                  (fun y ↦ if y = new then e.eval σ_orig else σ_orig y) y = σ_ren₁ y := by
                intro y hyb
                have hyold : y ≠ old := fun h ↦ hncb (h ▸ hyb)
                by_cases hynew : y = new
                · subst hynew; simp [σ_ren₁, hev]
                · simp [σ_ren₁, hynew, hrel.2.2 y hyold hynew]
              obtain ⟨σ_ren', hbody', hag'⟩ := blockExec_agreeOnFree hag₁ hbody
              have hold' : σ_ren' old = σ₀ old := by
                rw [blockExec_preserves_not_mem_freeVars hbody' hncb]
                simp [σ_ren₁, hne, hrel.2.1]
              have hmold : σm old = σ_orig old := by
                have hp := blockExec_preserves_not_mem_freeVars hbody hncb
                simp only [hne, ↓reduceIte] at hp
                exact hp
              refine ⟨_, BlockExec.localDecl new (e.renameVar old new) body σ_ren σ_ren' hbody',
                by simp [hne, hrel.1, hmold], by simp [hne, hold'], fun y hyold hynew ↦ ?_⟩
              simp only [hynew, ↓reduceIte]
              by_cases hyb : y ∈ body.freeVars
              · exact (hag' y hyb).symm
              · rw [blockExec_preserves_not_mem_freeVars hbody hyb,
                  blockExec_preserves_not_mem_freeVars hbody' hyb]
                simp [σ_ren₁, hynew, hrel.2.2 y hyold hynew]
            · simp only [hxold, hxnew, ↓reduceIte] at hncb
              simp only [BlockStmt.renameFree, hxold, ↓reduceIte]
              have hrel₁ := renamedState_update hne hxnew hrel hev
              simp only [hxold, ↓reduceIte] at hrel₁
              obtain ⟨σ_ren', hbody', hrel'⟩ := blockExec_renameFree_forward hne hncb hrel₁ hbody
              refine ⟨_, BlockExec.localDecl x (e.renameVar old new)
                (body.renameFree old new) σ_ren σ_ren' hbody',
                by simp [Ne.symm hxnew, Ne.symm hxold, hrel'.1],
                by simp [Ne.symm hxold, hrel'.2.1], fun y hyold hynew ↦ ?_⟩
              by_cases hyx : y = x
              · subst hyx; simp [hrel.2.2 y hyold hynew]
              · simp [hyx, hrel'.2.2 y hyold hynew]

private theorem blockExec_alphaConvert_forward (old new : String) :
    ∀ {s : BlockStmt}, new ∉ s.vars → ∀ {σ σ' : String → Int},
      BlockExec s σ σ' → BlockExec (s.alphaConvert old new) σ σ'
  | .skip, _, _, _, hex => hex
  | .assign _ _, _, _, _, hex => hex
  | .seq s₁ s₂, hnew, _, _, .seq h₁ h₂ => by
      simp only [BlockStmt.vars, List.mem_append, not_or] at hnew
      exact BlockExec.seq (blockExec_alphaConvert_forward old new hnew.1 h₁)
        (blockExec_alphaConvert_forward old new hnew.2 h₂)
  | .ifPos e s₁ s₂, hnew, _, _, hex => by
      simp only [BlockStmt.vars, List.mem_append, not_or] at hnew
      cases hex with
      | ifTrue hp h₁ =>
          exact BlockExec.ifTrue hp (blockExec_alphaConvert_forward old new hnew.1.2 h₁)
      | ifFalse hl h₂ =>
          exact BlockExec.ifFalse hl (blockExec_alphaConvert_forward old new hnew.2 h₂)
  | .localDecl x e body, hnew, σ, _, hex => by
      simp only [BlockStmt.vars, List.mem_cons, List.mem_append, not_or] at hnew
      rcases hnew with ⟨hnx, _, hne_body⟩
      cases hex with
      | localDecl _ _ _ _ σm hbody =>
          simp only [BlockStmt.alphaConvert]
          split_ifs with hxold
          · subst x
            have hne : old ≠ new := fun h ↦ hnx h.symm
            have hbody_α := blockExec_alphaConvert_forward old new hne_body hbody
            have hnc := noCapture_alphaConvert hne body hne_body
            have hrel : RenamedState σ old new
                (fun y ↦ if y = new then e.eval σ else σ y)
                (fun y ↦ if y = old then e.eval σ else σ y) :=
              ⟨by simp, by simp [hne], fun y hyold hynew ↦ by simp [hyold, hynew]⟩
            obtain ⟨σ_ren', hbody_ren, hrel'⟩ :=
              blockExec_renameFree_forward hne hnc hrel hbody_α
            have hexit :
                (fun y ↦ if y = new then σ new else σ_ren' y) =
                  (fun y ↦ if y = old then σ old else σm y) := by
              funext y
              by_cases hynew : y = new
              · rcases hynew with rfl
                have hpres := blockExec_preserves_not_mem_vars hbody hne_body
                simp only [hnx, ↓reduceIte] at hpres
                simp [hnx, hpres]
              · by_cases hyold : y = old
                · rcases hyold with rfl
                  simp [hynew, hrel'.2.1]
                · simp [hynew, hyold, hrel'.2.2 y hyold hynew]
            rw [← hexit]
            exact BlockExec.localDecl new e ((body.alphaConvert old new).renameFree old new)
              σ σ_ren' hbody_ren
          · exact BlockExec.localDecl x e (body.alphaConvert old new) σ σm
              (blockExec_alphaConvert_forward old new hne_body hbody)

/-- **Hygiene of $\alpha$-conversion under `BlockExec`** (`Section 3.2`, `barendregt1984lambda`):
renaming a scoped local variable `old` to a fresh identifier `new ∉ s.vars` preserves exact
big-step semantics, including restoration of any caller variable originally named `new` or `old`.
-/
theorem blockExec_alphaConvert (old new : String) (s : BlockStmt) (hnew : new ∉ s.vars)
    (σ σ' : String → Int) :
    BlockExec (s.alphaConvert old new) σ σ' ↔ BlockExec s σ σ' := by
  constructor
  · intro hα
    obtain ⟨σ'', horig⟩ := blockExec_total s σ
    have hα'' := blockExec_alphaConvert_forward old new hnew horig
    exact (blockExec_det hα hα'') ▸ horig
  · exact blockExec_alphaConvert_forward old new hnew

/-- Block-to-method translation descriptor (`Section 3.2`), recording the block name, read-only
`accessible` variables (translated to method parameters), mutable `assignable` variables
(translated to class fields), contract `(pre, post)`, and structured body `body`. -/
@[ext]
structure BlockTranslation where
  /-- Identifier of the block and generated block-method. -/
  name : String
  /-- Read-only accessible variables passed as input parameters. -/
  accessible : List String
  /-- Assignable variables modeled as mutable class fields. -/
  assignable : List String
  /-- Precondition over variable states. -/
  pre : Set (String → Int)
  /-- Postcondition over final variable states. -/
  post : Set (String → Int)
  /-- Structured body implementing the block. -/
  body : BlockStmt

/-- Projects caller state `σ` onto the scope of the translated block-method (`Section 3.2`):
`accessible` variables (input parameters) and `assignable` variables (mutable fields) retain
their caller values, while all out-of-scope variables are masked (`0`). -/
@[expose] def BlockTranslation.methodView (blk : BlockTranslation) (σ : String → Int) :
    String → Int :=
  fun v ↦ if v ∈ blk.accessible ∨ v ∈ blk.assignable then σ v else 0

/-- Writes back only the `assignable` variables (fields) from the block-method post-state
`σ_body` into the caller state `σ₀`, preserving all non-assignable variables (including
read-only `accessible` parameters). -/
@[expose] def BlockTranslation.writeAssignable (blk : BlockTranslation)
    (σ₀ σ_body : String → Int) : String → Int :=
  fun v ↦ if v ∈ blk.assignable then σ_body v else σ₀ v

private theorem blockTranslation_methodView_eq_of_scope (blk : BlockTranslation)
    (hscope : ∀ v ∈ blk.body.freeVars, v ∈ blk.accessible ∨ v ∈ blk.assignable)
    (σ : String → Int) :
    ∀ v ∈ blk.body.freeVars, blk.methodView σ v = σ v := by
  intro v hv
  simp [BlockTranslation.methodView, hscope v hv]

private theorem blockTranslation_agree_on_methodView (blk : BlockTranslation)
    {σ₀ σ₁ σ_m : String → Int}
    (h₀ : BlockExec blk.body σ₀ σ₁)
    (hm : BlockExec blk.body (blk.methodView σ₀) σ_m)
    (hag : ∀ y ∈ blk.body.freeVars, σ_m y = σ₁ y) :
    blk.methodView σ₁ = blk.methodView σ_m := by
  funext v
  simp only [BlockTranslation.methodView]
  split_ifs with hmem
  · by_cases hfv : v ∈ blk.body.freeVars
    · exact (hag v hfv).symm
    · rw [blockExec_preserves_not_mem_freeVars h₀ hfv,
        blockExec_preserves_not_mem_freeVars hm hfv]
      simp [BlockTranslation.methodView, hmem]
  · rfl

/-- Operational equivalence between executing `blk.body` on caller state `σ₀` and executing the
scoped block-method on `blk.methodView σ₀` followed by `blk.writeAssignable`. -/
theorem blockTranslation_exec_eq_writeAssignable (blk : BlockTranslation)
    (hscope : ∀ v ∈ blk.body.freeVars, v ∈ blk.accessible ∨ v ∈ blk.assignable)
    (hframe : ∀ σ σ', BlockExec blk.body σ σ' → ∀ v, v ∉ blk.assignable → σ' v = σ v)
    (σ₀ σ₁ : String → Int) :
    BlockExec blk.body σ₀ σ₁ ↔
      ∃ σ_m, BlockExec blk.body (blk.methodView σ₀) σ_m ∧
        σ₁ = blk.writeAssignable σ₀ σ_m := by
  constructor
  · intro h₀
    obtain ⟨σ_m, hm, hag⟩ := blockExec_agreeOnFree
      (fun y hy ↦ (blockTranslation_methodView_eq_of_scope blk hscope σ₀ y hy).symm) h₀
    refine ⟨σ_m, hm, ?_⟩
    funext v
    simp only [BlockTranslation.writeAssignable]
    by_cases hv : v ∈ blk.assignable
    · simp only [hv, ↓reduceIte]
      by_cases hfv : v ∈ blk.body.freeVars
      · exact hag v hfv
      · rw [blockExec_preserves_not_mem_freeVars h₀ hfv,
          blockExec_preserves_not_mem_freeVars hm hfv]
        simp [BlockTranslation.methodView, hv]
    · simp only [hv, ↓reduceIte]
      exact hframe σ₀ σ₁ h₀ v hv
  · rintro ⟨σ_m, hm, rfl⟩
    obtain ⟨σ₁, h₀, hag⟩ := blockExec_agreeOnFree
      (fun y hy ↦ blockTranslation_methodView_eq_of_scope blk hscope σ₀ y hy) hm
    have heq : σ₁ = blk.writeAssignable σ₀ σ_m := by
      funext v
      simp only [BlockTranslation.writeAssignable]
      by_cases hv : v ∈ blk.assignable
      · simp only [hv, ↓reduceIte]
        by_cases hfv : v ∈ blk.body.freeVars
        · exact (hag v hfv).symm
        · rw [blockExec_preserves_not_mem_freeVars h₀ hfv,
            blockExec_preserves_not_mem_freeVars hm hfv]
          simp [BlockTranslation.methodView, hv]
      · simp only [hv, ↓reduceIte]
        exact hframe σ₀ σ₁ h₀ v hv
    exact heq ▸ h₀

/-- Validity and scoping conditions for translating a `BlockTranslation` into a verified
block-method (`Section 3.2`): every free variable of `blk.body` is either `accessible` or
`assignable`, `pre` and `post` depend only on `blk.methodView`, `blk.body` satisfies
`(pre, post)` on `blk.methodView`, and `blk.body` preserves all non-assignable variables. -/
structure BlockTranslation.Valid (blk : BlockTranslation) : Prop where
  /-- Every free variable of `blk.body` is either `accessible` or `assignable`. -/
  scope : ∀ v ∈ blk.body.freeVars, v ∈ blk.accessible ∨ v ∈ blk.assignable
  /-- Precondition depends only on variables in `blk.methodView`. -/
  pre_scope : ∀ σ, blk.methodView σ ∈ blk.pre ↔ σ ∈ blk.pre
  /-- Postcondition depends only on variables in `blk.methodView`. -/
  post_scope : ∀ σ, blk.methodView σ ∈ blk.post ↔ σ ∈ blk.post
  /-- Executing `blk.body` on `blk.methodView σ` terminates and establishes `blk.post`. -/
  correct : ∀ σ, blk.methodView σ ∈ blk.pre →
    ∃ σ_m, BlockExec blk.body (blk.methodView σ) σ_m ∧ σ_m ∈ blk.post
  /-- Executing `blk.body` leaves every non-assignable variable unchanged. -/
  frame : ∀ σ σ', BlockExec blk.body σ σ' → ∀ v, v ∉ blk.assignable → σ' v = σ v

/-- Translates a verified `BlockTranslation` into a `HoareRefinement.MethodSpec (String → Int)`
(`Section 3.2`): `blk.body` is verified on the parameter/field-scoped view `blk.methodView σ`
(requiring every free variable of `blk.body` to be either `accessible` or `assignable`, and `pre`/
`post` to depend only on `methodView`), lifting to caller-store execution while framing every
non-assignable variable (including read-only `accessible` parameters). -/
@[expose] def BlockTranslation.toMethodSpec (blk : BlockTranslation) (hvalid : blk.Valid) :
    MethodSpec (String → Int) where
  pre := fun σ ↦ σ ∈ blk.pre
  post := fun σ₀ σ₁ ↦ σ₁ ∈ blk.post ∧ ∀ v, v ∉ blk.assignable → σ₁ v = σ₀ v
  exec := BlockExec blk.body
  sound := fun σ₀ hpre ↦ by
    obtain ⟨σ_m, hm, hmpost⟩ := hvalid.correct σ₀ ((hvalid.pre_scope σ₀).2 hpre)
    obtain ⟨σ₁, h₀, hag⟩ := blockExec_agreeOnFree
      (fun y hy ↦ blockTranslation_methodView_eq_of_scope blk hvalid.scope σ₀ y hy) hm
    have hview := blockTranslation_agree_on_methodView blk h₀ hm hag
    have hpost₁ : σ₁ ∈ blk.post := by
      have hmview : blk.methodView σ_m ∈ blk.post := (hvalid.post_scope σ_m).2 hmpost
      rw [← hview] at hmview
      exact (hvalid.post_scope σ₁).1 hmview
    refine ⟨⟨σ₁, h₀⟩, fun σ' h' ↦ ?_⟩
    exact ⟨(blockExec_det h₀ h') ▸ hpost₁, hvalid.frame σ₀ σ' h'⟩

/-- Read-only `accessible` variables that are not `assignable` are visible in `blk.methodView`
and preserve their pre-state values under `BlockTranslation.toMethodSpec`. -/
theorem BlockTranslation.accessible_preserved (blk : BlockTranslation) (hvalid : blk.Valid)
    {σ₀ σ₁ : String → Int} (hpost : (blk.toMethodSpec hvalid).post σ₀ σ₁)
    {v : String} (hacc : v ∈ blk.accessible) (hro : v ∉ blk.assignable) :
    blk.methodView σ₀ v = σ₀ v ∧ σ₁ v = σ₀ v :=
  ⟨by simp [BlockTranslation.methodView, hacc], hpost.2 v hro⟩

/-- **Soundness of block-to-method translation** (`Section 3.2`): calling the translated
block-method `blk.name` establishes `{P} call blk.name {Q}` if and only if `P` implies
`blk.methodView σ ∈ blk.pre` and `blk.methodView σ₁ ∈ blk.post` together with frame preservation
of all non-assignable variables implies `Q`. -/
theorem blockTranslation_call_iff (env : String → MethodSpec (String → Int))
    (blk : BlockTranslation) (hvalid : blk.Valid)
    (hm : env blk.name = blk.toMethodSpec hvalid)
    (P Q : (String → Int) → Prop) :
    HoareValid env P (.call blk.name) Q ↔
      (∀ σ, P σ → blk.methodView σ ∈ blk.pre) ∧
      (∀ σ₀ σ₁, P σ₀ → blk.methodView σ₁ ∈ blk.post →
        (∀ v, v ∉ blk.assignable → σ₁ v = σ₀ v) → Q σ₁) := by
  rw [cbc_call_iff, hm]
  simp only [BlockTranslation.toMethodSpec]
  constructor
  · rintro ⟨hpre, hpost⟩
    exact ⟨fun σ hp ↦ (hvalid.pre_scope σ).2 (hpre σ hp),
      fun σ₀ σ₁ hp hpst hfr ↦ hpost σ₀ σ₁ hp ⟨(hvalid.post_scope σ₁).1 hpst, hfr⟩⟩
  · rintro ⟨hpre, hpost⟩
    refine ⟨fun σ hp ↦ (hvalid.pre_scope σ).1 (hpre σ hp), ?_⟩
    rintro σ₀ σ₁ hp ⟨hpst, hfr⟩
    exact hpost σ₀ σ₁ hp ((hvalid.post_scope σ₁).2 hpst) hfr

/-- Structured statement body for `swapBlockTranslation`. -/
@[expose] def swapBlockBody : BlockStmt :=
  .localDecl "tmp" (.var "x")
    (.seq (.assign "x" (.var "y")) (.assign "y" (.var "tmp")))

/-- Structured statement body for `readOnlyOffsetTranslation`. -/
@[expose] def offsetBlockBody : BlockStmt :=
  .assign "x" (.add (.var "x") (.var "k"))

/-- Concrete intended-domain witness for `BlockTranslation` and $\alpha$-conversion: a parameterized
block swapping `"x"` and `"y"` from `(a, b)` to `(b, a)` via a local variable `"tmp"` whose binder
$\alpha$-converts to `"_tmp_0"` without altering any caller variable outside `["x", "y"]`. -/
@[expose] def swapBlockTranslation (a b : Int) : BlockTranslation where
  name := "SwapBlock"
  accessible := ["x", "y"]
  assignable := ["x", "y"]
  pre := {σ | σ "x" = a ∧ σ "y" = b}
  post := {σ | σ "x" = b ∧ σ "y" = a}
  body := swapBlockBody

/-- Hygienic `alphaConvert` witness for `swapBlockTranslation`: renaming local `"tmp"` to fresh
`"_tmp_0"` executes `SwapBlock` while preserving the caller's outer `"tmp"` binding `c`. -/
theorem swapBlock_alpha_preserves_caller_tmp (a b c : Int) :
    let σ₀ : String → Int := fun v ↦ if v = "x" then a else if v = "y" then b else c
    let σ₁ : String → Int := fun v ↦ if v = "x" then b else if v = "y" then a else c
    BlockExec ((swapBlockTranslation a b).body.alphaConvert "tmp" "_tmp_0") σ₀ σ₁ := by
  intro σ₀ σ₁
  have hfresh : "_tmp_0" ∉ swapBlockBody.vars := by decide
  refine (blockExec_alphaConvert "tmp" "_tmp_0" swapBlockBody hfresh σ₀ σ₁).2 ?_
  have hex : BlockExec swapBlockBody σ₀
      (fun y ↦ if y = "tmp" then σ₀ "tmp" else
        if y = "y" then (fun z ↦ if z = "tmp" then σ₀ "x" else σ₀ z) "tmp" else
          if y = "x" then (fun z ↦ if z = "tmp" then σ₀ "x" else σ₀ z) "y" else
            if y = "tmp" then σ₀ "x" else σ₀ y) :=
    BlockExec.localDecl "tmp" (.var "x")
      (.seq (.assign "x" (.var "y")) (.assign "y" (.var "tmp"))) σ₀ _
      (BlockExec.seq (BlockExec.assign "x" (.var "y") _) (BlockExec.assign "y" (.var "tmp") _))
  have hfn : (fun y ↦ if y = "tmp" then σ₀ "tmp" else
      if y = "y" then (fun z ↦ if z = "tmp" then σ₀ "x" else σ₀ z) "tmp" else
        if y = "x" then (fun z ↦ if z = "tmp" then σ₀ "x" else σ₀ z) "y" else
          if y = "tmp" then σ₀ "x" else σ₀ y) = σ₁ := by
    funext y
    by_cases hyx : y = "x"
    · subst hyx; simp [σ₀, σ₁]
    · by_cases hyy : y = "y"
      · subst hyy; simp [σ₀, σ₁]
      · by_cases hyt : y = "tmp"
        · subst hyt; simp [σ₀, σ₁]
        · simp [σ₀, σ₁, hyx, hyy, hyt]
  exact hfn ▸ hex

/-- Non-vacuous validity witness for the $\alpha$-converted `swapBlockTranslation`. -/
theorem swapBlock_valid (a b : Int) :
    ({ swapBlockTranslation a b with
      body := (swapBlockTranslation a b).body.alphaConvert "tmp" "_tmp_0" } :
      BlockTranslation).Valid where
  scope := fun v hv ↦ by
    have hsub : ∀ v ∈ (swapBlockBody.alphaConvert "tmp" "_tmp_0").freeVars,
        v ∈ (["x", "y"] : List String) ∨ v ∈ (["x", "y"] : List String) := by decide
    exact hsub v hv
  pre_scope := fun σ ↦ by simp [swapBlockTranslation, BlockTranslation.methodView]
  post_scope := fun σ ↦ by simp [swapBlockTranslation, BlockTranslation.methodView]
  correct := by
    intro σ hpre
    let blk : BlockTranslation :=
      { swapBlockTranslation a b with
        body := (swapBlockTranslation a b).body.alphaConvert "tmp" "_tmp_0" }
    change blk.methodView σ ∈ blk.pre at hpre
    change ∃ σ_m, BlockExec blk.body (blk.methodView σ) σ_m ∧ σ_m ∈ blk.post
    dsimp only [blk, swapBlockTranslation, Set.mem_ofPred_eq] at hpre ⊢
    have hfresh : "_tmp_0" ∉ swapBlockBody.vars := by decide
    refine ⟨fun y ↦ if y = "x" then b else if y = "y" then a else blk.methodView σ y, ?_,
      by simp⟩
    refine (blockExec_alphaConvert "tmp" "_tmp_0" swapBlockBody hfresh
      (blk.methodView σ) _).2 ?_
    have hex := BlockExec.localDecl "tmp" (.var "x")
      (.seq (.assign "x" (.var "y")) (.assign "y" (.var "tmp"))) (blk.methodView σ) _
      (BlockExec.seq (BlockExec.assign "x" (.var "y") _) (BlockExec.assign "y" (.var "tmp") _))
    have hfn : (fun y ↦ if y = "tmp" then blk.methodView σ "tmp" else
        if y = "y" then
          (fun z ↦ if z = "tmp" then blk.methodView σ "x" else blk.methodView σ z) "tmp"
        else if y = "x" then
          (fun z ↦ if z = "tmp" then blk.methodView σ "x" else blk.methodView σ z) "y"
        else if y = "tmp" then blk.methodView σ "x" else blk.methodView σ y) =
        fun y ↦ if y = "x" then b else if y = "y" then a else blk.methodView σ y := by
      funext y
      have hx0 : blk.methodView σ "x" = a := hpre.1
      have hy0 : blk.methodView σ "y" = b := hpre.2
      by_cases hyx : y = "x"
      · subst hyx; simp [hy0]
      · by_cases hyy : y = "y"
        · subst hyy; simp [hx0]
        · by_cases hyt : y = "tmp"
          · subst hyt; simp
          · simp [hyx, hyy, hyt]
    exact hfn ▸ hex
  frame := fun σ σ' hex v hv ↦ by
    refine blockExec_preserves_not_mem_freeVars hex ?_
    have hmem : (swapBlockBody.alphaConvert "tmp" "_tmp_0").freeVars = ["x", "x", "y", "y"] := by
      decide
    change v ∉ (swapBlockBody.alphaConvert "tmp" "_tmp_0").freeVars
    rw [hmem]
    intro hmem'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem'
    rcases hmem' with rfl | rfl | rfl | rfl <;> exact hv (by simp [swapBlockTranslation])

/-- End-to-end Hoare-validity witness for the $\alpha$-converted `swapBlockTranslation` via
`BlockTranslation.toMethodSpec`, `blockTranslation_call_iff`, and `swapBlock_valid`, preserving
caller variable `"tmp" = c`. -/
theorem swapBlock_call_valid (a b c : Int) (env : String → MethodSpec (String → Int)) :
    let blk : BlockTranslation :=
      { swapBlockTranslation a b with
        body := (swapBlockTranslation a b).body.alphaConvert "tmp" "_tmp_0" }
    env blk.name = blk.toMethodSpec (swapBlock_valid a b) →
    HoareValid env (fun σ ↦ σ "x" = a ∧ σ "y" = b ∧ σ "tmp" = c)
      (.call "SwapBlock") (fun σ ↦ σ "x" = b ∧ σ "y" = a ∧ σ "tmp" = c) := by
  intro blk hm
  change HoareValid env (fun σ ↦ σ "x" = a ∧ σ "y" = b ∧ σ "tmp" = c)
    (.call blk.name) (fun σ ↦ σ "x" = b ∧ σ "y" = a ∧ σ "tmp" = c)
  rw [blockTranslation_call_iff env blk (swapBlock_valid a b) hm]
  refine ⟨fun σ ⟨hx, hy, _⟩ ↦ ?_, fun σ₀ σ₁ ⟨_, _, htmp⟩ hpst hfr ↦ ?_⟩
  · simpa [blk, swapBlockTranslation, BlockTranslation.methodView] using ⟨hx, hy⟩
  · simp only [blk, swapBlockTranslation, BlockTranslation.methodView, List.mem_cons,
      List.not_mem_nil, or_false, or_self, Set.mem_ofPred_eq] at hpst
    exact ⟨by simpa using hpst.1, by simpa using hpst.2,
      (hfr "tmp" (by simp [blk, swapBlockTranslation])).trans htmp⟩

/-- Non-vacuous witness separating `accessible` (read-only parameter `"k"`) from `assignable`
(mutable field `"x"`): increments `"x"` by `"k"` while preserving `"k"` (`LMCS.tex:535-536`). -/
@[expose] def readOnlyOffsetTranslation (x₀ k₀ : Int) : BlockTranslation where
  name := "OffsetBlock"
  accessible := ["k"]
  assignable := ["x"]
  pre := {σ | σ "x" = x₀ ∧ σ "k" = k₀}
  post := {σ | σ "x" = x₀ + k₀ ∧ σ "k" = k₀}
  body := offsetBlockBody

/-- Non-vacuous validity witness for `readOnlyOffsetTranslation`. -/
theorem readOnlyOffset_valid (x₀ k₀ : Int) :
    (readOnlyOffsetTranslation x₀ k₀).Valid where
  scope := fun v hv ↦ by
    have hsub : ∀ v ∈ offsetBlockBody.freeVars,
        v ∈ (["k"] : List String) ∨ v ∈ (["x"] : List String) := by decide
    exact hsub v hv
  pre_scope := fun σ ↦ by simp [readOnlyOffsetTranslation, BlockTranslation.methodView]
  post_scope := fun σ ↦ by simp [readOnlyOffsetTranslation, BlockTranslation.methodView]
  correct := by
    rintro σ ⟨hx, hk⟩
    let blk := readOnlyOffsetTranslation x₀ k₀
    change ∃ σ_m, BlockExec blk.body (blk.methodView σ) σ_m ∧ σ_m ∈ blk.post
    refine ⟨_, BlockExec.assign "x" (.add (.var "x") (.var "k")) (blk.methodView σ), ?_⟩
    change (if "x" = "x" then blk.methodView σ "x" + blk.methodView σ "k" else _) = x₀ + k₀ ∧
      (if "k" = "x" then _ else blk.methodView σ "k") = k₀
    simp only [↓reduceIte, show ("k" = "x") = False by decide]
    exact ⟨by rw [hx, hk], hk⟩
  frame := fun σ σ' hex v hv ↦ by
    cases hex
    have hvx : v ≠ "x" := fun h ↦ hv (h ▸ by simp [readOnlyOffsetTranslation])
    simp [hvx]

/-- Calling `readOnlyOffsetTranslation` updates assignable `"x"` while preserving read-only
accessible `"k"`. -/
theorem readOnlyOffset_call_valid (x₀ k₀ : Int) (env : String → MethodSpec (String → Int)) :
    let blk := readOnlyOffsetTranslation x₀ k₀
    env blk.name = blk.toMethodSpec (readOnlyOffset_valid x₀ k₀) →
    HoareValid env (fun σ ↦ σ "x" = x₀ ∧ σ "k" = k₀)
      (.call "OffsetBlock") (fun σ ↦ σ "x" = x₀ + k₀ ∧ σ "k" = k₀) := by
  intro blk hm
  change HoareValid env (fun σ ↦ σ "x" = x₀ ∧ σ "k" = k₀)
    (.call blk.name) (fun σ ↦ σ "x" = x₀ + k₀ ∧ σ "k" = k₀)
  rw [blockTranslation_call_iff env blk (readOnlyOffset_valid x₀ k₀) hm]
  refine ⟨fun σ h ↦ ((readOnlyOffset_valid x₀ k₀).pre_scope σ).2 h,
    fun σ₀ σ₁ ⟨_, hk⟩ hpst hfr ↦ ?_⟩
  have hpost := ((readOnlyOffset_valid x₀ k₀).post_scope σ₁).1 hpst
  exact ⟨hpost.1, (hfr "k" (by simp [blk, readOnlyOffsetTranslation])).trans hk⟩

end BlockTranslationAndAlphaRenaming

end Papers.arxiv_2211_15261
