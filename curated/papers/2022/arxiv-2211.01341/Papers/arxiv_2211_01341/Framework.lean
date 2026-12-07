module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios V. Pitsiladis, Petros S.
   Stefaneas, "A logical framework to model software development by multiple agents following a
   common specification", arXiv:2211.01341, https://arxiv.org/abs/2211.01341, DOI:
   https://doi.org/10.1093/logcom/exad030. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Logics.Kleene.Basic
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Data.List.OfFn
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Core Logical Framework for Multi-Agent Software Development

This module formalizes the foundational definitions and remarks of Section 3 of
Georgios V. Pitsiladis and Petros S. Stefaneas, *A logical framework to model software
development by multiple agents following a common specification* (`arXiv:2211.01341`,
`main.tex`).

## Main definitions

* `Papers.arxiv_2211_01341.TrueInLimit`: predicate holding eventually (`Filter.atTop`) on `ℕ`
  (`main.tex:169-174`).
* `Papers.arxiv_2211_01341.SemanticalFramework`: program semantics into a preordered carrier with
  minimum element `⊥` mapping the empty string `[]` to `⊥` (`main.tex:192-194`).
* `Papers.arxiv_2211_01341.TruthAssignment`: three-valued truth assignment into
  `Cslib.Logic.Kleene.Value` sending the empty string `[]` to `.unknown` (`main.tex:205`).
* `Papers.arxiv_2211_01341.PossibleWorld`, `Papers.arxiv_2211_01341.Specification`, and
  `Papers.arxiv_2211_01341.ProgramGenerator` (`main.tex:217-244`).
* Interaction projections (`evidenceHistory`, `generatorOutput`, `prog`, `hyp`, `act`,
  `worldResponse`, `framework`, `truth`, `evidence`) (`main.tex:248-263`).
* `lang`, `LocalEntails`, `GlobalEntails`, `trueHyps`, `theory`, `localPrograms`, and
  `validPrograms` (`main.tex:293-321`).

## Main results

* `trueInLimit_and_iff`: conjunction preserves truth in the limit (`main.tex:176-178`).
* `validPrograms_subset_localPrograms` and `empty_notMem_validPrograms`: globally valid programs
  are locally meaningful and exclude the empty program (`main.tex:324-326`).
-/

public section

namespace Papers.arxiv_2211_01341

universe u v w r

/-! ### Limit Predicates (`main.tex:169-178`) -/

/-- A predicate `P : ℕ → Prop` holds *in the limit* (`lim_{n → ∞} P n`) iff there exists `n : ℕ`
such that `P m` holds for all `m ≥ n` (`main.tex:169-174`). -/
public abbrev TrueInLimit (P : ℕ → Prop) : Prop :=
  ∀ᶠ n in Filter.atTop, P n

/-- Explicit quantifier characterization of `TrueInLimit` (`main.tex:172`). -/
public theorem trueInLimit_iff {P : ℕ → Prop} :
    TrueInLimit P ↔ ∃ n : ℕ, ∀ m : ℕ, n ≤ m → P m :=
  Filter.eventually_atTop

/-- Remark (`main.tex:176-178`): `P_n ∧ Q_n` holds in the limit iff both `P_n` and `Q_n` hold
in the limit. -/
public theorem trueInLimit_and_iff {P Q : ℕ → Prop} :
    TrueInLimit (fun n ↦ P n ∧ Q n) ↔ TrueInLimit P ∧ TrueInLimit Q :=
  Filter.eventually_and

/-! ### Semantical Frameworks (`main.tex:185-197`) -/

/-- A *semantical framework* (`main.tex:192-194`) over a set of programs `P ⊆ List α` containing
the empty program `[]`: a carrier `Carrier` equipped with a simulation preorder (`Preorder`) and
minimum element `⊥` (`OrderBot`), together with a semantics map `interp : P → Carrier` sending
the empty program `[]` to `⊥`. -/
public structure SemanticalFramework {α : Type u} (P : Set (List α)) (hP : [] ∈ P) :
    Type (max u (v + 1)) where
  /-- Set `I` of semantical objects. -/
  Carrier : Type v
  /-- Simulation preorder `≼_sim` on `Carrier`. -/
  preorder : Preorder Carrier
  /-- Minimum element `⊥` representing invalid programs. -/
  orderBot : @OrderBot Carrier preorder.toLE
  /-- Semantics map `‖·‖ : P → I`. -/
  interp : P → Carrier
  /-- The empty program `e` is mapped to `⊥`. -/
  interp_empty : interp ⟨[], hP⟩ = @Bot.bot Carrier orderBot.toBot

attribute [instance] SemanticalFramework.preorder SemanticalFramework.orderBot

namespace SemanticalFramework

variable {α : Type u} {P : Set (List α)} {hP : [] ∈ P}

/-- Program-level simulation relation `p₁ ≼_sim p₂` iff `‖p₁‖ ≼_sim ‖p₂‖` (`main.tex:195-197`). -/
public def Simulates (F : SemanticalFramework.{u, v} P hP) (p₁ p₂ : P) : Prop :=
  F.interp p₁ ≤ F.interp p₂

/-- Bisimilarity on semantical objects: `x ≈_sim y` iff `x ≼_sim y ∧ y ≼_sim x`
(`main.tex:196-197`). -/
public def Bisimilar (F : SemanticalFramework.{u, v} P hP) (x y : F.Carrier) : Prop :=
  AntisymmRel (· ≤ ·) x y

/-- Bisimilarity extended to programs (`main.tex:196-197`). -/
public def ProgBisimilar (F : SemanticalFramework.{u, v} P hP) (p₁ p₂ : P) : Prop :=
  F.Simulates p₁ p₂ ∧ F.Simulates p₂ p₁

/-- Characterization of `Simulates` via the underlying preorder on `Carrier`. -/
public theorem simulates_iff (F : SemanticalFramework.{u, v} P hP) (p₁ p₂ : P) :
    F.Simulates p₁ p₂ ↔ F.interp p₁ ≤ F.interp p₂ :=
  by rfl

/-- Characterization of `Bisimilar` as mutual simulation in `Carrier`. -/
public theorem bisimilar_iff (F : SemanticalFramework.{u, v} P hP) (x y : F.Carrier) :
    F.Bisimilar x y ↔ x ≤ y ∧ y ≤ x :=
  by rfl

/-- Characterization of `ProgBisimilar` via `Bisimilar` on interpretations. -/
public theorem progBisimilar_iff (F : SemanticalFramework.{u, v} P hP) (p₁ p₂ : P) :
    F.ProgBisimilar p₁ p₂ ↔ F.Bisimilar (F.interp p₁) (F.interp p₂) :=
  by rfl

/-- Reflexivity of program simulation. -/
public theorem simulates_refl (F : SemanticalFramework.{u, v} P hP) (p : P) :
    F.Simulates p p :=
  le_refl (F.interp p)

/-- Transitivity of program simulation. -/
public theorem simulates_trans (F : SemanticalFramework.{u, v} P hP) {p₁ p₂ p₃ : P}
    (h₁₂ : F.Simulates p₁ p₂) (h₂₃ : F.Simulates p₂ p₃) : F.Simulates p₁ p₃ := by
  change F.interp p₁ ≤ F.interp p₃
  exact le_trans h₁₂ h₂₃

/-- The empty program is simulated by every program (`⊥` is minimum and `‖[]‖ = ⊥`). -/
public theorem empty_simulates (F : SemanticalFramework.{u, v} P hP) (p : P) :
    F.Simulates ⟨[], hP⟩ p := by
  change F.interp ⟨[], hP⟩ ≤ F.interp p
  rw [F.interp_empty]
  exact bot_le

/-- Reflexivity of `Bisimilar`. -/
public theorem bisimilar_refl (F : SemanticalFramework.{u, v} P hP) (x : F.Carrier) :
    F.Bisimilar x x :=
  ⟨le_refl x, le_refl x⟩

/-- Symmetry of `Bisimilar`. -/
public theorem bisimilar_symm (F : SemanticalFramework.{u, v} P hP) {x y : F.Carrier}
    (h : F.Bisimilar x y) : F.Bisimilar y x :=
  ⟨h.2, h.1⟩

/-- Transitivity of `Bisimilar`. -/
public theorem bisimilar_trans (F : SemanticalFramework.{u, v} P hP) {x y z : F.Carrier}
    (hxy : F.Bisimilar x y) (hyz : F.Bisimilar y z) : F.Bisimilar x z :=
  ⟨le_trans hxy.1 hyz.1, le_trans hyz.2 hxy.2⟩

/-- Reflexivity of `ProgBisimilar`. -/
public theorem progBisimilar_refl (F : SemanticalFramework.{u, v} P hP) (p : P) :
    F.ProgBisimilar p p :=
  ⟨F.simulates_refl p, F.simulates_refl p⟩

/-- Symmetry of `ProgBisimilar`. -/
public theorem progBisimilar_symm (F : SemanticalFramework.{u, v} P hP) {p₁ p₂ : P}
    (h : F.ProgBisimilar p₁ p₂) : F.ProgBisimilar p₂ p₁ :=
  ⟨h.2, h.1⟩

/-- Transitivity of `ProgBisimilar`. -/
public theorem progBisimilar_trans (F : SemanticalFramework.{u, v} P hP) {p₁ p₂ p₃ : P}
    (h₁₂ : F.ProgBisimilar p₁ p₂) (h₂₃ : F.ProgBisimilar p₂ p₃) : F.ProgBisimilar p₁ p₃ :=
  ⟨F.simulates_trans h₁₂.1 h₂₃.1, F.simulates_trans h₂₃.2 h₁₂.2⟩

end SemanticalFramework

/-! ### Three-Valued Truth Assignments (`main.tex:203-205`) -/

/-- A *truth assignment* (`main.tex:205`) over hypotheses `H ⊆ List α` containing `[]`:
a function `H → Cslib.Logic.Kleene.Value` (`true`, `false`, `unknown` for `t`, `f`, `?`)
mapping the empty string `[]` to `.unknown`. -/
@[ext]
public structure TruthAssignment {α : Type u} (H : Set (List α)) (hH : [] ∈ H) : Type u where
  /-- Valuation assigning each hypothesis a three-valued truth value. -/
  toFun : H → Cslib.Logic.Kleene.Value
  /-- The empty string is assigned the meaningless truth value `.unknown` (`?`). -/
  map_empty : toFun ⟨[], hH⟩ = .unknown

namespace TruthAssignment

variable {α : Type u} {H : Set (List α)} {hH : [] ∈ H}

public instance instFunLike : FunLike (TruthAssignment H hH) H Cslib.Logic.Kleene.Value where
  coe u := u.toFun
  coe_injective u₁ u₂ h := by
    cases u₁
    cases u₂
    congr

@[simp]
public theorem coe_mk (f : H → Cslib.Logic.Kleene.Value) (hf : f ⟨[], hH⟩ = .unknown) (s : H) :
    (TruthAssignment.mk f hf : TruthAssignment H hH) s = f s :=
  rfl

@[simp]
public theorem apply_empty (u : TruthAssignment H hH) : u ⟨[], hH⟩ = .unknown :=
  u.map_empty

end TruthAssignment

/-! ### Possible Worlds, Specifications, and Program Generators (`main.tex:209-263`) -/

/-- A *possible world* (`main.tex:217-219`): a function `P × H × A × ℕ → 𝒫 × 𝒰 × E`. -/
public abbrev PossibleWorld {α : Type u} (P H : Set (List α)) (hP : [] ∈ P) (hH : [] ∈ H)
    (A : Type w) (E : Type r) : Type (max u w r (v + 1)) :=
  P × H × A × ℕ → SemanticalFramework.{u, v} P hP × TruthAssignment H hH × E

/-- A *specification* (`main.tex:230-232`): a set of possible worlds. -/
public abbrev Specification {α : Type u} (P H : Set (List α)) (hP : [] ∈ P) (hH : [] ∈ H)
    (A : Type w) (E : Type r) : Type (max u w r (v + 1)) :=
  Set (PossibleWorld.{u, v, w, r} P H hP hH A E)

/-- A *program generator* (`main.tex:242-244`): a function `E^{ω*} → P × H × A` from finite
sequences of evidence (`List E`, with `[]` representing `∅`) to program–hypothesis–action
triples. -/
public abbrev ProgramGenerator {α : Type u} (P H : Set (List α)) (A : Type w) (E : Type r) :
    Type (max u w r) :=
  List E → P × H × A

section Interaction

variable {α : Type u} {P H : Set (List α)} {hP : [] ∈ P} {hH : [] ∈ H}
  {A : Type w} {E : Type r}

/-- The finite sequence of evidence observed by generator `δ` in world `w` prior to stage `n`:
`[]` at `n = 0`, and `[e^{w,δ}_0, …, e^{w,δ}_{n-1}]` at stage `n` (`main.tex:259-263`). -/
public def evidenceHistory (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) : ℕ → List E
  | 0 => []
  | n + 1 =>
    let hist := evidenceHistory w δ n
    let out := δ hist
    hist ++ [(w (out.1, out.2.1, out.2.2, n)).2.2]

/-- The triple `(p^{w,δ}_n, h^{w,δ}_n, a^{w,δ}_n)` produced by `δ` at stage `n`
(`main.tex:260, 262`). -/
public def generatorOutput (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) : P × H × A :=
  δ (evidenceHistory w δ n)

/-- The program `p^{w,δ}_n` produced by `δ` in world `w` at stage `n`. -/
public def prog (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) : P :=
  (generatorOutput w δ n).1

/-- The hypothesis `h^{w,δ}_n` produced by `δ` in world `w` at stage `n`. -/
public def hyp (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) : H :=
  (generatorOutput w δ n).2.1

/-- The action `a^{w,δ}_n` performed by `δ` in world `w` at stage `n`. -/
public def act (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) : A :=
  (generatorOutput w δ n).2.2

/-- The response `w(p^{w,δ}_n, h^{w,δ}_n, a^{w,δ}_n, n)` of world `w` at stage `n`
(`main.tex:261`). -/
public def worldResponse (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) :
    SemanticalFramework.{u, v} P hP × TruthAssignment H hH × E :=
  w (prog w δ n, hyp w δ n, act w δ n, n)

/-- The semantical framework `(I^{w,δ}_n, ⊥^{w,δ}_n, ‖·‖^{w,δ}_n, ≼^{w,δ,n}_sim)` returned by
world `w` at stage `n`. -/
public def framework (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) : SemanticalFramework.{u, v} P hP :=
  (worldResponse w δ n).1

/-- The truth assignment `u^{w,δ}_n` returned by world `w` at stage `n`. -/
public def truth (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) : TruthAssignment H hH :=
  (worldResponse w δ n).2.1

/-- The evidence `e^{w,δ}_n` returned by world `w` at stage `n`. -/
public def evidence (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) : E :=
  (worldResponse w δ n).2.2

@[simp]
public theorem evidenceHistory_zero (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) :
    evidenceHistory w δ 0 = [] := by
  rfl

@[simp]
public theorem evidenceHistory_succ (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) :
    evidenceHistory w δ (n + 1) = evidenceHistory w δ n ++ [evidence w δ n] := by
  rfl

/-- Base step of the interaction recursion (`main.tex:260`): `(p_0, h_0, a_0) = δ(∅)`. -/
@[simp]
public theorem generatorOutput_zero (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) :
    generatorOutput w δ 0 = δ [] := by
  rfl

/-- The evidence history prior to stage `n` has length `n`. -/
@[simp]
public theorem evidenceHistory_length (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) :
    (evidenceHistory w δ n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [evidenceHistory_succ, ih]

/-- For `m < n`, entry `m` of `evidenceHistory w δ n` is `evidence w δ m`. -/
public theorem evidenceHistory_getElem (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) {m n : ℕ} (hmn : m < n) :
    (evidenceHistory w δ n)[m]'(by simp [hmn]) = evidence w δ m := by
  induction n with
  | zero => exact absurd hmn (Nat.not_lt_zero m)
  | succ n ih =>
    simp only [evidenceHistory_succ]
    by_cases h : m < n
    · rw [List.getElem_append_left (by simp [h])]
      exact ih h
    · have hmeq : m = n := Nat.le_antisymm (Nat.lt_succ_iff.mp hmn) (Nat.le_of_not_lt h)
      subst hmeq
      rw [List.getElem_append_right (by simp)]
      simp

/-- The evidence history equals the finite list `(e^{w,δ}_m)_{m < n}`. -/
public theorem evidenceHistory_eq_ofFn (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) :
    evidenceHistory w δ n = List.ofFn (fun m : Fin n ↦ evidence w δ m) := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn]
    exact evidenceHistory_getElem w δ (by simpa using hi₁)

/-- Inductive step of the interaction recursion (`main.tex:262`):
`(p_{n+1}, h_{n+1}, a_{n+1}) = δ((e_m)_{m ≤ n})`. -/
public theorem generatorOutput_succ (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) :
    generatorOutput w δ (n + 1) = δ (List.ofFn (fun m : Fin (n + 1) ↦ evidence w δ m)) := by
  rw [generatorOutput, evidenceHistory_eq_ofFn]

/-- World response identity (`main.tex:261`). -/
public theorem worldResponse_eq (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) :
    worldResponse w δ n = w (prog w δ n, hyp w δ n, act w δ n, n) := by
  rfl

/-- Projection equation for `generatorOutput`. -/
public theorem generatorOutput_eq (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) :
    generatorOutput w δ n = δ (evidenceHistory w δ n) := by
  rfl

/-- Projection equation for `prog`. -/
public theorem prog_eq (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) :
    prog w δ n = (generatorOutput w δ n).1 := by
  rfl

/-- Projection equation for `hyp`. -/
public theorem hyp_eq (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) :
    hyp w δ n = (generatorOutput w δ n).2.1 := by
  rfl

/-- Projection equation for `act`. -/
public theorem act_eq (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) :
    act w δ n = (generatorOutput w δ n).2.2 := by
  rfl

/-- Projection equation for `framework`. -/
public theorem framework_eq (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) :
    framework w δ n = (worldResponse w δ n).1 := by
  rfl

/-- Projection equation for `truth`. -/
public theorem truth_eq (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) :
    truth w δ n = (worldResponse w δ n).2.1 := by
  rfl

/-- Projection equation for `evidence`. -/
public theorem evidence_eq (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) :
    evidence w δ n = (worldResponse w δ n).2.2 := by
  rfl

/-! ### Languages, Entailment, Theories, and Program Sets (`main.tex:293-326`) -/

/-- Logical language `L^{w,δ}_n = {s ∈ H | u^{w,δ}_n(s) ≠ ?}` (`main.tex:295`). -/
public def lang (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) : Set (List α) :=
  {s : List α | ∃ hs : s ∈ H, truth w δ n ⟨s, hs⟩ ≠ .unknown}

/-- Set of hypotheses marked true at stage `n` in world `w`: `{s ∈ H | u^{w,δ}_n(s) = t}`. -/
public def trueHyps (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) : Set (List α) :=
  {s : List α | ∃ hs : s ∈ H, truth w δ n ⟨s, hs⟩ = .true}

/-- Local semantic entailment `{w}, r ⊨^δ_n s` (`main.tex:303`):
`u^{w,δ}_n(r) = t → u^{w,δ}_n(s) = t`. -/
public def LocalEntails (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) (r s : H) : Prop :=
  truth w δ n r = .true → truth w δ n s = .true

/-- Global semantic entailment `K, r ⊨^δ_n s` (`main.tex:304`):
`∀ w ∈ K, {w}, r ⊨^δ_n s`. -/
public def GlobalEntails (K : Specification.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) (r s : H) : Prop :=
  ∀ w ∈ K, LocalEntails w δ n r s

/-- Logical theory `T^{w,δ,K}_n = {s ∈ H | K, h^{w,δ}_n ⊨^δ_n s}` (`main.tex:310`). -/
public def theory (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (K : Specification.{u, v, w, r} P H hP hH A E)
    (n : ℕ) : Set (List α) :=
  {s : List α | ∃ hs : s ∈ H, GlobalEntails K δ n (hyp w δ n) ⟨s, hs⟩}

/-- Locally meaningful programs `P^{w,δ}_n = {e, p^{w,δ}_n} ∪ {p ∈ P | ⊥^{w,δ}_n ≠ ‖p‖^{w,δ}_n}`
(`main.tex:316`). -/
public def localPrograms (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) : Set (List α) :=
  {[], (prog w δ n : List α)} ∪
    {p : List α | ∃ hp : p ∈ P,
      (⊥ : (framework w δ n).Carrier) ≠ (framework w δ n).interp ⟨p, hp⟩}

/-- Globally valid programs `V^{K,δ}_n = {p ∈ P | ∀ w ∈ K, ⊥^{w,δ}_n ≠ ‖p‖^{w,δ}_n}`
(`main.tex:320`). -/
public def validPrograms (K : Specification.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) : Set (List α) :=
  {p : List α | ∃ hp : p ∈ P,
    ∀ w ∈ K, (⊥ : (framework w δ n).Carrier) ≠ (framework w δ n).interp ⟨p, hp⟩}

/-- Membership characterization for `lang`. -/
public theorem mem_lang_iff (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) {s : List α} :
    s ∈ lang w δ n ↔ ∃ hs : s ∈ H, truth w δ n ⟨s, hs⟩ ≠ .unknown :=
  Iff.rfl

/-- Membership characterization for `trueHyps`. -/
public theorem mem_trueHyps_iff (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) {s : List α} :
    s ∈ trueHyps w δ n ↔ ∃ hs : s ∈ H, truth w δ n ⟨s, hs⟩ = .true :=
  Iff.rfl

/-- Characterization of `LocalEntails`. -/
public theorem localEntails_iff (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) {r s : H} :
    LocalEntails w δ n r s ↔ (truth w δ n r = .true → truth w δ n s = .true) :=
  Iff.rfl

/-- Characterization of `GlobalEntails`. -/
public theorem globalEntails_iff (K : Specification.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) {r s : H} :
    GlobalEntails K δ n r s ↔ ∀ w ∈ K, LocalEntails w δ n r s :=
  Iff.rfl

/-- Membership characterization for `theory`. -/
public theorem mem_theory_iff (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (K : Specification.{u, v, w, r} P H hP hH A E)
    (n : ℕ) {s : List α} :
    s ∈ theory w δ K n ↔ ∃ hs : s ∈ H, GlobalEntails K δ n (hyp w δ n) ⟨s, hs⟩ :=
  Iff.rfl

/-- Membership characterization for `localPrograms`. -/
public theorem mem_localPrograms_iff (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) {p : List α} :
    p ∈ localPrograms w δ n ↔
      p = [] ∨ p = (prog w δ n : List α) ∨
        ∃ hp : p ∈ P, (⊥ : (framework w δ n).Carrier) ≠ (framework w δ n).interp ⟨p, hp⟩ := by
  simp only [localPrograms, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, or_assoc]

/-- Membership characterization for `validPrograms`. -/
public theorem mem_validPrograms_iff (K : Specification.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) {p : List α} :
    p ∈ validPrograms K δ n ↔
      ∃ hp : p ∈ P,
        ∀ w ∈ K, (⊥ : (framework w δ n).Carrier) ≠ (framework w δ n).interp ⟨p, hp⟩ :=
  Iff.rfl

/-- Every sentence in `lang w δ n` lies in `H`. -/
public theorem lang_subset (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) :
    lang w δ n ⊆ H :=
  fun _ ⟨hs, _⟩ ↦ hs

/-- Every true hypothesis belongs to `lang w δ n`. -/
public theorem trueHyps_subset_lang (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) :
    trueHyps w δ n ⊆ lang w δ n := by
  intro s ⟨hs, ht⟩
  exact ⟨hs, by rw [ht]; decide⟩

/-- Every sentence in `theory w δ K n` lies in `H`. -/
public theorem theory_subset (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (K : Specification.{u, v, w, r} P H hP hH A E)
    (n : ℕ) :
    theory w δ K n ⊆ H :=
  fun _ ⟨hs, _⟩ ↦ hs

/-- The current hypothesis always belongs to its own theory (`h^{w,δ}_n ∈ T^{w,δ,K}_n`). -/
public theorem hyp_mem_theory (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (K : Specification.{u, v, w, r} P H hP hH A E)
    (n : ℕ) :
    (hyp w δ n : List α) ∈ theory w δ K n :=
  ⟨(hyp w δ n).2, fun _ _ h ↦ h⟩

/-- The empty string is never in `lang w δ n` (since `u^{w,δ}_n(e) = ?`). -/
public theorem empty_notMem_lang (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) :
    [] ∉ lang w δ n := by
  rintro ⟨_, hne⟩
  exact hne (truth w δ n).apply_empty

/-- The empty string always belongs to `localPrograms w δ n`. -/
public theorem empty_mem_localPrograms (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) :
    [] ∈ localPrograms w δ n :=
  Or.inl (Or.inl rfl)

/-- The current program `p^{w,δ}_n` always belongs to `localPrograms w δ n`. -/
public theorem prog_mem_localPrograms (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) :
    (prog w δ n : List α) ∈ localPrograms w δ n :=
  Or.inl (Or.inr rfl)

/-- Every program in `localPrograms w δ n` lies in `P`. -/
public theorem localPrograms_subset (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) :
    localPrograms w δ n ⊆ P := by
  intro p hp
  rcases hp with (rfl | rfl) | ⟨hpP, _⟩
  · exact hP
  · exact (prog w δ n).2
  · exact hpP

/-- Every globally valid program lies in `P`. -/
public theorem validPrograms_subset (K : Specification.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) :
    validPrograms K δ n ⊆ P :=
  fun _ ⟨hp, _⟩ ↦ hp

/-- Remark (`main.tex:324-326`, part 1): for any `w ∈ K`, `V^{K,δ}_n ⊆ P^{w,δ}_n`. -/
public theorem validPrograms_subset_localPrograms {K : Specification.{u, v, w, r} P H hP hH A E}
    {w : PossibleWorld.{u, v, w, r} P H hP hH A E} (hw : w ∈ K)
    (δ : ProgramGenerator P H A E) (n : ℕ) :
    validPrograms K δ n ⊆ localPrograms w δ n := by
  intro p ⟨hpP, hvalid⟩
  exact Or.inr ⟨hpP, hvalid w hw⟩

/-- Remark (`main.tex:324-326`, part 2): for any nonempty specification `K`,
`e ∉ V^{K,δ}_n`. -/
public theorem empty_notMem_validPrograms {K : Specification.{u, v, w, r} P H hP hH A E}
    (hK : K.Nonempty) (δ : ProgramGenerator P H A E) (n : ℕ) :
    [] ∉ validPrograms K δ n := by
  rcases hK with ⟨w, hw⟩
  rintro ⟨_, hvalid⟩
  exact hvalid w hw (framework w δ n).interp_empty.symm

/-- The domain `P^{w,δ}_n ∪ L^{w,δ}_n` of a translation function is contained in `P ∪ H`. -/
public theorem localPrograms_union_lang_subset (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) :
    localPrograms w δ n ∪ lang w δ n ⊆ P ∪ H :=
  Set.union_subset_union (localPrograms_subset w δ n) (lang_subset w δ n)

/-- If `P ∩ H ⊆ {[]}`, then `localPrograms w δ n` and `lang w δ n` are disjoint. -/
public theorem disjoint_localPrograms_lang_of_inter_subset_empty
    (hPH : ∀ x, x ∈ P → x ∈ H → x = [])
    (w : PossibleWorld.{u, v, w, r} P H hP hH A E)
    (δ : ProgramGenerator P H A E) (n : ℕ) :
    Disjoint (localPrograms w δ n) (lang w δ n) := by
  rw [Set.disjoint_left]
  intro x hxP hxL
  have hxeq : x = [] := hPH x (localPrograms_subset w δ n hxP) (lang_subset w δ n hxL)
  subst hxeq
  exact empty_notMem_lang w δ n hxL

end Interaction

end Papers.arxiv_2211_01341
