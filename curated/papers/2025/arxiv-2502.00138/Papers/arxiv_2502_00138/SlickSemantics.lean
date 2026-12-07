module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher A. Esterhuyse, Tim Müller, L.
   Thomas van Binsbergen, "JustAct: A Framework for Auditable Multi-Agent Systems Regulated by
   Inter-Organisational Policies", arXiv:2502.00138v5, https://arxiv.org/abs/2502.00138v5, DOI:
   https://doi.org/10.46298/lmcs-22(3:9)2026. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00138.Defs

/-!
# Slick Policy Semantics, Alternating-Fixpoint Evaluation, and Benchmark Policies

This module formalizes the declarative rule-application semantics and an executable bounded
alternating-fixpoint interpreter for the Slick policy language of the JustAct framework, together
with formal verifications of all illustrative benchmark policies from `arXiv:2502.00138v5`, under
standard Lean axioms.

The development proceeds in three parts:

1. **Syntactic constructors, ground substitution, and declarative conditions**: ergonomic atom and
   safe-rule builders (`litAtom`, `varAtom`, `mkSafeRule`, `groundSafeRule`), recursive variable
   substitution on rose-tree atoms (`Atom.subst`), and three-valued declarative condition and rule
   satisfaction (`Cond.Holds`, `Rule.Applicable`) with monotonicity in positive assumptions and
   antitonicity in negative assumptions.
2. **Executable pattern matching and bounded Van Gelder alternating fixpoint**: rose-tree pattern
   matching (`Atom.matchFact`, `matchPosAntecedents`), syntactic range restriction (`Rule.bodyVars`,
   `Rule.vars`, `Rule.isRangeRestricted`), single-step positive consequence (`evalSignCond`,
   `fireRule`, `posStep`), bounded positive fixpoint (`gammaBounded`), and the bounded Van Gelder
   alternating-fixpoint evaluator (`wfsEval`), together with fixpoint stabilization of valid
   policies (`wfsEval_fixpoint_of_slickValid`).
3. **Benchmark policy verifications**: exact truth sets and validity or invalidity proofs under
   `wfsEval 10` for all five illustrative policies (`egPolicy1` through `egPolicy5`), non-stratified
   cyclic negation (`cyclicNegPolicy`: `a. c if not c.`), and unbounded non-termination overflow
   (`infiniteChainPolicy`: `f X if X. x.`) for every inference bound `b : ℕ`.

## Main declarations

* `Papers.arxiv_2502_00138.Atom.subst`: ground variable substitution turning an `Atom` into a
  `Fact`.
* `Papers.arxiv_2502_00138.Cond.Holds` and `Papers.arxiv_2502_00138.Rule.Applicable`:
  declarative satisfaction of signed Slick conditions and rule bodies relative to positive and
  negative fact sets, with monotonicity (`Cond.Holds.mono_pos`) and antitonicity
  (`Cond.Holds.anti_neg`).
* `Papers.arxiv_2502_00138.Atom.matchFact` and `Papers.arxiv_2502_00138.matchPosAntecedents`:
  computable pattern matching of positive body atoms against ground facts.
* `Papers.arxiv_2502_00138.Rule.isRangeRestricted`: Boolean range-restriction check ensuring
  every head and body variable is bound by a positive truth-check antecedent.
* `Papers.arxiv_2502_00138.posStep`, `Papers.arxiv_2502_00138.gammaBounded`, and
  `Papers.arxiv_2502_00138.wfsEval`: single-step positive consequence, bounded positive fixpoint,
  and bounded Van Gelder alternating-fixpoint evaluator returning `[errorFact]` on overflow.
* `Papers.arxiv_2502_00138.wfsEval_fixpoint_of_slickValid`: every valid policy under `wfsEval`
  consists of range-restricted rules and stabilizes at an exact alternating fixpoint.
* `Papers.arxiv_2502_00138.egPolicy1`, `Papers.arxiv_2502_00138.egPolicy2`,
  `Papers.arxiv_2502_00138.egPolicy3`, `Papers.arxiv_2502_00138.egPolicy4`,
  `Papers.arxiv_2502_00138.egPolicy5`, `Papers.arxiv_2502_00138.cyclicNegPolicy`, and
  `Papers.arxiv_2502_00138.infiniteChainPolicy`: benchmark Slick policies and their verified
  truth and validity characterizations.

## Source correspondence

* Illustrative Slick policies, truth relation samples, and conditional validity: Section 3.3
  (Example 3.1) of `arXiv:2502.00138v5`.
* Slick syntax, declarative rule application, Van Gelder alternating-fixpoint well-founded
  semantics, cyclic negation, bounded termination overflow, and policy validity: Sections 4.3–4.6
  (Parameter 4.10, Definitions 4.11–4.12) of `arXiv:2502.00138v5`.
-/

public section

namespace Papers.arxiv_2502_00138

/-! ### Smart Constructors for Slick Syntax -/

/-- Builds a Slick leaf atom carrying string literal `s`. -/
@[expose] def litAtom (s : String) : Atom := .leaf (.lit s)

/-- Explicit rose-tree leaf equation for `litAtom`. -/
@[simp] theorem litAtom_eq (s : String) : litAtom s = .leaf (.lit s) := rfl

/-- Builds a Slick leaf atom carrying pattern variable `v`. -/
@[expose] def varAtom (v : String) : Atom := .leaf (.var v)

/-- Explicit rose-tree leaf equation for `varAtom`. -/
@[simp] theorem varAtom_eq (v : String) : varAtom v = .leaf (.var v) := rfl

/-- Packages an unrestricted Slick rule `r` with a safety proof `hr` (discharged by `decide` by
default) as a `SafeRule`. -/
@[expose] def mkSafeRule (r : Rule) (hr : r.Safe := by decide) : SafeRule :=
  SafeRule.ofSafe r hr

/-- Underlying rule of `mkSafeRule r hr` is `r`. -/
@[simp] theorem mkSafeRule_val (r : Rule) (hr : r.Safe) : (mkSafeRule r hr).1 = r := rfl

/-- Every Slick rule whose head is an embedded ground fact `Fact.toAtom f` is safe regardless of
its body, because `Fact.toAtom f` contains no variables. -/
theorem groundRule_safe (f : Fact) (body : List (Sign × Cond)) :
    (Rule.mk (Fact.toAtom f) body).Safe := by
  rw [Rule.safe_iff]
  exact fun v hv ↦ absurd hv (not_hasVar_toAtom v f)

/-- Constructs a `SafeRule` with variable-free head `Fact.toAtom f` and arbitrary signed `body`
without invoking `decide`. -/
@[expose] def groundSafeRule (f : Fact) (body : List (Sign × Cond)) : SafeRule :=
  SafeRule.ofSafe ⟨Fact.toAtom f, body⟩ (groundRule_safe f body)

/-- Underlying unrestricted rule of `groundSafeRule f body`. -/
@[simp] theorem groundSafeRule_val (f : Fact) (body : List (Sign × Cond)) :
    (groundSafeRule f body).1 = ⟨Fact.toAtom f, body⟩ := rfl

/-! ### Ground Substitution and Declarative Rule Application -/

/-- Substitutes every pattern variable `v` in Slick atom `a` with the ground fact `σ v`, while
mapping string literals `.lit s` to ground leaves `.leaf s`. -/
@[expose] def Atom.subst (σ : String → Fact) : Atom → Fact
  | .leaf (.var v) => σ v
  | .leaf (.lit s) => .leaf s
  | .node l => .node (substList σ l)
where
  /-- Structural helper applying `Atom.subst σ` across a list of child atoms. -/
  substList (σ : String → Fact) : List Atom → List Fact
    | [] => []
    | a :: as => Atom.subst σ a :: substList σ as

private theorem Atom.substList_eq_map (σ : String → Fact) :
    ∀ l : List Atom, Atom.subst.substList σ l = l.map (Atom.subst σ)
  | [] => rfl
  | _ :: as => congrArg (_ :: ·) (Atom.substList_eq_map σ as)

/-- Substituting into a variable leaf `.leaf (.var v)` evaluates `σ v`. -/
@[simp] theorem Atom.subst_var (σ : String → Fact) (v : String) :
    Atom.subst σ (.leaf (.var v)) = σ v := rfl

/-- Substituting into a literal leaf `.leaf (.lit s)` produces `.leaf s`. -/
@[simp] theorem Atom.subst_lit (σ : String → Fact) (s : String) :
    Atom.subst σ (.leaf (.lit s)) = .leaf s := rfl

/-- Substituting into an internal rose-tree node maps `Atom.subst σ` across its children. -/
@[simp] theorem Atom.subst_node (σ : String → Fact) (l : List Atom) :
    Atom.subst σ (.node l) = .node (l.map (Atom.subst σ)) :=
  congrArg RoseTree.node (Atom.substList_eq_map σ l)

private theorem map_subst_toAtom_eq (σ : String → Fact) :
    ∀ {l : List Fact}, (∀ f ∈ l, Atom.subst σ (Fact.toAtom f) = f) →
      (l.map Fact.toAtom).map (Atom.subst σ) = l
  | [], _ => rfl
  | f :: _, ih =>
    congrArg₂ List.cons (ih f List.mem_cons_self)
      (map_subst_toAtom_eq σ (fun g hg ↦ ih g (List.mem_cons_of_mem f hg)))

/-- Any substitution `σ` acts as the identity on embedded ground facts `Fact.toAtom f`. -/
@[simp] theorem Atom.subst_toAtom (σ : String → Fact) :
    ∀ f : Fact, Atom.subst σ (Fact.toAtom f) = f
  | .leaf s => by rw [Fact.toAtom_leaf, Atom.subst_lit]
  | .node l => by
    rw [Fact.toAtom_node, Atom.subst_node]
    exact congrArg RoseTree.node (map_subst_toAtom_eq σ (fun f _ ↦ Atom.subst_toAtom σ f))
termination_by f => sizeOf f
decreasing_by
  have _ := List.sizeOf_lt_of_mem ‹f ∈ l›
  decreasing_trivial

private theorem map_subst_congr {σ₁ σ₂ : String → Fact} :
    ∀ {l : List Atom}, (∀ a ∈ l, Atom.subst σ₁ a = Atom.subst σ₂ a) →
      l.map (Atom.subst σ₁) = l.map (Atom.subst σ₂)
  | [], _ => rfl
  | a :: _, ih =>
    congrArg₂ List.cons (ih a List.mem_cons_self)
      (map_subst_congr (fun b hb ↦ ih b (List.mem_cons_of_mem a hb)))

/-- Two ground substitutions that agree on every variable in `Atom.vars a` produce identical facts
on `a`. -/
theorem Atom.subst_congr {σ₁ σ₂ : String → Fact} :
    ∀ {a : Atom}, (∀ v ∈ Atom.vars a, σ₁ v = σ₂ v) → Atom.subst σ₁ a = Atom.subst σ₂ a
  | .leaf (.var v), h => h v (by simp)
  | .leaf (.lit _), _ => rfl
  | .node l, h => by
    rw [Atom.subst_node, Atom.subst_node]
    refine congrArg RoseTree.node (map_subst_congr fun b hb ↦ Atom.subst_congr fun v hv ↦ ?_)
    exact h v (by rw [Atom.vars_node, List.mem_flatMap]; exact ⟨b, hb, hv⟩)
termination_by a => sizeOf a
decreasing_by
  have _ := List.sizeOf_lt_of_mem hb
  decreasing_trivial

/-- Declarative satisfaction of a signed Slick body condition `(s, c)` under substitution `σ`,
interpreting positive truth checks in `posSet` and negative truth checks against `negSet`. -/
@[expose] def Cond.Holds (posSet negSet : Set Fact) (σ : String → Fact) : Sign → Cond → Prop
  | .pos, .trueAtom a => Atom.subst σ a ∈ posSet
  | .neg, .trueAtom a => Atom.subst σ a ∉ negSet
  | .pos, .same l => (l.map (Atom.subst σ)).Pairwise (· = ·)
  | .neg, .same l => ¬ (l.map (Atom.subst σ)).Pairwise (· = ·)
  | .pos, .diff l => (l.map (Atom.subst σ)).Pairwise (· ≠ ·)
  | .neg, .diff l => ¬ (l.map (Atom.subst σ)).Pairwise (· ≠ ·)

/-- Positive truth-check `(Sign.pos, .trueAtom a)` holds iff `Atom.subst σ a ∈ posSet`. -/
@[simp] theorem Cond.holds_pos_trueAtom (posSet negSet : Set Fact) (σ : String → Fact) (a : Atom) :
    Cond.Holds posSet negSet σ .pos (.trueAtom a) ↔ Atom.subst σ a ∈ posSet := Iff.rfl

/-- Negative truth-check `(Sign.neg, .trueAtom a)` holds iff `Atom.subst σ a ∉ negSet`. -/
@[simp] theorem Cond.holds_neg_trueAtom (posSet negSet : Set Fact) (σ : String → Fact) (a : Atom) :
    Cond.Holds posSet negSet σ .neg (.trueAtom a) ↔ Atom.subst σ a ∉ negSet := Iff.rfl

/-- Positive equality `(Sign.pos, .same l)` holds iff all substituted atoms are equal. -/
@[simp] theorem Cond.holds_pos_same (posSet negSet : Set Fact) (σ : String → Fact)
    (l : List Atom) :
    Cond.Holds posSet negSet σ .pos (.same l) ↔ (l.map (Atom.subst σ)).Pairwise (· = ·) := Iff.rfl

/-- Negative equality `(Sign.neg, .same l)` holds iff substituted atoms are not all equal. -/
@[simp] theorem Cond.holds_neg_same (posSet negSet : Set Fact) (σ : String → Fact)
    (l : List Atom) :
    Cond.Holds posSet negSet σ .neg (.same l) ↔ ¬ (l.map (Atom.subst σ)).Pairwise (· = ·) :=
  Iff.rfl

/-- Positive distinctness `(Sign.pos, .diff l)` holds iff substituted atoms are pairwise
distinct. -/
@[simp] theorem Cond.holds_pos_diff (posSet negSet : Set Fact) (σ : String → Fact)
    (l : List Atom) :
    Cond.Holds posSet negSet σ .pos (.diff l) ↔ (l.map (Atom.subst σ)).Pairwise (· ≠ ·) := Iff.rfl

/-- Negative distinctness `(Sign.neg, .diff l)` holds iff substituted atoms are not pairwise
distinct. -/
@[simp] theorem Cond.holds_neg_diff (posSet negSet : Set Fact) (σ : String → Fact)
    (l : List Atom) :
    Cond.Holds posSet negSet σ .neg (.diff l) ↔ ¬ (l.map (Atom.subst σ)).Pairwise (· ≠ ·) :=
  Iff.rfl

/-- Declarative condition satisfaction `Cond.Holds` is monotone in `posSet`. -/
theorem Cond.Holds.mono_pos {posSet₁ posSet₂ negSet : Set Fact} {σ : String → Fact} {s : Sign}
    {c : Cond} (hPos : posSet₁ ⊆ posSet₂) (h : Cond.Holds posSet₁ negSet σ s c) :
    Cond.Holds posSet₂ negSet σ s c := by
  cases s <;> cases c
  · exact hPos h
  all_goals exact h

/-- Declarative condition satisfaction `Cond.Holds` is antitone in `negSet`. -/
theorem Cond.Holds.anti_neg {posSet negSet₁ negSet₂ : Set Fact} {σ : String → Fact} {s : Sign}
    {c : Cond} (hNeg : negSet₂ ⊆ negSet₁) (h : Cond.Holds posSet negSet₁ σ s c) :
    Cond.Holds posSet negSet₂ σ s c := by
  cases s <;> cases c
  · exact h
  · exact h
  · exact h
  · exact fun hm ↦ h (hNeg hm)
  · exact h
  · exact h

/-- A Slick rule `r` is declaratively applicable under substitution `σ` relative to `(posSet,
negSet)` when every signed condition in `r.body` holds. -/
@[expose] def Rule.Applicable (posSet negSet : Set Fact) (σ : String → Fact) (r : Rule) : Prop :=
  ∀ sc ∈ r.body, Cond.Holds posSet negSet σ sc.1 sc.2

/-- Unfolding characterization of `Rule.Applicable`. -/
theorem Rule.applicable_iff {posSet negSet : Set Fact} {σ : String → Fact} {r : Rule} :
    Rule.Applicable posSet negSet σ r ↔ ∀ sc ∈ r.body, Cond.Holds posSet negSet σ sc.1 sc.2 :=
  Iff.rfl

/-- Rule applicability is monotone in `posSet` and antitone in `negSet`. -/
theorem Rule.Applicable.mono_anti {posSet₁ posSet₂ negSet₁ negSet₂ : Set Fact} {σ : String → Fact}
    {r : Rule} (hPos : posSet₁ ⊆ posSet₂) (hNeg : negSet₂ ⊆ negSet₁)
    (h : Rule.Applicable posSet₁ negSet₁ σ r) : Rule.Applicable posSet₂ negSet₂ σ r :=
  fun sc hsc ↦ (h sc hsc).mono_pos hPos |>.anti_neg hNeg

/-! ### Executable Pattern Matching and Range Restriction -/

/-- Proof-erased structural Boolean equality on ground Slick facts, avoiding proof-term allocation
during kernel evaluation. -/
@[expose] def factEq : Fact → Fact → Bool
  | .leaf x, .leaf y => x == y
  | .leaf _, .node _ => false
  | .node _, .leaf _ => false
  | .node l₁, .node l₂ => factListEq l₁ l₂
where
  /-- Structural Boolean equality across lists of ground Slick facts. -/
  factListEq : List Fact → List Fact → Bool
    | [], [] => true
    | [], _ :: _ => false
    | _ :: _, [] => false
    | t₁ :: ts₁, t₂ :: ts₂ => factEq t₁ t₂ && factListEq ts₁ ts₂

private theorem factListEq_iff_of_mem :
    ∀ {l₁ l₂ : List Fact}, (∀ t₁ ∈ l₁, ∀ t₂, factEq t₁ t₂ = true ↔ t₁ = t₂) →
      (factEq.factListEq l₁ l₂ = true ↔ l₁ = l₂)
  | [], [], _ => by simp [factEq.factListEq]
  | [], _ :: _, _ => by simp [factEq.factListEq]
  | _ :: _, [], _ => by simp [factEq.factListEq]
  | t₁ :: ts₁, t₂ :: ts₂, ih => by
    simp only [factEq.factListEq, Bool.and_eq_true, List.cons.injEq]
    rw [ih t₁ List.mem_cons_self t₂,
      factListEq_iff_of_mem (fun x hx ↦ ih x (List.mem_cons_of_mem t₁ hx))]

/-- Boolean equality `factEq` coincides with propositional equality on `Fact`. -/
@[simp] theorem factEq_eq_true_iff : ∀ (t₁ t₂ : Fact), factEq t₁ t₂ = true ↔ t₁ = t₂
  | .leaf x, .leaf y => by simp [factEq]
  | .leaf _, .node _ => by simp [factEq]
  | .node _, .leaf _ => by simp [factEq]
  | .node l₁, .node l₂ => by
    simp only [factEq, RoseTree.node.injEq]
    exact factListEq_iff_of_mem (fun t₁ _ t₂ ↦ factEq_eq_true_iff t₁ t₂)
termination_by t₁ => sizeOf t₁
decreasing_by
  have _ := List.sizeOf_lt_of_mem ‹t₁ ∈ l₁›
  decreasing_trivial

/-- Boolean equality `factEq` returns `false` if and only if the two facts are distinct. -/
@[simp] theorem factEq_eq_false_iff (t₁ t₂ : Fact) : factEq t₁ t₂ = false ↔ t₁ ≠ t₂ := by
  rw [← Bool.not_eq_true, factEq_eq_true_iff]

/-- Looks up variable `v` in an association-list environment `env`. -/
@[expose] def lookupEnv : List (String × Fact) → String → Option Fact
  | [], _ => none
  | (k, f) :: rest, v => if k == v then some f else lookupEnv rest v

/-- Converts a partial variable environment `env` into a total ground substitution, defaulting
unbound variables to `errorFact`. -/
@[expose] def envSubst (env : List (String × Fact)) (v : String) : Fact :=
  (lookupEnv env v).getD errorFact

/-- Matches pattern atom `a` against ground fact `f` under variable environment `env`, checking
binding consistency whenever a variable is already bound in `env`. -/
@[expose] def Atom.matchFact : Atom → Fact → List (String × Fact) → Option (List (String × Fact))
  | .leaf (.var v), f, env =>
    match lookupEnv env v with
    | some f' => if factEq f f' then some env else none
    | none => some ((v, f) :: env)
  | .leaf (.lit s), .leaf s', env => if s == s' then some env else none
  | .leaf (.lit _), .node _, _ => none
  | .node _, .leaf _, _ => none
  | .node as, .node fs, env => matchFactList as fs env
where
  /-- Structural helper matching a list of child atoms against a list of child facts. -/
  matchFactList : List Atom → List Fact → List (String × Fact) → Option (List (String × Fact))
    | [], [], env => some env
    | [], _ :: _, _ => none
    | _ :: _, [], _ => none
    | a :: as, f :: fs, env =>
      match Atom.matchFact a f env with
      | some env' => matchFactList as fs env'
      | none => none

private theorem matchFactList_sound :
    ∀ {as : List Atom} {fs : List Fact} {env env' : List (String × Fact)},
      (∀ a ∈ as, ∀ (f : Fact) (e e' : List (String × Fact)),
        Atom.matchFact a f e = some e' →
        (∀ v g, lookupEnv e v = some g → lookupEnv e' v = some g) ∧
        (∀ σ : String → Fact, (∀ v g, lookupEnv e' v = some g → σ v = g) → Atom.subst σ a = f)) →
      Atom.matchFact.matchFactList as fs env = some env' →
      (∀ v g, lookupEnv env v = some g → lookupEnv env' v = some g) ∧
      (∀ σ : String → Fact, (∀ v g, lookupEnv env' v = some g → σ v = g) →
        as.map (Atom.subst σ) = fs)
  | [], [], _, _, _, h => by
    injection h with hEq; subst hEq; exact ⟨fun _ _ hv ↦ hv, fun _ _ ↦ rfl⟩
  | [], _ :: _, _, _, _, h => nomatch h
  | _ :: _, [], _, _, _, h => nomatch h
  | a :: _, f :: _, env, _, ih, h => by
    simp only [Atom.matchFact.matchFactList] at h
    cases hm : Atom.matchFact a f env with
    | none => simp [hm] at h
    | some mid =>
      simp only [hm] at h
      rcases ih a List.mem_cons_self f env mid hm with ⟨hExt₁, hSub₁⟩
      rcases matchFactList_sound (fun b hb ↦ ih b (List.mem_cons_of_mem a hb)) h with
        ⟨hExt₂, hSub₂⟩
      exact ⟨fun v g hv ↦ hExt₂ v g (hExt₁ v g hv),
        fun σ hσ ↦ congrArg₂ List.cons (hSub₁ σ fun v g hg ↦ hσ v g (hExt₂ v g hg)) (hSub₂ σ hσ)⟩

/-- Soundness of `Atom.matchFact`: any successful match preserves existing bindings and forces
`Atom.subst σ a = f` for every substitution `σ` extending `env'`. -/
theorem Atom.matchFact_sound :
    ∀ (a : Atom) (f : Fact) (env env' : List (String × Fact)),
      Atom.matchFact a f env = some env' →
      (∀ v g, lookupEnv env v = some g → lookupEnv env' v = some g) ∧
      (∀ σ : String → Fact, (∀ v g, lookupEnv env' v = some g → σ v = g) → Atom.subst σ a = f)
  | .leaf (.var v), f, env, env', h => by
    simp only [Atom.matchFact] at h
    cases hl : lookupEnv env v with
    | some f' =>
      simp only [hl] at h
      split at h
      · rename_i hEq; injection h with hEnv; subst hEnv
        exact ⟨fun _ _ hv ↦ hv, fun σ hσ ↦ by
          rw [Atom.subst_var, (factEq_eq_true_iff f f').mp hEq]; exact hσ v f' hl⟩
      · nomatch h
    | none =>
      simp only [hl, Option.some.injEq] at h; subst h
      refine ⟨fun w g hw ↦ ?_, fun σ hσ ↦ hσ v f (by simp [lookupEnv])⟩
      simp only [lookupEnv]; split
      · rename_i hvw; have hvEq := beq_iff_eq.mp hvw; subst hvEq; rw [hl] at hw; nomatch hw
      · exact hw
  | .leaf (.lit s), .leaf s', env, env', h => by
    simp only [Atom.matchFact] at h; split at h
    · rename_i hs; injection h with hEnv; subst hEnv
      have hsEq := beq_iff_eq.mp hs; subst hsEq
      exact ⟨fun _ _ hv ↦ hv, fun _ _ ↦ rfl⟩
    · nomatch h
  | .leaf (.lit _), .node _, _, _, h => nomatch h
  | .node _, .leaf _, _, _, h => nomatch h
  | .node as, .node _, _, _, h => by
    simp only [Atom.matchFact] at h
    rcases matchFactList_sound (fun a _ f e e' hm ↦ Atom.matchFact_sound a f e e' hm) h with
      ⟨hExt, hSub⟩
    exact ⟨hExt, fun σ hσ ↦ by rw [Atom.subst_node, hSub σ hσ]⟩
termination_by a => sizeOf a
decreasing_by
  have _ := List.sizeOf_lt_of_mem ‹a ∈ as›
  decreasing_trivial

private theorem matchFactList_complete {σ : String → Fact} :
    ∀ {as : List Atom} {env : List (String × Fact)},
      (∀ a ∈ as, ∀ e : List (String × Fact),
        (∀ v g, lookupEnv e v = some g → σ v = g) →
        ∃ e', Atom.matchFact a (Atom.subst σ a) e = some e' ∧
          (∀ v g, lookupEnv e' v = some g → σ v = g) ∧
          (∀ v, (∃ g, lookupEnv e v = some g) ∨ v ∈ Atom.vars a → ∃ g, lookupEnv e' v = some g)) →
      (∀ v g, lookupEnv env v = some g → σ v = g) →
      ∃ env', Atom.matchFact.matchFactList as (as.map (Atom.subst σ)) env = some env' ∧
        (∀ v g, lookupEnv env' v = some g → σ v = g) ∧
        (∀ v, (∃ g, lookupEnv env v = some g) ∨ v ∈ as.flatMap Atom.vars →
          ∃ g, lookupEnv env' v = some g)
  | [], env, _, hEnv => ⟨env, rfl, hEnv, fun _ h ↦ h.elim id fun hm ↦ nomatch hm⟩
  | a :: _, env, ih, hEnv => by
    rcases ih a List.mem_cons_self env hEnv with ⟨mid, hm, hMid, hBound₁⟩
    rcases matchFactList_complete (fun b hb ↦ ih b (List.mem_cons_of_mem a hb)) hMid with
      ⟨env', hRest, hEnv', hBound₂⟩
    refine ⟨env', by simp [Atom.matchFact.matchFactList, hm, hRest], hEnv', fun v hv ↦ ?_⟩
    rw [List.flatMap_cons, List.mem_append] at hv
    rcases hv with hOld | (hva | hvas)
    · exact hBound₂ v (.inl (hBound₁ v (.inl hOld)))
    · exact hBound₂ v (.inl (hBound₁ v (.inr hva)))
    · exact hBound₂ v (.inr hvas)

/-- Completeness and variable-binding guarantee for `Atom.matchFact`: matching `a` against
`Atom.subst σ a` from a `σ`-consistent environment `env` succeeds, preserves `σ`-consistency, and
binds all variables in `Atom.vars a`. -/
theorem Atom.matchFact_complete (σ : String → Fact) :
    ∀ (a : Atom) (env : List (String × Fact)),
      (∀ v g, lookupEnv env v = some g → σ v = g) →
      ∃ env', Atom.matchFact a (Atom.subst σ a) env = some env' ∧
        (∀ v g, lookupEnv env' v = some g → σ v = g) ∧
        (∀ v, (∃ g, lookupEnv env v = some g) ∨ v ∈ Atom.vars a →
          ∃ g, lookupEnv env' v = some g)
  | .leaf (.var v), env, hEnv => by
    rw [Atom.subst_var]; simp only [Atom.matchFact]
    cases hl : lookupEnv env v with
    | some f' =>
      have hb : factEq (σ v) f' = true := (factEq_eq_true_iff _ _).mpr (hEnv v f' hl)
      refine ⟨env, by simp [hb], hEnv, fun w hw ↦ hw.elim id fun hm ↦ ?_⟩
      rw [Atom.vars_var, List.mem_singleton] at hm; subst hm; exact ⟨f', hl⟩
    | none =>
      refine ⟨(v, σ v) :: env, rfl, fun w g hw ↦ ?_, fun w hw ↦ ?_⟩
      · simp only [lookupEnv] at hw
        split at hw
        · rename_i hvw; injection hw with hg; rw [← beq_iff_eq.mp hvw, hg]
        · exact hEnv w g hw
      · simp only [lookupEnv]
        by_cases hvw : v = w
        · subst hvw; exact ⟨σ v, by simp⟩
        · simp only [beq_eq_false_iff_ne.mpr hvw]
          rcases hw with ⟨g, hg⟩ | hm
          · exact ⟨g, hg⟩
          · rw [Atom.vars_var, List.mem_singleton] at hm; exact absurd hm.symm hvw
  | .leaf (.lit _), env, hEnv =>
    ⟨env, by simp [Atom.matchFact], hEnv,
      fun _ hw ↦ hw.elim id fun hm ↦ by rw [Atom.vars_lit] at hm; nomatch hm⟩
  | .node as, env, hEnv => by
    rw [Atom.subst_node, Atom.vars_node]; simp only [Atom.matchFact]
    exact matchFactList_complete
      (fun a _ e he ↦ Atom.matchFact_complete σ a e he) hEnv
termination_by a => sizeOf a
decreasing_by
  have _ := List.sizeOf_lt_of_mem ‹a ∈ as›
  decreasing_trivial

/-- Threads candidate variable environments across positive antecedent atoms matched against
ground facts in `facts`. -/
@[expose] def matchPosAntecedentsAux (facts : List Fact) :
    List Atom → List (List (String × Fact)) → List (List (String × Fact))
  | [], envs => envs
  | a :: as, envs =>
    matchPosAntecedentsAux facts as
      (envs.flatMap fun env ↦ facts.filterMap fun f ↦ Atom.matchFact a f env)

/-- Collects all consistent variable-binding environments extending `[]` across every positive
body atom in `posAtoms` matched against `facts`. -/
@[expose] def matchPosAntecedents (posAtoms : List Atom) (facts : List Fact) :
    List (List (String × Fact)) :=
  matchPosAntecedentsAux facts posAtoms [[]]

/-- Matching an empty list of positive atoms yields `[[]]`. -/
@[simp] theorem matchPosAntecedents_nil (facts : List Fact) :
    matchPosAntecedents [] facts = [[]] := rfl

private theorem matchPosAntecedentsAux_complete {facts : List Fact} {σ : String → Fact} :
    ∀ (posAtoms : List Atom) (envs : List (List (String × Fact))) {env : List (String × Fact)},
      env ∈ envs →
      (∀ v g, lookupEnv env v = some g → σ v = g) →
      (∀ a ∈ posAtoms, Atom.subst σ a ∈ facts) →
      ∃ env' ∈ matchPosAntecedentsAux facts posAtoms envs,
        (∀ v g, lookupEnv env' v = some g → σ v = g) ∧
        (∀ v, (∃ g, lookupEnv env v = some g) ∨ v ∈ posAtoms.flatMap Atom.vars →
          ∃ g, lookupEnv env' v = some g)
  | [], _, env, hMem, hConsistent, _ =>
    ⟨env, hMem, hConsistent, fun _ h ↦ h.elim id fun hm ↦ nomatch hm⟩
  | a :: as, envs, env, hMem, hConsistent, hFacts => by
    rcases Atom.matchFact_complete σ a env hConsistent with ⟨mid, hm, hMidCons, hBound₁⟩
    have hMidMem : mid ∈ envs.flatMap
        (fun e ↦ facts.filterMap fun f ↦ Atom.matchFact a f e) :=
      List.mem_flatMap.mpr
        ⟨env, hMem, List.mem_filterMap.mpr ⟨Atom.subst σ a, hFacts a List.mem_cons_self, hm⟩⟩
    rcases matchPosAntecedentsAux_complete as
        (envs.flatMap fun e ↦ facts.filterMap fun f ↦ Atom.matchFact a f e) hMidMem hMidCons
        (fun b hb ↦ hFacts b (List.mem_cons_of_mem a hb)) with ⟨env', hMem', hCons', hBound₂⟩
    refine ⟨env', hMem', hCons', fun v hv ↦ ?_⟩
    rw [List.flatMap_cons, List.mem_append] at hv
    rcases hv with hOld | (hva | hvas)
    · exact hBound₂ v (.inl (hBound₁ v (.inl hOld)))
    · exact hBound₂ v (.inl (hBound₁ v (.inr hva)))
    · exact hBound₂ v (.inr hvas)

/-- Extracts all atoms occurring in positive truth-check conditions `(Sign.pos, .trueAtom a)` of a
Slick rule's body. -/
@[expose] def Rule.posAtoms (r : Rule) : List Atom :=
  r.body.filterMap fun
    | (.pos, .trueAtom a) => some a
    | _ => none

/-- Membership in `Rule.posAtoms r` holds iff `(Sign.pos, .trueAtom a) ∈ r.body`. -/
@[simp] theorem Rule.mem_posAtoms_iff {r : Rule} {a : Atom} :
    a ∈ Rule.posAtoms r ↔ (Sign.pos, Cond.trueAtom a) ∈ r.body := by
  simp only [Rule.posAtoms, List.mem_filterMap]
  refine ⟨fun ⟨sc, hsc, hEq⟩ ↦ ?_, fun h ↦ ⟨(.pos, .trueAtom a), h, rfl⟩⟩
  match sc with
  | (.pos, .trueAtom b) => injection hEq with hEq'; subst hEq'; exact hsc
  | (.pos, .same _) => nomatch hEq
  | (.pos, .diff _) => nomatch hEq
  | (.neg, _) => nomatch hEq

/-- Enumerates all variable names occurring in a Slick condition `c`. -/
@[expose] def Cond.vars : Cond → List String
  | .trueAtom a => Atom.vars a
  | .same l => l.flatMap Atom.vars
  | .diff l => l.flatMap Atom.vars

/-- Enumerates all variable names occurring in any condition of `r.body`. -/
@[expose] def Rule.bodyVars (r : Rule) : List String :=
  r.body.flatMap fun sc ↦ Cond.vars sc.2

/-- Enumerates all variable names occurring in either the head or the body of `r`. -/
@[expose] def Rule.vars (r : Rule) : List String :=
  Atom.vars r.head ++ Rule.bodyVars r

/-- Membership characterization for `Rule.vars r`. -/
@[simp] theorem Rule.mem_vars_iff {r : Rule} {v : String} :
    v ∈ Rule.vars r ↔ v ∈ Atom.vars r.head ∨ v ∈ Rule.bodyVars r := List.mem_append

/-- Pure Boolean string membership test on variable lists. -/
@[expose] def strMem (s : String) : List String → Bool
  | [] => false
  | x :: xs => if s == x then true else strMem s xs

/-- Equivalence between `strMem s l = true` and `s ∈ l`. -/
@[simp] theorem strMem_eq_true_iff (s : String) : ∀ l : List String, strMem s l = true ↔ s ∈ l
  | [] => by simp [strMem]
  | x :: xs => by
    simp only [strMem, List.mem_cons]
    by_cases h : s = x
    · subst h; simp
    · simp [beq_eq_false_iff_ne.mpr h, h, strMem_eq_true_iff s xs]

/-- Checks whether every variable in `Rule.vars r` (head and body) occurs in at least one positive
truth-check atom in `r.body`. -/
@[expose] def Rule.isRangeRestricted (r : Rule) : Bool :=
  let posVars := (Rule.posAtoms r).flatMap Atom.vars
  (Rule.vars r).all fun v ↦ strMem v posVars

/-- Characterization of `Rule.isRangeRestricted r = true` via positive body antecedents. -/
theorem Rule.isRangeRestricted_eq_true_iff (r : Rule) :
    Rule.isRangeRestricted r = true ↔
      ∀ v ∈ Rule.vars r, ∃ a, (Sign.pos, Cond.trueAtom a) ∈ r.body ∧ v ∈ Atom.vars a := by
  change (r.vars.all fun v ↦ strMem v (r.posAtoms.flatMap Atom.vars)) = true ↔ _
  simp [List.all_eq_true, List.mem_flatMap]

/-- Every range-restricted Slick rule is safe (`Rule.Safe`). -/
theorem Rule.safe_of_isRangeRestricted {r : Rule} (h : Rule.isRangeRestricted r = true) :
    r.Safe := by
  rw [Rule.safe_iff]
  intro v hv
  have hvMem : v ∈ Rule.vars r :=
    Rule.mem_vars_iff.mpr (.inl ((mem_vars_iff_hasVar v r.head).mpr hv))
  rcases (Rule.isRangeRestricted_eq_true_iff r).mp h v hvMem with ⟨a, ha, hva⟩
  exact ⟨a, ha, (mem_vars_iff_hasVar v a).mp hva⟩

/-- Authorship reflection `reflectAuthor r a` preserves `Rule.isRangeRestricted`. -/
@[simp] theorem reflectAuthor_isRangeRestricted (r : Rule) (a : Agent) :
    Rule.isRangeRestricted (reflectAuthor r a) = Rule.isRangeRestricted r := by
  apply Bool.eq_iff_iff.mpr
  rw [Rule.isRangeRestricted_eq_true_iff, Rule.isRangeRestricted_eq_true_iff]
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · have hv' : v ∈ Rule.vars (reflectAuthor r a) := by
      rw [Rule.mem_vars_iff, reflectAuthor_head, Atom.vars_node, List.mem_flatMap]
      rcases Rule.mem_vars_iff.mp hv with hHead | hBody
      · exact .inl ⟨r.head, by simp, hHead⟩
      · right; simpa [Rule.bodyVars, reflectAuthor_body] using hBody
    rcases h v hv' with ⟨b, hb, hvb⟩
    exact ⟨b, by rwa [reflectAuthor_body] at hb, hvb⟩
  · have hv' : v ∈ Rule.vars r := by
      rcases Rule.mem_vars_iff.mp hv with hHead | hBody
      · rw [reflectAuthor_head, Atom.vars_node, List.mem_flatMap] at hHead
        rcases hHead with ⟨t, ht, hvt⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact absurd ((mem_vars_iff_hasVar v _).mp hvt) (not_hasVar_toAtom v a)
        · rw [Atom.vars_lit] at hvt; nomatch hvt
        · exact Rule.mem_vars_iff.mpr (.inl hvt)
      · exact Rule.mem_vars_iff.mpr
          (.inr (by simpa [Rule.bodyVars, reflectAuthor_body] using hBody))
    rcases h v hv' with ⟨b, hb, hvb⟩
    exact ⟨b, by rwa [reflectAuthor_body], hvb⟩

/-! ### Bounded Positive Consequence and Van Gelder Alternating Fixpoint -/

/-- Proof-erased Boolean membership test on lists of ground Slick facts. -/
@[expose] def factMem (f : Fact) : List Fact → Bool
  | [] => false
  | g :: gs => if factEq f g then true else factMem f gs

/-- Equivalence between `factMem f l = true` and list membership `f ∈ l`. -/
@[simp] theorem factMem_eq_true_iff (f : Fact) : ∀ l : List Fact, factMem f l = true ↔ f ∈ l
  | [] => by simp [factMem]
  | g :: gs => by
    simp only [factMem, List.mem_cons]
    by_cases h : f = g
    · subst h; simp
    · simp [factEq_eq_false_iff f g |>.mpr h, h, factMem_eq_true_iff f gs]

/-- Equivalence between `factMem f l = false` and non-membership `f ∉ l`. -/
@[simp] theorem factMem_eq_false_iff (f : Fact) (l : List Fact) : factMem f l = false ↔ f ∉ l := by
  rw [← Bool.not_eq_true, factMem_eq_true_iff]

/-- Boolean check that all facts in a list are pairwise equal. -/
@[expose] def factsPairwiseSame : List Fact → Bool
  | [] => true
  | f :: fs => fs.all fun g ↦ factEq f g

private theorem pairwise_eq_of_all_eq {f : Fact} :
    ∀ {fs : List Fact}, (∀ g ∈ fs, f = g) → fs.Pairwise (· = ·)
  | [], _ => .nil
  | g :: gs, h =>
    have hfg : f = g := h g List.mem_cons_self
    have hgs : ∀ x ∈ gs, f = x := fun x hx ↦ h x (List.mem_cons_of_mem g hx)
    List.Pairwise.cons (fun x hx ↦ hfg.symm.trans (hgs x hx)) (pairwise_eq_of_all_eq hgs)

/-- Equivalence between `factsPairwiseSame l = true` and `l.Pairwise (· = ·)`. -/
@[simp] theorem factsPairwiseSame_eq_true_iff :
    ∀ l : List Fact, factsPairwiseSame l = true ↔ l.Pairwise (· = ·)
  | [] => by simp [factsPairwiseSame]
  | f :: fs => by
    simp only [factsPairwiseSame, List.all_eq_true, factEq_eq_true_iff, List.pairwise_cons]
    exact ⟨fun h ↦ ⟨h, pairwise_eq_of_all_eq h⟩, fun h ↦ h.1⟩

/-- Equivalence between `factsPairwiseSame l = false` and `¬ l.Pairwise (· = ·)`. -/
@[simp] theorem factsPairwiseSame_eq_false_iff (l : List Fact) :
    factsPairwiseSame l = false ↔ ¬ l.Pairwise (· = ·) := by
  rw [← Bool.not_eq_true, factsPairwiseSame_eq_true_iff]

/-- Boolean check that all facts in a list are pairwise distinct. -/
@[expose] def factsPairwiseDiff : List Fact → Bool
  | [] => true
  | f :: fs => (fs.all fun g ↦ !factEq f g) && factsPairwiseDiff fs

/-- Equivalence between `factsPairwiseDiff l = true` and `l.Pairwise (· ≠ ·)`. -/
@[simp] theorem factsPairwiseDiff_eq_true_iff :
    ∀ l : List Fact, factsPairwiseDiff l = true ↔ l.Pairwise (· ≠ ·)
  | [] => by simp [factsPairwiseDiff]
  | _ :: fs => by simp [factsPairwiseDiff, factsPairwiseDiff_eq_true_iff fs, List.pairwise_cons]

/-- Equivalence between `factsPairwiseDiff l = false` and `¬ l.Pairwise (· ≠ ·)`. -/
@[simp] theorem factsPairwiseDiff_eq_false_iff (l : List Fact) :
    factsPairwiseDiff l = false ↔ ¬ l.Pairwise (· ≠ ·) := by
  rw [← Bool.not_eq_true, factsPairwiseDiff_eq_true_iff]

/-- Evaluates a signed Slick body condition `sc` as a Boolean against `posFacts`, `negFacts`, and
variable environment `env` (defaulting unbound variables to `errorFact`). -/
@[expose] def evalSignCond (posFacts negFacts : List Fact) (env : List (String × Fact))
    (sc : Sign × Cond) : Bool :=
  let σ := envSubst env
  match sc with
  | (.pos, .trueAtom a) => factMem (Atom.subst σ a) posFacts
  | (.neg, .trueAtom a) => !factMem (Atom.subst σ a) negFacts
  | (.pos, .same l) => factsPairwiseSame (l.map (Atom.subst σ))
  | (.neg, .same l) => !factsPairwiseSame (l.map (Atom.subst σ))
  | (.pos, .diff l) => factsPairwiseDiff (l.map (Atom.subst σ))
  | (.neg, .diff l) => !factsPairwiseDiff (l.map (Atom.subst σ))

/-- Boolean condition evaluation `evalSignCond` matches declarative satisfaction `Cond.Holds`. -/
@[simp] theorem evalSignCond_eq_true_iff (posFacts negFacts : List Fact)
    (env : List (String × Fact)) (sc : Sign × Cond) :
    evalSignCond posFacts negFacts env sc = true ↔
      Cond.Holds {f | f ∈ posFacts} {f | f ∈ negFacts} (envSubst env) sc.1 sc.2 := by
  rcases sc with ⟨s, c⟩
  cases s <;> cases c <;> simp [evalSignCond]

private theorem holds_congr {posSet negSet : Set Fact} {σ₁ σ₂ : String → Fact} (s : Sign) :
    ∀ {c : Cond}, (∀ v ∈ Cond.vars c, σ₁ v = σ₂ v) →
      (Cond.Holds posSet negSet σ₁ s c ↔ Cond.Holds posSet negSet σ₂ s c)
  | .trueAtom a, h => by
    have hSub : Atom.subst σ₁ a = Atom.subst σ₂ a := Atom.subst_congr h
    cases s <;> simp [hSub]
  | .same l, h => by
    have hMap : l.map (Atom.subst σ₁) = l.map (Atom.subst σ₂) :=
      map_subst_congr fun a ha ↦ Atom.subst_congr fun v hv ↦
        h v (List.mem_flatMap.mpr ⟨a, ha, hv⟩)
    cases s <;> simp [hMap]
  | .diff l, h => by
    have hMap : l.map (Atom.subst σ₁) = l.map (Atom.subst σ₂) :=
      map_subst_congr fun a ha ↦ Atom.subst_congr fun v hv ↦
        h v (List.mem_flatMap.mpr ⟨a, ha, hv⟩)
    cases s <;> simp [hMap]

/-- Derives all ground head instances produced by firing rule `r` once against `posFacts` and
`negFacts`. -/
@[expose] def fireRule (r : Rule) (posFacts negFacts : List Fact) : List Fact :=
  (matchPosAntecedents (Rule.posAtoms r) posFacts).filterMap fun env ↦
    if r.body.all (evalSignCond posFacts negFacts env) then
      some (Atom.subst (envSubst env) r.head)
    else
      none

/-- Soundness of `fireRule`: every derived fact arises from a declaratively applicable ground
substitution for `r`. -/
theorem fireRule_sound {r : Rule} {posFacts negFacts : List Fact} {f : Fact}
    (hf : f ∈ fireRule r posFacts negFacts) :
    ∃ σ : String → Fact,
      Rule.Applicable {g | g ∈ posFacts} {g | g ∈ negFacts} σ r ∧ Atom.subst σ r.head = f := by
  simp only [fireRule, List.mem_filterMap] at hf
  rcases hf with ⟨env, _, hIf⟩
  split at hIf
  · rename_i hAll
    injection hIf with hEq
    refine ⟨envSubst env, ?_, hEq⟩
    rw [Rule.applicable_iff]; rw [List.all_eq_true] at hAll
    exact fun sc hsc ↦ (evalSignCond_eq_true_iff posFacts negFacts env sc).mp (hAll sc hsc)
  · nomatch hIf

/-- Completeness of `fireRule` on range-restricted rules: every declaratively applicable ground
instance of `r.head` is enumerated by `fireRule r posFacts negFacts`. -/
theorem fireRule_complete {r : Rule} {posFacts negFacts : List Fact} {σ : String → Fact}
    (hRR : Rule.isRangeRestricted r = true)
    (hApp : Rule.Applicable {g | g ∈ posFacts} {g | g ∈ negFacts} σ r) :
    Atom.subst σ r.head ∈ fireRule r posFacts negFacts := by
  rw [Rule.applicable_iff] at hApp
  have hPos : ∀ a ∈ Rule.posAtoms r, Atom.subst σ a ∈ posFacts := fun a ha ↦
    hApp (.pos, .trueAtom a) (Rule.mem_posAtoms_iff.mp ha)
  rcases matchPosAntecedentsAux_complete (Rule.posAtoms r) [[]] (List.mem_singleton_self [])
      (fun _ _ h ↦ nomatch h) hPos with ⟨env, hEnvMem, hEnvCons, hBound⟩
  have hAgree : ∀ v ∈ Rule.vars r, envSubst env v = σ v := by
    intro v hv
    rcases (Rule.isRangeRestricted_eq_true_iff r).mp hRR v hv with ⟨a, ha, hva⟩
    have hvPos : v ∈ (Rule.posAtoms r).flatMap Atom.vars :=
      List.mem_flatMap.mpr ⟨a, Rule.mem_posAtoms_iff.mpr ha, hva⟩
    rcases hBound v (.inr hvPos) with ⟨g, hg⟩
    simp [envSubst, hg, hEnvCons v g hg]
  have hHead : Atom.subst (envSubst env) r.head = Atom.subst σ r.head :=
    Atom.subst_congr fun v hv ↦ hAgree v (Rule.mem_vars_iff.mpr (.inl hv))
  have hAll : (r.body.all (evalSignCond posFacts negFacts env)) = true := by
    rw [List.all_eq_true]
    intro sc hsc
    rw [evalSignCond_eq_true_iff]
    exact (holds_congr sc.1 fun v hv ↦
      hAgree v (Rule.mem_vars_iff.mpr (.inr (List.mem_flatMap.mpr ⟨sc, hsc, hv⟩)))).mpr
      (hApp sc hsc)
  simp only [fireRule, matchPosAntecedents, List.mem_filterMap]
  exact ⟨env, hEnvMem, by simp [hAll, hHead]⟩

/-- Appends ground fact `f` at the end of `acc` when `f` is not already in `acc`. -/
@[expose] def insertFact (f : Fact) : List Fact → List Fact
  | [] => [f]
  | g :: gs => if factEq f g then g :: gs else g :: insertFact f gs

/-- Membership in `insertFact f acc` holds iff equal to `f` or already in `acc`. -/
@[simp] theorem mem_insertFact_iff {f x : Fact} :
    ∀ {acc : List Fact}, x ∈ insertFact f acc ↔ x = f ∨ x ∈ acc
  | [] => by simp [insertFact]
  | g :: gs => by
    simp only [insertFact]
    split
    · rename_i hEq
      have hfg := (factEq_eq_true_iff f g).mp hEq; subst hfg
      simp only [List.mem_cons]
      exact ⟨fun | .inl h => .inl h | .inr h => .inr (.inr h),
        fun | .inl h => .inl h | .inr (.inl h) => .inl h | .inr (.inr h) => .inr h⟩
    · simp only [List.mem_cons, mem_insertFact_iff]
      refine ⟨?_, ?_⟩ <;> (rintro (h | h | h); exacts [.inr (.inl h), .inl h, .inr (.inr h)])

private theorem insertFact_eq_self_of_mem {f : Fact} :
    ∀ {acc : List Fact}, f ∈ acc → insertFact f acc = acc
  | [], h => nomatch h
  | g :: gs, h => by
    simp only [insertFact]
    by_cases hfg : f = g
    · simp [(factEq_eq_true_iff f g).mpr hfg]
    · rcases List.mem_cons.mp h with rfl | hgs
      · exact absurd rfl hfg
      · simp [(factEq_eq_false_iff f g).mpr hfg, insertFact_eq_self_of_mem hgs]

private theorem length_le_insertFact (f : Fact) :
    ∀ acc : List Fact, acc.length ≤ (insertFact f acc).length
  | [] => Nat.zero_le 1
  | g :: gs => by
    simp only [insertFact]
    split
    · exact le_rfl
    · exact Nat.succ_le_succ (length_le_insertFact f gs)

private theorem length_lt_insertFact_of_not_mem {f : Fact} :
    ∀ {acc : List Fact}, f ∉ acc → acc.length < (insertFact f acc).length
  | [], _ => Nat.zero_lt_one
  | g :: gs, h => by
    have hfg : f ≠ g := fun hEq ↦ h (List.mem_cons.mpr (.inl hEq))
    have hgs : f ∉ gs := fun hm ↦ h (List.mem_cons.mpr (.inr hm))
    simp only [insertFact, (factEq_eq_false_iff f g).mpr hfg, List.length_cons]
    exact Nat.succ_lt_succ (length_lt_insertFact_of_not_mem hgs)

/-- Inserts a list of derived facts into `acc` without introducing duplicates against `acc`. -/
@[expose] def insertFacts : List Fact → List Fact → List Fact
  | [], acc => acc
  | f :: fs, acc => insertFacts fs (insertFact f acc)

/-- Membership in `insertFacts newFacts acc` holds iff in `newFacts` or in `acc`. -/
@[simp] theorem mem_insertFacts_iff {x : Fact} :
    ∀ {newFacts acc : List Fact}, x ∈ insertFacts newFacts acc ↔ x ∈ newFacts ∨ x ∈ acc
  | [], _ => by simp [insertFacts]
  | f :: fs, acc => by
    simp only [insertFacts, mem_insertFacts_iff, mem_insertFact_iff, List.mem_cons]
    exact ⟨fun | .inl h => .inl (.inr h) | .inr (.inl h) => .inl (.inl h) | .inr (.inr h) => .inr h,
      fun | .inl (.inl h) => .inr (.inl h) | .inl (.inr h) => .inl h | .inr h => .inr (.inr h)⟩

private theorem insertFacts_eq_self_of_subset :
    ∀ {newFacts acc : List Fact}, (∀ f ∈ newFacts, f ∈ acc) → insertFacts newFacts acc = acc
  | [], _, _ => rfl
  | f :: fs, acc, h => by
    simp only [insertFacts, insertFact_eq_self_of_mem (h f List.mem_cons_self)]
    exact insertFacts_eq_self_of_subset fun g hg ↦ h g (List.mem_cons_of_mem f hg)

private theorem length_le_insertFacts :
    ∀ (newFacts acc : List Fact), acc.length ≤ (insertFacts newFacts acc).length
  | [], _ => le_rfl
  | f :: fs, acc =>
    le_trans (length_le_insertFact f acc) (length_le_insertFacts fs (insertFact f acc))

private theorem length_lt_insertFacts_of_not_mem :
    ∀ {newFacts acc : List Fact} {f : Fact},
      f ∈ newFacts → f ∉ acc → acc.length < (insertFacts newFacts acc).length
  | [], _, _, hf, _ => nomatch hf
  | g :: gs, acc, f, hf, hn => by
    simp only [insertFacts]
    by_cases hgn : g ∈ acc
    · rw [insertFact_eq_self_of_mem hgn]
      rcases List.mem_cons.mp hf with rfl | hgs
      · exact absurd hgn hn
      · exact length_lt_insertFacts_of_not_mem hgs hn
    · exact lt_of_lt_of_le (length_lt_insertFact_of_not_mem hgn)
        (length_le_insertFacts gs (insertFact g acc))

/-- Single-step positive consequence operator extending `posFacts` with all newly derived heads of
policy `p` relative to fixed negative context `negFacts`, without duplicates. -/
@[expose] def posStep (p : Policy) (negFacts : List Fact) (posFacts : List Fact) : List Fact :=
  insertFacts (p.flatMap fun sr ↦ fireRule sr.1 posFacts negFacts) posFacts

/-- Membership characterization for `posStep p negFacts posFacts`. -/
@[simp] theorem mem_posStep_iff {p : Policy} {negFacts posFacts : List Fact} {f : Fact} :
    f ∈ posStep p negFacts posFacts ↔
      (∃ sr ∈ p, f ∈ fireRule sr.1 posFacts negFacts) ∨ f ∈ posFacts := by
  simp [posStep, List.mem_flatMap]

/-- `posStep` never decreases `posFacts.length`. -/
theorem length_le_posStep (p : Policy) (negFacts posFacts : List Fact) :
    posFacts.length ≤ (posStep p negFacts posFacts).length :=
  length_le_insertFacts _ posFacts

/-- Whenever `posStep` derives a fact not yet in `posFacts`, `posFacts.length` strictly
increases. -/
theorem length_lt_posStep_of_fireRule {p : Policy} {negFacts posFacts : List Fact} {sr : SafeRule}
    {f : Fact} (hsr : sr ∈ p) (hf : f ∈ fireRule sr.1 posFacts negFacts) (hn : f ∉ posFacts) :
    posFacts.length < (posStep p negFacts posFacts).length :=
  length_lt_insertFacts_of_not_mem (List.mem_flatMap.mpr ⟨sr, hsr, hf⟩) hn

/-- `posStep` preserves `posFacts.length` if and only if all derived rule heads already lie in
`posFacts`. -/
theorem posStep_length_eq_iff {p : Policy} {negFacts posFacts : List Fact} :
    (posStep p negFacts posFacts).length = posFacts.length ↔
      ∀ sr ∈ p, ∀ f ∈ fireRule sr.1 posFacts negFacts, f ∈ posFacts := by
  refine ⟨fun hEq sr hsr f hf ↦ ?_, fun hSub ↦ ?_⟩
  · by_contra hn
    exact Nat.ne_of_gt (length_lt_posStep_of_fireRule hsr hf hn) hEq
  · rw [posStep, insertFacts_eq_self_of_subset]
    intro f hf
    rcases List.mem_flatMap.mp hf with ⟨sr, hsr, hfsr⟩
    exact hSub sr hsr f hfsr

/-- Bounded iteration helper for `gammaBounded`, stepping `posStep` up to `fuel` times until
stabilization and returning `none` if `fuel` expires first. -/
@[expose] def gammaBoundedAux (p : Policy) (negFacts : List Fact) :
    ℕ → List Fact → Option (List Fact)
  | 0, _ => none
  | fuel + 1, posFacts =>
    let next := posStep p negFacts posFacts
    if next.length == posFacts.length then some posFacts
    else gammaBoundedAux p negFacts fuel next

/-- Bounded positive fixpoint operator $\Gamma_p$ iterating `posStep p negFacts` from `[]` for at
most `fuel` steps (`none` if `fuel` steps are exhausted before stabilization). -/
@[expose] def gammaBounded (fuel : ℕ) (p : Policy) (negFacts : List Fact) : Option (List Fact) :=
  gammaBoundedAux p negFacts fuel []

/-- With zero fuel, `gammaBounded` immediately overflows and returns `none`. -/
@[simp] theorem gammaBounded_zero (p : Policy) (negFacts : List Fact) :
    gammaBounded 0 p negFacts = none := rfl

private theorem gammaBoundedAux_fixpoint {p : Policy} {negFacts : List Fact} :
    ∀ {fuel : ℕ} {posFacts res : List Fact},
      gammaBoundedAux p negFacts fuel posFacts = some res →
      (∀ sr ∈ p, ∀ f ∈ fireRule sr.1 res negFacts, f ∈ res) ∧
      (∀ Q : Set Fact,
        (∀ f ∈ posFacts, f ∈ Q) →
        (∀ sr ∈ p, ∀ σ : String → Fact,
          Rule.Applicable Q {g | g ∈ negFacts} σ sr.1 → Atom.subst σ sr.1.head ∈ Q) →
        ∀ f ∈ res, f ∈ Q)
  | 0, _, _, h => nomatch h
  | fuel + 1, posFacts, res, h => by
    simp only [gammaBoundedAux] at h
    split at h
    · rename_i hLen
      injection h with hEq; subst hEq
      exact ⟨posStep_length_eq_iff.mp (beq_iff_eq.mp hLen), fun _ hInit _ f hf ↦ hInit f hf⟩
    · refine gammaBoundedAux_fixpoint h |>.imp id fun hLeast Q hInit hQClosed ↦ ?_
      apply hLeast Q _ hQClosed
      intro f hf
      rcases mem_posStep_iff.mp hf with ⟨sr, hsr, hFire⟩ | hOld
      · rcases fireRule_sound hFire with ⟨σ, hApp, rfl⟩
        exact hQClosed sr hsr σ (hApp.mono_anti (fun x hx ↦ hInit x hx) Set.Subset.rfl)
      · exact hInit f hOld

/-- Least-fixpoint theorem for `gammaBounded` on range-restricted policies: whenever
`gammaBounded fuel p negFacts = some res`, `{f | f ∈ res}` is the least set of ground facts closed
under all rules of `p` relative to `{g | g ∈ negFacts}`. -/
theorem gammaBounded_isLeastFixpoint {fuel : ℕ} {p : Policy} {negFacts res : List Fact}
    (hRR : ∀ sr ∈ p, Rule.isRangeRestricted sr.1 = true)
    (hGamma : gammaBounded fuel p negFacts = some res) :
    (∀ sr ∈ p, ∀ σ : String → Fact,
      Rule.Applicable {f | f ∈ res} {g | g ∈ negFacts} σ sr.1 →
        Atom.subst σ sr.1.head ∈ res) ∧
    (∀ Q : Set Fact,
      (∀ sr ∈ p, ∀ σ : String → Fact,
        Rule.Applicable Q {g | g ∈ negFacts} σ sr.1 → Atom.subst σ sr.1.head ∈ Q) →
      ∀ f ∈ res, f ∈ Q) := by
  rcases gammaBoundedAux_fixpoint hGamma with ⟨hClosed, hLeast⟩
  refine ⟨fun sr hsr σ hApp ↦ hClosed sr hsr _ (fireRule_complete (hRR sr hsr) hApp),
    fun Q hQClosed ↦ hLeast Q (fun _ hf ↦ nomatch hf) hQClosed⟩

/-- Boolean check that two lists of ground facts have the exact same set of elements. -/
@[expose] def factListEquiv (l₁ l₂ : List Fact) : Bool :=
  (l₁.all fun f ↦ factMem f l₂) && (l₂.all fun f ↦ factMem f l₁)

/-- `factListEquiv l₁ l₂ = true` holds iff `l₁` and `l₂` have identical element membership. -/
@[simp] theorem factListEquiv_eq_true_iff (l₁ l₂ : List Fact) :
    factListEquiv l₁ l₂ = true ↔ ∀ f, f ∈ l₁ ↔ f ∈ l₂ := by
  simp only [factListEquiv, Bool.and_eq_true, List.all_eq_true, factMem_eq_true_iff]
  exact ⟨fun ⟨h₁, h₂⟩ f ↦ ⟨h₁ f, h₂ f⟩, fun h ↦ ⟨fun f hf ↦ (h f).mp hf, fun f hf ↦ (h f).mpr hf⟩⟩

/-- Outer Van Gelder alternating-fixpoint loop iterating `I ↦ gammaBounded bound p =<<
gammaBounded bound p I` for at most `rounds` iterations and returning `[errorFact]` on overflow. -/
@[expose] def wfsEvalAux (bound : ℕ) (p : Policy) : ℕ → List Fact → List Fact
  | 0, _ => [errorFact]
  | rounds + 1, current =>
    match gammaBounded bound p current with
    | none => [errorFact]
    | some over =>
      match gammaBounded bound p over with
      | none => [errorFact]
      | some next =>
        if factListEquiv next current then current
        else wfsEvalAux bound p rounds next

/-- Bounded Van Gelder alternating-fixpoint evaluator for Slick policies: returns `[errorFact]` if
any rule fails `Rule.isRangeRestricted` or if evaluation exceeds `bound` inner or outer steps, and
otherwise returns the stabilized list of well-founded true facts. -/
@[expose] def wfsEval (bound : ℕ) (p : Policy) : List Fact :=
  if !(p.all fun sr ↦ Rule.isRangeRestricted sr.1) then [errorFact]
  else wfsEvalAux bound p bound []

/-! ### General Properties of `wfsEval` and Validity Helpers -/

/-- With bound `0`, `wfsEval 0 p` overflows immediately to `[errorFact]` for every policy `p`. -/
@[simp] theorem wfsEval_zero (p : Policy) : wfsEval 0 p = [errorFact] := by
  simp [wfsEval, wfsEvalAux]

/-- Policy validity under `wfsEval bound` holds when `errorFact ∉ wfsEval bound p`. -/
theorem slickValid_wfsEval_of_not_mem {bound : ℕ} {p : Policy}
    (h : errorFact ∉ wfsEval bound p) : slickValid (wfsEval bound) p :=
  slickValid_iff_not_mem.mpr h

/-- Any policy whose evaluation contains `errorFact` is invalid. -/
theorem not_slickValid_of_mem_error {eval : Policy → List Fact} {p : Policy}
    (h : errorFact ∈ eval p) : ¬ slickValid eval p :=
  fun hVal ↦ slickValid_iff_not_mem.mp hVal h

/-- Any policy evaluating to `[errorFact]` (such as on bound overflow) is invalid. -/
theorem not_slickValid_of_eval_eq_error {eval : Policy → List Fact} {p : Policy}
    (h : eval p = [errorFact]) : ¬ slickValid eval p :=
  not_slickValid_of_mem_error (by rw [h]; exact List.mem_singleton_self errorFact)

/-- Any policy evaluating to the empty truth list `[]` is valid. -/
theorem slickValid_of_eval_eq_nil {eval : Policy → List Fact} {p : Policy}
    (h : eval p = []) : slickValid eval p :=
  slickValid_iff_not_mem.mpr (by rw [h]; exact List.not_mem_nil)

/-- No policy is valid under `wfsEval 0`. -/
theorem not_slickValid_wfsEval_zero (p : Policy) : ¬ slickValid (wfsEval 0) p :=
  not_slickValid_of_eval_eq_error (wfsEval_zero p)

private theorem wfsEvalAux_stabilizes_of_error_not_mem {bound : ℕ} {p : Policy} :
    ∀ {rounds : ℕ} {current : List Fact},
      errorFact ∉ wfsEvalAux bound p rounds current →
      ∃ over next : List Fact,
        gammaBounded bound p (wfsEvalAux bound p rounds current) = some over ∧
        gammaBounded bound p over = some next ∧
        (∀ f, f ∈ next ↔ f ∈ wfsEvalAux bound p rounds current)
  | 0, _, h => absurd (List.mem_singleton_self errorFact) h
  | rounds + 1, current, h => by
    simp only [wfsEvalAux] at h ⊢
    cases hOver : gammaBounded bound p current with
    | none => simp [hOver] at h
    | some over =>
      simp only [hOver] at h ⊢
      cases hNext : gammaBounded bound p over with
      | none => simp [hNext] at h
      | some next =>
        simp only [hNext] at h ⊢
        split
        · rename_i hEq
          exact ⟨over, next, hOver, hNext, (factListEquiv_eq_true_iff next current).mp hEq⟩
        · rename_i hNe
          simp only [hNe] at h
          exact wfsEvalAux_stabilizes_of_error_not_mem h

/-- Every policy valid under `wfsEval bound` consists entirely of range-restricted rules and
stabilizes at an exact alternating fixpoint of `gammaBounded bound p`. -/
theorem wfsEval_fixpoint_of_slickValid {bound : ℕ} {p : Policy}
    (hValid : slickValid (wfsEval bound) p) :
    (∀ sr ∈ p, Rule.isRangeRestricted sr.1 = true) ∧
    ∃ over next : List Fact,
      gammaBounded bound p (wfsEval bound p) = some over ∧
      gammaBounded bound p over = some next ∧
      (∀ f, f ∈ next ↔ slickTruth (wfsEval bound) p f) := by
  have hNoErr : errorFact ∉ wfsEval bound p := slickValid_iff_not_mem.mp hValid
  simp only [wfsEval] at hNoErr ⊢
  cases hRR : (p.all fun sr ↦ Rule.isRangeRestricted sr.1)
  · simp [hRR] at hNoErr
  · simp only [hRR, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hNoErr ⊢
    rcases wfsEvalAux_stabilizes_of_error_not_mem hNoErr with ⟨over, next, hOver, hNext, hEq⟩
    refine ⟨List.all_eq_true.mp hRR, over, next, hOver, hNext, fun f ↦ ?_⟩
    rw [slickTruth_iff]
    simp [wfsEval, hRR, hEq f]

/-- Boolean witness that `wfsEvalAux bound p rounds current` terminates by alternating-fixpoint
stabilization rather than exhausting `bound` or `rounds`. -/
@[expose] def wfsAuxStabilizes (bound : ℕ) (p : Policy) : ℕ → List Fact → Bool
  | 0, _ => false
  | rounds + 1, current =>
    match gammaBounded bound p current with
    | none => false
    | some over =>
      match gammaBounded bound p over with
      | none => false
      | some next =>
        if factListEquiv next current then true
        else wfsAuxStabilizes bound p rounds next

/-- Boolean witness that `wfsEval bound p` consists of range-restricted rules and stabilizes at
an alternating fixpoint within `bound` steps and rounds. -/
@[expose] def wfsStabilizes (bound : ℕ) (p : Policy) : Bool :=
  (p.all fun sr ↦ Rule.isRangeRestricted sr.1) && wfsAuxStabilizes bound p bound []

private theorem gammaBoundedAux_mono_fuel {p : Policy} {negFacts : List Fact} :
    ∀ {f₁ f₂ : ℕ} {posFacts res : List Fact},
      f₁ ≤ f₂ → gammaBoundedAux p negFacts f₁ posFacts = some res →
      gammaBoundedAux p negFacts f₂ posFacts = some res
  | 0, _, _, _, _, h => by simp [gammaBoundedAux] at h
  | _ + 1, 0, _, _, hle, _ => by omega
  | f₁ + 1, f₂ + 1, posFacts, res, hle, h => by
    simp only [gammaBoundedAux] at h ⊢
    split at h
    · simp_all
    · rename_i hne
      simp only [hne]
      exact gammaBoundedAux_mono_fuel (Nat.le_of_succ_le_succ hle) h

/-- Monotonicity of `gammaBounded` in the step fuel: once `gammaBounded f₁ p negFacts` stabilizes
at `some res`, every larger fuel `f₂ ≥ f₁` returns `some res`. -/
theorem gammaBounded_mono_fuel {f₁ f₂ : ℕ} {p : Policy} {negFacts res : List Fact}
    (hle : f₁ ≤ f₂) (h : gammaBounded f₁ p negFacts = some res) :
    gammaBounded f₂ p negFacts = some res :=
  gammaBoundedAux_mono_fuel hle h

private theorem wfsEvalAux_mono_bound {b₁ b₂ : ℕ} {p : Policy} (hb : b₁ ≤ b₂) :
    ∀ {r₁ r₂ : ℕ} {current : List Fact},
      r₁ ≤ r₂ → wfsAuxStabilizes b₁ p r₁ current = true →
      wfsEvalAux b₂ p r₂ current = wfsEvalAux b₁ p r₁ current
  | 0, _, _, _, h => by simp [wfsAuxStabilizes] at h
  | _ + 1, 0, _, hle, _ => by omega
  | r₁ + 1, r₂ + 1, current, hle, h => by
    simp only [wfsAuxStabilizes, wfsEvalAux] at h ⊢
    cases hOver : gammaBounded b₁ p current with
    | none => simp [hOver] at h
    | some over =>
      simp only [hOver] at h ⊢
      rw [gammaBounded_mono_fuel hb hOver]
      dsimp only
      cases hNext : gammaBounded b₁ p over with
      | none => simp [hNext] at h
      | some next =>
        simp only [hNext] at h ⊢
        rw [gammaBounded_mono_fuel hb hNext]
        dsimp only
        split at h
        · rename_i hEq; simp only [hEq, ↓reduceIte]
        · rename_i hNe
          simp only [hNe, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact wfsEvalAux_mono_bound hb (Nat.le_of_succ_le_succ hle) h

/-- Monotonicity of `wfsEval` in the step bound: once `wfsEval b₁ p` stabilizes at an alternating
fixpoint (`wfsStabilizes b₁ p = true`), every larger bound `b₂ ≥ b₁` yields the identical list. -/
theorem wfsEval_eq_of_le {b₁ b₂ : ℕ} {p : Policy} (hle : b₁ ≤ b₂)
    (hStab : wfsStabilizes b₁ p = true) : wfsEval b₂ p = wfsEval b₁ p := by
  simp only [wfsStabilizes, Bool.and_eq_true] at hStab
  simp only [wfsEval, hStab.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact wfsEvalAux_mono_bound hle hle hStab.2

/-! ### Formal Verification of Illustrative Benchmark Policies -/

/-- Ground Slick fact `bob reads data1`. -/
@[expose] def bobReadsData1 : Fact := .node [.leaf "bob", .leaf "reads", .leaf "data1"]

/-- Ground Slick fact `amy says error`. -/
@[expose] def amySaysError : Fact := .node [.leaf "amy", .leaf "says", errorFact]

/-- Ground Slick fact `bob says (bob reads data1)`. -/
@[expose] def bobSaysBobReadsData1 : Fact := .node [.leaf "bob", .leaf "says", bobReadsData1]

/-- First illustrative Slick policy: `error if bob reads data1.` -/
@[expose] def egPolicy1 : Policy :=
  [groundSafeRule errorFact [(.pos, .trueAtom (Fact.toAtom bobReadsData1))]]

/-- Evaluating `egPolicy1` under `wfsEval 10` yields no truths (`[]`). -/
theorem wfsEval_egPolicy1 : wfsEval 10 egPolicy1 = [] := by decide

/-- No fact is true in `egPolicy1` under `wfsEval 10`. -/
theorem not_slickTruth_egPolicy1 (f : Fact) : ¬ slickTruth (wfsEval 10) egPolicy1 f := by
  rw [slickTruth_iff, wfsEval_egPolicy1]
  exact List.not_mem_nil

/-- Policy `egPolicy1` (`error if bob reads data1.`) is valid under `wfsEval 10`. -/
theorem slickValid_egPolicy1 : slickValid (wfsEval 10) egPolicy1 :=
  slickValid_of_eval_eq_nil wfsEval_egPolicy1

/-- Second illustrative Slick policy: `error if not bob reads data1.` -/
@[expose] def egPolicy2 : Policy :=
  [groundSafeRule errorFact [(.neg, .trueAtom (Fact.toAtom bobReadsData1))]]

/-- Evaluating `egPolicy2` under `wfsEval 10` derives `[errorFact]`. -/
theorem wfsEval_egPolicy2 : wfsEval 10 egPolicy2 = [errorFact] := by decide

/-- Exact truth characterization for `egPolicy2`: `errorFact` is its unique true fact. -/
theorem slickTruth_egPolicy2_iff (f : Fact) :
    slickTruth (wfsEval 10) egPolicy2 f ↔ f = errorFact := by
  rw [slickTruth_iff, wfsEval_egPolicy2, List.mem_singleton]

/-- Policy `egPolicy2` (`error if not bob reads data1.`) is invalid under `wfsEval 10`. -/
theorem not_slickValid_egPolicy2 : ¬ slickValid (wfsEval 10) egPolicy2 :=
  not_slickValid_of_eval_eq_error wfsEval_egPolicy2

/-- Third illustrative Slick policy: `error and amy says error if bob reads data1.` -/
@[expose] def egPolicy3 : Policy :=
  [groundSafeRule errorFact [(.pos, .trueAtom (Fact.toAtom bobReadsData1))],
   groundSafeRule amySaysError [(.pos, .trueAtom (Fact.toAtom bobReadsData1))]]

/-- Evaluating `egPolicy3` under `wfsEval 10` yields no truths (`[]`). -/
theorem wfsEval_egPolicy3 : wfsEval 10 egPolicy3 = [] := by decide

/-- No fact is true in `egPolicy3` under `wfsEval 10`. -/
theorem not_slickTruth_egPolicy3 (f : Fact) : ¬ slickTruth (wfsEval 10) egPolicy3 f := by
  rw [slickTruth_iff, wfsEval_egPolicy3]
  exact List.not_mem_nil

/-- Policy `egPolicy3` (`error and amy says error if bob reads data1.`) is valid under
`wfsEval 10`. -/
theorem slickValid_egPolicy3 : slickValid (wfsEval 10) egPolicy3 :=
  slickValid_of_eval_eq_nil wfsEval_egPolicy3

/-- Fourth illustrative Slick policy: `bob reads data1 and bob says (bob reads data1).` -/
@[expose] def egPolicy4 : Policy :=
  [groundSafeRule bobReadsData1 [], groundSafeRule bobSaysBobReadsData1 []]

/-- Evaluating `egPolicy4` under `wfsEval 10` yields `[bobReadsData1, bobSaysBobReadsData1]`. -/
theorem wfsEval_egPolicy4 :
    wfsEval 10 egPolicy4 = [bobReadsData1, bobSaysBobReadsData1] := by decide

/-- `bobReadsData1` is true in `egPolicy4` under `wfsEval 10`. -/
theorem slickTruth_egPolicy4_bobReadsData1 :
    slickTruth (wfsEval 10) egPolicy4 bobReadsData1 := by decide

/-- `bobSaysBobReadsData1` is true in `egPolicy4` under `wfsEval 10`. -/
theorem slickTruth_egPolicy4_bobSaysBobReadsData1 :
    slickTruth (wfsEval 10) egPolicy4 bobSaysBobReadsData1 := by decide

/-- Exact truth-set characterization for `egPolicy4` under `wfsEval 10`. -/
theorem slickTruth_egPolicy4_iff (f : Fact) :
    slickTruth (wfsEval 10) egPolicy4 f ↔ f = bobReadsData1 ∨ f = bobSaysBobReadsData1 := by
  rw [slickTruth_iff, wfsEval_egPolicy4]
  simp

/-- Policy `egPolicy4` (`bob reads data1 and bob says (bob reads data1).`) is valid under
`wfsEval 10`. -/
theorem slickValid_egPolicy4 : slickValid (wfsEval 10) egPolicy4 := by decide

/-- Fifth illustrative Slick policy combining `egPolicy4` and `egPolicy3`. -/
@[expose] def egPolicy5 : Policy := egPolicy4 ++ egPolicy3

/-- Evaluating `egPolicy5` under `wfsEval 10` derives all four illustrative facts. -/
theorem wfsEval_egPolicy5 :
    wfsEval 10 egPolicy5 =
      [bobReadsData1, bobSaysBobReadsData1, errorFact, amySaysError] := by decide

/-- `errorFact` is true in `egPolicy5` under `wfsEval 10`. -/
theorem slickTruth_egPolicy5_error : slickTruth (wfsEval 10) egPolicy5 errorFact := by decide

/-- `amySaysError` is true in `egPolicy5` under `wfsEval 10`. -/
theorem slickTruth_egPolicy5_amySaysError :
    slickTruth (wfsEval 10) egPolicy5 amySaysError := by decide

/-- `bobReadsData1` is true in `egPolicy5` under `wfsEval 10`. -/
theorem slickTruth_egPolicy5_bobReadsData1 :
    slickTruth (wfsEval 10) egPolicy5 bobReadsData1 := by decide

/-- `bobSaysBobReadsData1` is true in `egPolicy5` under `wfsEval 10`. -/
theorem slickTruth_egPolicy5_bobSaysBobReadsData1 :
    slickTruth (wfsEval 10) egPolicy5 bobSaysBobReadsData1 := by decide

/-- Exact truth-set characterization for `egPolicy5` under `wfsEval 10`. -/
theorem slickTruth_egPolicy5_iff (f : Fact) :
    slickTruth (wfsEval 10) egPolicy5 f ↔
      f = bobReadsData1 ∨ f = bobSaysBobReadsData1 ∨ f = errorFact ∨ f = amySaysError := by
  rw [slickTruth_iff, wfsEval_egPolicy5]
  simp

/-- Policy `egPolicy5` (`egPolicy4 ++ egPolicy3`) is invalid under `wfsEval 10`. -/
theorem not_slickValid_egPolicy5 : ¬ slickValid (wfsEval 10) egPolicy5 := by decide

/-! ### Non-Stratified Cyclic Negation (`a. c if not c.`) -/

/-- Non-stratified Slick policy `a. c if not c.` demonstrating three-valued robustness under cyclic
negation (`a` evaluates to true while `c` is unknown and hence not true). -/
@[expose] def cyclicNegPolicy : Policy :=
  [groundSafeRule (.leaf "a") [],
   groundSafeRule (.leaf "c") [(.neg, .trueAtom (litAtom "c"))]]

/-- Evaluating `cyclicNegPolicy` under `wfsEval 10` yields `[.leaf "a"]`. -/
theorem wfsEval_cyclicNegPolicy : wfsEval 10 cyclicNegPolicy = [.leaf "a"] := by decide

/-- Ground fact `.leaf "a"` survives cyclic negation on `"c"` and is true in `cyclicNegPolicy`. -/
theorem slickTruth_cyclicNegPolicy_a :
    slickTruth (wfsEval 10) cyclicNegPolicy (.leaf "a") := by decide

/-- Ground fact `.leaf "c"` has unknown three-valued status in `cyclicNegPolicy` and is therefore
not true. -/
theorem not_slickTruth_cyclicNegPolicy_c :
    ¬ slickTruth (wfsEval 10) cyclicNegPolicy (.leaf "c") := by decide

/-- Policy `cyclicNegPolicy` (`a. c if not c.`) is valid under `wfsEval 10`. -/
theorem slickValid_cyclicNegPolicy : slickValid (wfsEval 10) cyclicNegPolicy := by decide

/-! ### Non-Terminating Recursive Inference (`f X if X. x.`) -/

/-- Nesting depth of a ground Slick fact rose tree (`0` on leaves, `1 + max child depth` on
internal nodes). -/
@[expose] def Fact.depth : Fact → ℕ
  | .leaf _ => 0
  | .node l => 1 + depthList l
where
  /-- Maximum `Fact.depth` across a list of child facts. -/
  depthList : List Fact → ℕ
    | [] => 0
    | f :: fs => max (Fact.depth f) (depthList fs)

private theorem exists_max_depth_mem :
    ∀ {l : List Fact}, l ≠ [] → ∃ m ∈ l, ∀ g ∈ l, Fact.depth g ≤ Fact.depth m
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_singleton_self x, fun _ hg ↦ by rw [List.mem_singleton.mp hg]⟩
  | x :: y :: ys, _ => by
    rcases exists_max_depth_mem (List.cons_ne_nil y ys) with ⟨m, hm, hmax⟩
    by_cases hxm : Fact.depth m ≤ Fact.depth x
    · exact ⟨x, List.mem_cons_self, fun g hg ↦ by
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact le_rfl
        · exact le_trans (hmax g hg') hxm⟩
    · exact ⟨m, List.mem_cons_of_mem x hm, fun g hg ↦ by
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact le_of_not_ge hxm
        · exact hmax g hg'⟩

/-- Non-terminating recursive Slick policy `f X if X. x.` generating arbitrarily deep terms
`f (f (... (f x) ...))`. -/
@[expose] def infiniteChainPolicy : Policy :=
  [mkSafeRule ⟨.node [litAtom "f", varAtom "X"], [(.pos, .trueAtom (varAtom "X"))]⟩,
   groundSafeRule (.leaf "x") []]

private theorem posStep_infiniteChainPolicy_length_lt (negFacts posFacts : List Fact) :
    posFacts.length < (posStep infiniteChainPolicy negFacts posFacts).length := by
  let rStep : SafeRule :=
    mkSafeRule ⟨.node [litAtom "f", varAtom "X"], [(.pos, .trueAtom (varAtom "X"))]⟩
  let rBase : SafeRule := groundSafeRule (.leaf "x") []
  by_cases hx : (.leaf "x" : Fact) ∈ posFacts
  · rcases exists_max_depth_mem (List.ne_nil_of_mem hx) with ⟨m, hm, hmax⟩
    have hRR : Rule.isRangeRestricted rStep.1 = true := by decide
    have hApp : Rule.Applicable {g | g ∈ posFacts} {g | g ∈ negFacts} (fun _ ↦ m) rStep.1 := by
      rw [Rule.applicable_iff]; intro sc hsc
      simp only [rStep, mkSafeRule_val, List.mem_singleton] at hsc; subst hsc; simpa using hm
    have hFire := fireRule_complete hRR hApp
    simp only [rStep, mkSafeRule_val, Atom.subst_node, List.map, litAtom_eq, Atom.subst_lit,
      varAtom_eq, Atom.subst_var] at hFire
    have hNotMem : (.node [.leaf "f", m] : Fact) ∉ posFacts := fun hMem ↦ by
      have hLe := hmax (.node [.leaf "f", m]) hMem
      have hDepth : Fact.depth (.node [.leaf "f", m]) = 1 + Fact.depth m := by
        simp [Fact.depth, Fact.depth.depthList]
      omega
    exact length_lt_posStep_of_fireRule (sr := rStep) (by simp [infiniteChainPolicy, rStep])
      hFire hNotMem
  · have hRR : Rule.isRangeRestricted rBase.1 = true := by decide
    have hApp : Rule.Applicable {g | g ∈ posFacts} {g | g ∈ negFacts}
        (fun _ ↦ errorFact) rBase.1 := by
      rw [Rule.applicable_iff]; intro _ hsc; simp [rBase] at hsc
    have hFire := fireRule_complete hRR hApp
    simp only [rBase, groundSafeRule_val, Atom.subst_toAtom] at hFire
    exact length_lt_posStep_of_fireRule (sr := rBase) (by simp [infiniteChainPolicy, rBase])
      hFire hx

private theorem gammaBoundedAux_infiniteChainPolicy (negFacts : List Fact) :
    ∀ (fuel : ℕ) (posFacts : List Fact),
      gammaBoundedAux infiniteChainPolicy negFacts fuel posFacts = none
  | 0, _ => rfl
  | fuel + 1, posFacts => by
    have hNe : ((posStep infiniteChainPolicy negFacts posFacts).length == posFacts.length) =
        false :=
      beq_eq_false_iff_ne.mpr
        (Nat.ne_of_gt (posStep_infiniteChainPolicy_length_lt negFacts posFacts))
    simp [gammaBoundedAux, hNe, gammaBoundedAux_infiniteChainPolicy negFacts fuel]

/-- For every inference bound `b : ℕ`, `infiniteChainPolicy` (`f X if X. x.`) exceeds the bound and
evaluates to `[errorFact]`. -/
theorem wfsEval_infiniteChainPolicy (b : ℕ) :
    wfsEval b infiniteChainPolicy = [errorFact] := by
  have hRR : (infiniteChainPolicy.all fun sr ↦ Rule.isRangeRestricted sr.1) = true := by decide
  cases b with
  | zero => exact wfsEval_zero infiniteChainPolicy
  | succ k =>
    have hGamma : gammaBounded (k + 1) infiniteChainPolicy [] = none :=
      gammaBoundedAux_infiniteChainPolicy [] (k + 1) []
    simp [wfsEval, hRR, wfsEvalAux, hGamma]

/-- For every inference bound `b : ℕ`, `infiniteChainPolicy` (`f X if X. x.`) is invalid under
`wfsEval b`. -/
theorem not_slickValid_infiniteChainPolicy (b : ℕ) :
    ¬ slickValid (wfsEval b) infiniteChainPolicy :=
  not_slickValid_of_eval_eq_error (wfsEval_infiniteChainPolicy b)

end Papers.arxiv_2502_00138
