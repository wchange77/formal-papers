module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Lopes Soares, "A Deductive
   Verification Framework For Higher Order Programs", arXiv:2011.14044,
   https://arxiv.org/abs/2011.14044. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_14044.Pipeline

/-!
# Bidirectional Semantic Preservation for Full Appendix E Defunctionalization

Completes the semantic preservation metatheory of `Papers.arxiv_2011_14044.Pipeline` for the
full Appendix E defunctionalization compiler (`main.tex:265-374, 644-793`):

* Higher-order/first-order value correspondence `ValRelWith` / `ValRel` (supporting floats,
  `n`-tuples, ADTs, records, closures, and recursive closures `recClosure`) and environment
  correspondence `EnvRelOnWith` / `EnvRelOn`.
* Pattern-matching soundness/completeness (`matchPattern_rel_sound`, `matchPattern_rel_complete`)
  and bidirectional big-step simulation (`defunc_sound_with`, `defunc_sound`,
  `defunc_complete_with`, `defunc_complete`, `defuncExpr_int_iff`).

## Main definitions

* `Papers.arxiv_2011_14044.ValRelWith`, `ValRel`, `ValRelListWith`: Value correspondence.
* `Papers.arxiv_2011_14044.EnvRelOnWith`, `EnvRelOn`: Environment correspondence.

## Main results

* `Papers.arxiv_2011_14044.defunc_sound_with`, `defunc_sound`: Forward simulation.
* `Papers.arxiv_2011_14044.defunc_complete_with`, `defunc_complete`: Backward simulation.
* `Papers.arxiv_2011_14044.defuncExpr_int_iff`: End-to-end closed integer equivalence.
-/

public section

namespace Papers.arxiv_2011_14044

/-! ### Value Correspondence (`ValRelWith`), Environment Invariants, and Helpers -/

mutual
  /-- Value correspondence `ValRelWith tbl Δ hv fv` connecting higher-order values (`HOVal`) to
  defunctionalized first-order values (`FOVal`) relative to `ApplyTable` `tbl` and `TypeEnv`
  `Δ`. -/
  inductive ValRelWith (tbl : ApplyTable) (Δ : TypeEnv) : HOVal → FOVal → Prop where
    /-- Unit values correspond. -/
    | unit : ValRelWith tbl Δ .unit .unit
    /-- Integer values correspond. -/
    | int (n : ℤ) : ValRelWith tbl Δ (.int n) (.int n)
    /-- Boolean values correspond. -/
    | bool (b : Bool) : ValRelWith tbl Δ (.bool b) (.bool b)
    /-- Floating-point (rational) values correspond. -/
    | float (q : ℚ) : ValRelWith tbl Δ (.float q) (.float q)
    /-- List values correspond pointwise. -/
    | list {hvs : List HOVal} {fvs : List FOVal} (hlen : hvs.length = fvs.length)
        (hrel : ∀ (i : ℕ) (hi : i < hvs.length),
          ValRelWith tbl Δ hvs[i] (fvs[i]'(hlen ▸ hi))) :
        ValRelWith tbl Δ (.list hvs) (.list fvs)
    /-- Pair values correspond componentwise. -/
    | pair {hv₁ hv₂ : HOVal} {fv₁ fv₂ : FOVal}
        (h₁ : ValRelWith tbl Δ hv₁ fv₁) (h₂ : ValRelWith tbl Δ hv₂ fv₂) :
        ValRelWith tbl Δ (.pair hv₁ hv₂) (.pair fv₁ fv₂)
    /-- General `n`-tuple values correspond componentwise. -/
    | tuple {hvs : List HOVal} {fvs : List FOVal}
        (hvsRel : ValRelListWith tbl Δ hvs fvs) :
        ValRelWith tbl Δ (.tuple hvs) (.tuple fvs)
    /-- ADT constructor values correspond when tag and arguments match. -/
    | adt {c : String} {hvs : List HOVal} {fvs : List FOVal}
        (hvsRel : ValRelListWith tbl Δ hvs fvs) :
        ValRelWith tbl Δ (.adt c hvs) (.adt c fvs)
    /-- Record values correspond when field names and values match. -/
    | record {hfields : List (String × HOVal)} {ffields : List (String × FOVal)}
        (hnames : hfields.map Prod.fst = ffields.map Prod.fst)
        (hvals : ValRelListWith tbl Δ (hfields.map Prod.snd) (ffields.map Prod.snd)) :
        ValRelWith tbl Δ (.record hfields) (.record ffields)
    /-- Higher-order closure corresponds to first-order `kont` constructor backed by `tbl`. -/
    | closure {Γc : VarTypeEnv} {cenv : List (String × HOVal)} {x : String} {τ₁ τ₂ : Ty}
        {body : Expr} {tag : ℕ} {fields : List FOVal} {entry : LamEntry}
        (hfind : findEntry tbl (Δ.resolveTy τ₁, Δ.resolveTy τ₂) tag = some entry)
        (hrec : entry.recName = none)
        (hparam : entry.param = x)
        (hvars : entry.capturedVars = freeVarList (.lam x τ₁ τ₂ body))
        (htype : HasTypeWith Δ (Γc.push x (Δ.resolveTy τ₁)) body (Δ.resolveTy τ₂))
        (hdef : DefuncRelWith tbl Δ (Γc.push x (Δ.resolveTy τ₁)) body entry.body)
        (hlen : entry.capturedVars.length = fields.length)
        (hdom : ∀ y ∈ entry.capturedVars, ∀ σ, Γc.top y = some σ →
          ∃ hv fv, lookupEnv cenv y = some hv ∧
            lookupEnv (entry.capturedVars.zip fields) y = some fv)
        (henvTy : ∀ y ∈ entry.capturedVars, ∀ σ hv, Γc.top y = some σ →
          lookupEnv cenv y = some hv → ValHasTypeWith Δ hv σ)
        (henvRel : ∀ y ∈ entry.capturedVars, ∀ σ hv fv, Γc.top y = some σ →
          lookupEnv cenv y = some hv →
          lookupEnv (entry.capturedVars.zip fields) y = some fv →
          ValRelWith tbl Δ hv fv) :
        ValRelWith tbl Δ (.closure cenv x τ₁ τ₂ body)
          (.kont (Δ.resolveTy τ₁, Δ.resolveTy τ₂) tag fields)
    /-- Recursive closure corresponds to first-order `kont` constructor backed by a `let rec`
    entry in `tbl`. -/
    | recClosure {Γc : VarTypeEnv} {cenv : List (String × HOVal)} {fn x : String}
        {τ₁ τ₂ : Ty} {body : Expr} {tag : ℕ} {fields : List FOVal} {entry : LamEntry}
        (hfind : findEntry tbl (Δ.resolveTy τ₁, Δ.resolveTy τ₂) tag = some entry)
        (hrec : entry.recName = some fn)
        (hparam : entry.param = x)
        (hvars : entry.capturedVars =
          (freeVarList (.lam x τ₁ τ₂ body)).filter (fun y ↦ decide (y ≠ fn)))
        (htype : HasTypeWith Δ
          ((Γc.push fn (.arrow (Δ.resolveTy τ₁) (Δ.resolveTy τ₂))).push x (Δ.resolveTy τ₁))
          body (Δ.resolveTy τ₂))
        (hdef : DefuncRelWith tbl Δ
          ((Γc.push fn (.arrow (Δ.resolveTy τ₁) (Δ.resolveTy τ₂))).push x (Δ.resolveTy τ₁))
          body entry.body)
        (hlen : entry.capturedVars.length = fields.length)
        (hdom : ∀ y ∈ entry.capturedVars, ∀ σ, Γc.top y = some σ →
          ∃ hv fv, lookupEnv cenv y = some hv ∧
            lookupEnv (entry.capturedVars.zip fields) y = some fv)
        (henvTy : ∀ y ∈ entry.capturedVars, ∀ σ hv, Γc.top y = some σ →
          lookupEnv cenv y = some hv → ValHasTypeWith Δ hv σ)
        (henvRel : ∀ y ∈ entry.capturedVars, ∀ σ hv fv, Γc.top y = some σ →
          lookupEnv cenv y = some hv →
          lookupEnv (entry.capturedVars.zip fields) y = some fv →
          ValRelWith tbl Δ hv fv) :
        ValRelWith tbl Δ (.recClosure cenv fn x τ₁ τ₂ body)
          (.kont (Δ.resolveTy τ₁, Δ.resolveTy τ₂) tag fields)

  /-- Pointwise value correspondence on value lists. -/
  inductive ValRelListWith (tbl : ApplyTable) (Δ : TypeEnv) :
      List HOVal → List FOVal → Prop where
    | nil : ValRelListWith tbl Δ [] []
    | cons {hv : HOVal} {hvs : List HOVal} {fv : FOVal} {fvs : List FOVal}
        (h : ValRelWith tbl Δ hv fv) (hs : ValRelListWith tbl Δ hvs fvs) :
        ValRelListWith tbl Δ (hv :: hvs) (fv :: fvs)
end

/-- Value correspondence relative to `TypeEnv.empty`. -/
abbrev ValRel (tbl : ApplyTable) := ValRelWith tbl TypeEnv.empty

/-- Environment correspondence on a set of free variables `S`: every variable `y ∈ S` typed in `Γ`
binds `ValHasTypeWith`- and `ValRelWith`-related values in `env` and `foEnv`. -/
@[expose]
def EnvRelOnWith (tbl : ApplyTable) (Δ : TypeEnv) (S : Finset String) (Γ : VarTypeEnv)
    (env : List (String × HOVal)) (foEnv : List (String × FOVal)) : Prop :=
  ∀ y ∈ S, ∀ σ, Γ.top y = some σ →
    ∃ hv fv, lookupEnv env y = some hv ∧ lookupEnv foEnv y = some fv ∧
      ValHasTypeWith Δ hv σ ∧ ValRelWith tbl Δ hv fv

/-- Environment correspondence relative to `TypeEnv.empty`. -/
abbrev EnvRelOn (tbl : ApplyTable) := EnvRelOnWith tbl TypeEnv.empty

/-- Monotonicity of `EnvRelOnWith` under subset inclusion of free-variable sets. -/
theorem EnvRelOnWith.mono {tbl : ApplyTable} {Δ : TypeEnv} {S₁ S₂ : Finset String}
    {Γ : VarTypeEnv} {env : List (String × HOVal)} {foEnv : List (String × FOVal)}
    (hsub : S₁ ⊆ S₂) (h : EnvRelOnWith tbl Δ S₂ Γ env foEnv) :
    EnvRelOnWith tbl Δ S₁ Γ env foEnv :=
  fun y hy ↦ h y (hsub hy)

/-- Extending `EnvRelOnWith` with a newly bound variable `(x, hv, fv)`. -/
theorem EnvRelOnWith.extend {tbl : ApplyTable} {Δ : TypeEnv} {S : Finset String}
    {Γ : VarTypeEnv} {env : List (String × HOVal)} {foEnv : List (String × FOVal)}
    {x : String} {τ : Ty} {hv : HOVal} {fv : FOVal}
    (h : EnvRelOnWith tbl Δ (S.erase x) Γ env foEnv)
    (hvt : ValHasTypeWith Δ hv τ) (hvr : ValRelWith tbl Δ hv fv) :
    EnvRelOnWith tbl Δ S (Γ.push x τ) ((x, hv) :: env) ((x, fv) :: foEnv) := by
  intro y hy σ hσ
  by_cases hyx : y = x
  · subst hyx
    simp only [VarTypeEnv.top_push_self, Option.some.injEq] at hσ
    subst hσ
    exact ⟨hv, fv, by simp, by simp, hvt, hvr⟩
  · rw [VarTypeEnv.top_push_ne _ _ hyx] at hσ
    rcases h y (Finset.mem_erase.mpr ⟨hyx, hy⟩) σ hσ with ⟨hv', fv', h₁, h₂, ht', hr'⟩
    exact ⟨hv', fv', by simp [lookupEnv_cons_ne _ _ (Ne.symm hyx), h₁],
      by simp [lookupEnv_cons_ne _ _ (Ne.symm hyx), h₂], ht', hr'⟩

/-- Monotonicity of `EnvRelOn` under subset inclusion of free-variable sets. -/
theorem EnvRelOn.mono {tbl : ApplyTable} {S₁ S₂ : Finset String} {Γ : VarTypeEnv}
    {env : List (String × HOVal)} {foEnv : List (String × FOVal)}
    (hsub : S₁ ⊆ S₂) (h : EnvRelOn tbl S₂ Γ env foEnv) :
    EnvRelOn tbl S₁ Γ env foEnv :=
  EnvRelOnWith.mono hsub h

/-- Extending `EnvRelOn` with a newly bound variable `(x, hv, fv)`. -/
theorem EnvRelOn.extend {tbl : ApplyTable} {S : Finset String} {Γ : VarTypeEnv}
    {env : List (String × HOVal)} {foEnv : List (String × FOVal)}
    {x : String} {τ : Ty} {hv : HOVal} {fv : FOVal}
    (h : EnvRelOn tbl (S.erase x) Γ env foEnv)
    (hvt : ValHasType hv τ) (hvr : ValRel tbl hv fv) :
    EnvRelOn tbl S (Γ.push x τ) ((x, hv) :: env) ((x, fv) :: foEnv) :=
  EnvRelOnWith.extend h hvt hvr

/-- Extending `EnvRelOnWith` with a matching list of pattern-bound variables. -/
theorem EnvRelOnWith.extendMany {tbl : ApplyTable} {Δ : TypeEnv} :
    ∀ {S : Finset String} {Γ : VarTypeEnv}
      {env : List (String × HOVal)} {foEnv : List (String × FOVal)}
      {tbinds : List (String × Ty)}
      {hbinds : List (String × HOVal)} {fbinds : List (String × FOVal)}
      (hlen₁ : tbinds.length = hbinds.length)
      (hlen₂ : tbinds.length = fbinds.length),
      (∀ (i : ℕ) (hi : i < tbinds.length),
        tbinds[i].1 = (hbinds[i]'(hlen₁ ▸ hi)).1 ∧
        tbinds[i].1 = (fbinds[i]'(hlen₂ ▸ hi)).1 ∧
        ValHasTypeWith Δ (hbinds[i]'(hlen₁ ▸ hi)).2 tbinds[i].2 ∧
        ValRelWith tbl Δ (hbinds[i]'(hlen₁ ▸ hi)).2 (fbinds[i]'(hlen₂ ▸ hi)).2) →
      EnvRelOnWith tbl Δ ((tbinds.map Prod.fst).foldr (fun k s ↦ s.erase k) S) Γ env foEnv →
      EnvRelOnWith tbl Δ S (Γ.pushMany tbinds) (pushEnvMany env hbinds) (pushEnvMany foEnv fbinds)
  | _, _, _, _, [], [], [], _, _, _, h => h
  | S, Γ, env, foEnv, (x, τ) :: ts, (xh, hv) :: hs, (xf, fv) :: fs, hlen₁, hlen₂, hall, h => by
    have h0 := hall 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    rcases h0 with ⟨rfl, rfl, hvt, hvr⟩
    rw [VarTypeEnv.pushMany_cons, pushEnvMany_cons, pushEnvMany_cons]
    refine EnvRelOnWith.extendMany (by simpa using hlen₁) (by simpa using hlen₂)
      (fun i hi ↦ by
        have hi' := hall (i + 1) (by simp at hi ⊢; omega)
        simpa using hi')
      ?_
    intro z hz σ hσ
    rw [mem_foldr_finsetErase] at hz
    by_cases hzx : z = x
    · subst hzx
      simp only [VarTypeEnv.top_push_self, Option.some.injEq] at hσ
      subst hσ
      exact ⟨hv, fv, by simp, by simp, hvt, hvr⟩
    · rw [VarTypeEnv.top_push_ne _ _ hzx] at hσ
      have hz' : z ∈ ((x, τ) :: ts |>.map Prod.fst).foldr (fun k s ↦ s.erase k) S := by
        rw [mem_foldr_finsetErase]
        exact ⟨hz.1, by simp [hz.2, hzx]⟩
      rcases h z hz' σ hσ with ⟨hv', fv', h₁, h₂, hvt', hvr'⟩
      exact ⟨hv', fv', by rw [lookupEnv_cons_ne _ _ (Ne.symm hzx)]; exact h₁,
        by rw [lookupEnv_cons_ne _ _ (Ne.symm hzx)]; exact h₂, hvt', hvr'⟩

private theorem EnvRelOnWith.ho_env {tbl : ApplyTable} {Δ : TypeEnv} {S : Finset String}
    {Γ : VarTypeEnv} {env : List (String × HOVal)} {foEnv : List (String × FOVal)}
    (henv : EnvRelOnWith tbl Δ S Γ env foEnv) :
    ∀ y ∈ S, ∀ σ, Γ.top y = some σ →
      ∃ hv, lookupEnv env y = some hv ∧ ValHasTypeWith Δ hv σ := by
  intro y hy σ hσ
  rcases henv y hy σ hσ with ⟨hv, _, h₁, _, hvt, _⟩
  exact ⟨hv, h₁, hvt⟩

private theorem evalBinOp_sound {tbl : ApplyTable} {Δ : TypeEnv} {op : BinOp}
    {hv₁ hv₂ hv : HOVal} {fv₁ fv₂ : FOVal}
    (h₁ : ValRelWith tbl Δ hv₁ fv₁) (h₂ : ValRelWith tbl Δ hv₂ fv₂)
    (hop : evalBinOpHO op hv₁ hv₂ = some hv) :
    ∃ fv, evalBinOpFO op fv₁ fv₂ = some fv ∧ ValRelWith tbl Δ hv fv := by
  rw [evalBinOpHO_eq_some_iff] at hop
  rcases hop with
    ⟨rfl, a, b, rfl, rfl, rfl⟩ | ⟨rfl, a, b, rfl, rfl, rfl⟩ | ⟨rfl, a, b, rfl, rfl, rfl⟩ |
    ⟨rfl, a, b, hne, rfl, rfl, rfl⟩ | ⟨rfl, a, b, rfl, rfl, rfl⟩ | ⟨rfl, a, b, rfl, rfl, rfl⟩ |
    ⟨rfl, a, b, rfl, rfl, rfl⟩ | ⟨rfl, a, b, hne, rfl, rfl, rfl⟩ | ⟨rfl, a, b, rfl, rfl, rfl⟩ |
    ⟨rfl, a, b, rfl, rfl, rfl⟩ | ⟨rfl, a, b, rfl, rfl, rfl⟩ <;>
    cases h₁ <;> cases h₂
  · exact ⟨_, rfl, .int _⟩
  · exact ⟨_, rfl, .int _⟩
  · exact ⟨_, rfl, .int _⟩
  · exact ⟨_, evalBinOpFO_div hne, .int _⟩
  · exact ⟨_, rfl, .float _⟩
  · exact ⟨_, rfl, .float _⟩
  · exact ⟨_, rfl, .float _⟩
  · exact ⟨_, evalBinOpFO_fdiv hne, .float _⟩
  · exact ⟨_, rfl, .bool _⟩
  · exact ⟨_, rfl, .bool _⟩
  · exact ⟨_, rfl, .bool _⟩

private theorem evalBinOp_complete {tbl : ApplyTable} {Δ : TypeEnv} {op : BinOp}
    {hv₁ hv₂ : HOVal} {fv₁ fv₂ fv : FOVal}
    (h₁ : ValRelWith tbl Δ hv₁ fv₁) (h₂ : ValRelWith tbl Δ hv₂ fv₂)
    (hop : evalBinOpFO op fv₁ fv₂ = some fv) :
    ∃ hv, evalBinOpHO op hv₁ hv₂ = some hv ∧ ValRelWith tbl Δ hv fv := by
  rw [evalBinOpFO_eq_some_iff] at hop
  rcases hop with
    ⟨rfl, a, b, rfl, rfl, rfl⟩ | ⟨rfl, a, b, rfl, rfl, rfl⟩ | ⟨rfl, a, b, rfl, rfl, rfl⟩ |
    ⟨rfl, a, b, hne, rfl, rfl, rfl⟩ | ⟨rfl, a, b, rfl, rfl, rfl⟩ | ⟨rfl, a, b, rfl, rfl, rfl⟩ |
    ⟨rfl, a, b, rfl, rfl, rfl⟩ | ⟨rfl, a, b, hne, rfl, rfl, rfl⟩ | ⟨rfl, a, b, rfl, rfl, rfl⟩ |
    ⟨rfl, a, b, rfl, rfl, rfl⟩ | ⟨rfl, a, b, rfl, rfl, rfl⟩ <;>
    cases h₁ <;> cases h₂
  · exact ⟨.int _, rfl, .int _⟩
  · exact ⟨.int _, rfl, .int _⟩
  · exact ⟨.int _, rfl, .int _⟩
  · exact ⟨.int _, evalBinOpHO_div hne, .int _⟩
  · exact ⟨.float _, rfl, .float _⟩
  · exact ⟨.float _, rfl, .float _⟩
  · exact ⟨.float _, rfl, .float _⟩
  · exact ⟨.float _, evalBinOpHO_fdiv hne, .float _⟩
  · exact ⟨.bool _, rfl, .bool _⟩
  · exact ⟨.bool _, rfl, .bool _⟩
  · exact ⟨.bool _, rfl, .bool _⟩

private theorem foEvalList_vars_exists {tbl : ApplyTable} {foEnv : List (String × FOVal)}
    (xs : List String) (h : ∀ y ∈ xs, ∃ fv, lookupEnv foEnv y = some fv) :
    ∃ (fields : List FOVal) (hlen : xs.length = fields.length),
      FOEvalList tbl foEnv (xs.map FOExpr.var) fields ∧
      ∀ (i : ℕ) (hi : i < xs.length),
        lookupEnv foEnv xs[i] = some (fields[i]'(hlen ▸ hi)) := by
  induction xs with
  | nil => exact ⟨[], rfl, .nil foEnv, fun _ hi ↦ by simp at hi⟩
  | cons y ys ih =>
    rcases h y List.mem_cons_self with ⟨fv, hfv⟩
    rcases ih (fun z hz ↦ h z (List.mem_cons_of_mem y hz)) with ⟨fields, hlen, hev, hget⟩
    refine ⟨fv :: fields, by simp [hlen], .cons (.var hfv) hev, ?_⟩
    intro i hi
    cases i with
    | zero => simpa using hfv
    | succ j =>
      have hj : j < ys.length := Nat.lt_of_succ_lt_succ hi
      simpa using hget j hj

private theorem foEvalList_vars_inv {tbl : ApplyTable} {foEnv : List (String × FOVal)} :
    ∀ {xs : List String} {fields : List FOVal},
      FOEvalList tbl foEnv (xs.map FOExpr.var) fields →
      ∃ (hlen : xs.length = fields.length),
        ∀ (i : ℕ) (hi : i < xs.length),
          lookupEnv foEnv xs[i] = some (fields[i]'(hlen ▸ hi))
  | [], _, hev => by cases hev; exact ⟨rfl, fun _ hi ↦ by simp at hi⟩
  | _ :: ys, _, hev => by
      cases hev with
      | cons hhead htail =>
        cases hhead with
        | var hfv =>
          rcases foEvalList_vars_inv htail with ⟨hlen, hget⟩
          refine ⟨by simp [hlen], ?_⟩
          intro i hi
          cases i with
          | zero => simpa using hfv
          | succ j =>
            have hj : j < ys.length := Nat.lt_of_succ_lt_succ hi
            simpa using hget j hj

private theorem valRel_list_cons {tbl : ApplyTable} {Δ : TypeEnv} {hd : HOVal} {tl : List HOVal}
    {fhd : FOVal} {ftl : List FOVal}
    (hhd : ValRelWith tbl Δ hd fhd) (htl : ValRelWith tbl Δ (.list tl) (.list ftl)) :
    ValRelWith tbl Δ (.list (hd :: tl)) (.list (fhd :: ftl)) := by
  cases htl with
  | list hlen hrel =>
    refine .list (by simp [hlen]) (fun i hi ↦ ?_)
    cases i with
    | zero => simpa using hhd
    | succ j =>
      have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
      simpa using hrel j hj

private theorem valRel_list_cons_inv {tbl : ApplyTable} {Δ : TypeEnv} {hd : HOVal}
    {tl : List HOVal} {fhd : FOVal} {ftl : List FOVal}
    (h : ValRelWith tbl Δ (.list (hd :: tl)) (.list (fhd :: ftl))) :
    ValRelWith tbl Δ hd fhd ∧ ValRelWith tbl Δ (.list tl) (.list ftl) := by
  cases h with
  | list hlen hrel =>
    have hhd : ValRelWith tbl Δ hd fhd := hrel 0 (by simp)
    have hlen' : tl.length = ftl.length := Nat.succ.inj hlen
    refine ⟨hhd, .list hlen' (fun j hj ↦ ?_)⟩
    exact hrel (j + 1) (Nat.succ_lt_succ hj)

private theorem defuncRelFields_keys_vals {tbl : ApplyTable} {Δ : TypeEnv} {Γ : VarTypeEnv} :
    ∀ {fields : List (String × Expr)} {fofields : List (String × FOExpr)},
      DefuncRelFields tbl Δ Γ fields fofields →
      fields.map Prod.fst = fofields.map Prod.fst ∧
      DefuncRelList tbl Δ Γ (fields.map Prod.snd) (fofields.map Prod.snd)
  | [], _, h => by cases h; exact ⟨rfl, .nil Γ⟩
  | (_, _) :: _, _, h => by
    cases h with
    | cons he htl =>
      rcases defuncRelFields_keys_vals htl with ⟨hk, hl⟩
      exact ⟨by simp [hk], .cons he hl⟩

private theorem hoEvalList_length {env : List (String × HOVal)} :
    ∀ {es : List Expr} {vs : List HOVal}, HOEvalList env es vs → es.length = vs.length
  | [], _, h => by cases h; rfl
  | _ :: _, _, h => by cases h with | cons _ htl => simp [hoEvalList_length htl]

private theorem foEvalList_length {tbl : ApplyTable} {foEnv : List (String × FOVal)} :
    ∀ {es : List FOExpr} {vs : List FOVal}, FOEvalList tbl foEnv es vs → es.length = vs.length
  | [], _, h => by cases h; rfl
  | _ :: _, _, h => by cases h with | cons _ htl => simp [foEvalList_length htl]

private theorem lookupEnv_record_rel {tbl : ApplyTable} {Δ : TypeEnv} :
    ∀ {hfields : List (String × HOVal)} {ffields : List (String × FOVal)},
      hfields.map Prod.fst = ffields.map Prod.fst →
      ValRelListWith tbl Δ (hfields.map Prod.snd) (ffields.map Prod.snd) →
      ∀ {field : String} {hv : HOVal},
        lookupEnv hfields field = some hv →
        ∃ fv, lookupEnv ffields field = some fv ∧ ValRelWith tbl Δ hv fv
  | [], [], _, _, _, _, hlk => by simp at hlk
  | (fn₁, hv₁) :: hs, (fn₂, fv₂) :: fs, hnames, .cons hr hrest, field, hv, hlk => by
    simp only [List.map_cons, List.cons.injEq] at hnames
    rcases hnames with ⟨rfl, hnames'⟩
    by_cases hEq : fn₁ = field
    · subst hEq
      simp only [lookupEnv_cons_self, Option.some.injEq] at hlk
      subst hlk
      exact ⟨fv₂, by simp, hr⟩
    · rw [lookupEnv_cons_ne hv₁ hs hEq] at hlk
      rcases lookupEnv_record_rel hnames' hrest hlk with ⟨fv, hflk, hvr⟩
      exact ⟨fv, by rw [lookupEnv_cons_ne fv₂ fs hEq]; exact hflk, hvr⟩

private theorem lookupEnv_record_rel_rev {tbl : ApplyTable} {Δ : TypeEnv} :
    ∀ {hfields : List (String × HOVal)} {ffields : List (String × FOVal)},
      hfields.map Prod.fst = ffields.map Prod.fst →
      ValRelListWith tbl Δ (hfields.map Prod.snd) (ffields.map Prod.snd) →
      ∀ {field : String} {fv : FOVal},
        lookupEnv ffields field = some fv →
        ∃ hv, lookupEnv hfields field = some hv ∧ ValRelWith tbl Δ hv fv
  | [], [], _, _, _, _, hlk => by simp at hlk
  | (fn₁, hv₁) :: hs, (fn₂, fv₂) :: fs, hnames, .cons hr hrest, field, fv, hlk => by
    simp only [List.map_cons, List.cons.injEq] at hnames
    rcases hnames with ⟨rfl, hnames'⟩
    by_cases hEq : fn₁ = field
    · subst hEq
      simp only [lookupEnv_cons_self, Option.some.injEq] at hlk
      subst hlk
      exact ⟨hv₁, by simp, hr⟩
    · rw [lookupEnv_cons_ne fv₂ fs hEq] at hlk
      rcases lookupEnv_record_rel_rev hnames' hrest hlk with ⟨hv, hhlk, hvr⟩
      exact ⟨hv, by rw [lookupEnv_cons_ne hv₁ hs hEq]; exact hhlk, hvr⟩

private theorem valRelListWith_append {tbl : ApplyTable} {Δ : TypeEnv} :
    ∀ {hv₁ hv₂ : List HOVal} {fv₁ fv₂ : List FOVal},
      ValRelListWith tbl Δ hv₁ fv₁ → ValRelListWith tbl Δ hv₂ fv₂ →
      ValRelListWith tbl Δ (hv₁ ++ hv₂) (fv₁ ++ fv₂)
  | _, _, _, _, .nil, h₂ => h₂
  | _, _, _, _, .cons hv h₁, h₂ => .cons hv (valRelListWith_append h₁ h₂)

private theorem append_binds_rel {tbl : ApplyTable} {Δ : TypeEnv}
    {hb₁ hb₂ : List (String × HOVal)} {fb₁ fb₂ : List (String × FOVal)}
    (hlen₁ : hb₁.length = fb₁.length) (hlen₂ : hb₂.length = fb₂.length)
    (h₁ : ∀ (i : ℕ) (hi : i < hb₁.length),
      hb₁[i].1 = (fb₁[i]'(hlen₁ ▸ hi)).1 ∧
      ValRelWith tbl Δ hb₁[i].2 (fb₁[i]'(hlen₁ ▸ hi)).2)
    (h₂ : ∀ (i : ℕ) (hi : i < hb₂.length),
      hb₂[i].1 = (fb₂[i]'(hlen₂ ▸ hi)).1 ∧
      ValRelWith tbl Δ hb₂[i].2 (fb₂[i]'(hlen₂ ▸ hi)).2) :
    ∃ hlen : (hb₁ ++ hb₂).length = (fb₁ ++ fb₂).length,
      ∀ (i : ℕ) (hi : i < (hb₁ ++ hb₂).length),
        (hb₁ ++ hb₂)[i].1 = ((fb₁ ++ fb₂)[i]'(hlen ▸ hi)).1 ∧
        ValRelWith tbl Δ (hb₁ ++ hb₂)[i].2 ((fb₁ ++ fb₂)[i]'(hlen ▸ hi)).2 := by
  refine ⟨by simp [hlen₁, hlen₂], fun i hi ↦ ?_⟩
  by_cases hlt : i < hb₁.length
  · have hlt' : i < fb₁.length := hlen₁ ▸ hlt
    rw [List.getElem_append_left hlt, List.getElem_append_left hlt']
    exact h₁ i hlt
  · have hge : hb₁.length ≤ i := Nat.le_of_not_lt hlt
    have hge' : fb₁.length ≤ i := hlen₁ ▸ hge
    rw [List.getElem_append_right hge, List.getElem_append_right hge']
    simpa [hlen₁] using h₂ (i - hb₁.length) (by simp at hi; omega)

private theorem match_combine_rel {tbl : ApplyTable} {Δ : TypeEnv}
    {ho₁ ho₂ : Option (List (String × HOVal))} {fo₁ fo₂ : Option (List (String × FOVal))}
    (hnone₁ : ho₁ = none ↔ fo₁ = none) (hnone₂ : ho₂ = none ↔ fo₂ = none)
    (hsome₁ : ∀ hb₁, ho₁ = some hb₁ →
      ∃ fb₁, fo₁ = some fb₁ ∧ ∃ hlen : hb₁.length = fb₁.length,
        ∀ (i : ℕ) (hi : i < hb₁.length),
          hb₁[i].1 = (fb₁[i]'(hlen ▸ hi)).1 ∧
          ValRelWith tbl Δ hb₁[i].2 (fb₁[i]'(hlen ▸ hi)).2)
    (hsome₂ : ∀ hb₂, ho₂ = some hb₂ →
      ∃ fb₂, fo₂ = some fb₂ ∧ ∃ hlen : hb₂.length = fb₂.length,
        ∀ (i : ℕ) (hi : i < hb₂.length),
          hb₂[i].1 = (fb₂[i]'(hlen ▸ hi)).1 ∧
          ValRelWith tbl Δ hb₂[i].2 (fb₂[i]'(hlen ▸ hi)).2) :
    ((match ho₁, ho₂ with | some b₁, some b₂ => some (b₁ ++ b₂) | _, _ => none) = none ↔
     (match fo₁, fo₂ with | some b₁, some b₂ => some (b₁ ++ b₂) | _, _ => none) = none) ∧
    (∀ hb,
      (match ho₁, ho₂ with | some b₁, some b₂ => some (b₁ ++ b₂) | _, _ => none) = some hb →
      ∃ fb,
        (match fo₁, fo₂ with | some b₁, some b₂ => some (b₁ ++ b₂) | _, _ => none) = some fb ∧
        ∃ hlen : hb.length = fb.length,
          ∀ (i : ℕ) (hi : i < hb.length),
            hb[i].1 = (fb[i]'(hlen ▸ hi)).1 ∧
            ValRelWith tbl Δ hb[i].2 (fb[i]'(hlen ▸ hi)).2) := by
  cases ho₁ with
  | none =>
    have hf₁ : fo₁ = none := hnone₁.mp rfl
    simp [hf₁]
  | some hb₁ =>
    rcases hsome₁ hb₁ rfl with ⟨fb₁, hf₁, hlen₁, h₁⟩
    cases ho₂ with
    | none =>
      have hf₂ : fo₂ = none := hnone₂.mp rfl
      simp [hf₁, hf₂]
    | some hb₂ =>
      rcases hsome₂ hb₂ rfl with ⟨fb₂, hf₂, hlen₂, h₂⟩
      rw [hf₁, hf₂]
      simp only [Option.some.injEq, reduceCtorEq, iff_self, true_and]
      intro hb hEq; subst hEq
      exact ⟨fb₁ ++ fb₂, rfl, append_binds_rel hlen₁ hlen₂ h₁ h₂⟩

private theorem matchPattern_rel_aux {tbl : ApplyTable} {Δ : TypeEnv} :
    ∀ n : ℕ,
      (∀ (p : Pattern) (hv : HOVal) (fv : FOVal), sizeOf p ≤ n →
        ValRelWith tbl Δ hv fv →
        (matchPatternHO p hv = none ↔ matchPatternFO p fv = none) ∧
        (∀ hbinds, matchPatternHO p hv = some hbinds →
          ∃ fbinds, matchPatternFO p fv = some fbinds ∧
            ∃ hlen : hbinds.length = fbinds.length,
              ∀ (i : ℕ) (hi : i < hbinds.length),
                hbinds[i].1 = (fbinds[i]'(hlen ▸ hi)).1 ∧
                ValRelWith tbl Δ hbinds[i].2 (fbinds[i]'(hlen ▸ hi)).2)) ∧
      (∀ (ps : List Pattern) (hvs : List HOVal) (fvs : List FOVal), sizeOf ps ≤ n →
        ValRelListWith tbl Δ hvs fvs →
        (matchPatternHOList ps hvs = none ↔ matchPatternFOList ps fvs = none) ∧
        (∀ hbinds, matchPatternHOList ps hvs = some hbinds →
          ∃ fbinds, matchPatternFOList ps fvs = some fbinds ∧
            ∃ hlen : hbinds.length = fbinds.length,
              ∀ (i : ℕ) (hi : i < hbinds.length),
                hbinds[i].1 = (fbinds[i]'(hlen ▸ hi)).1 ∧
                ValRelWith tbl Δ hbinds[i].2 (fbinds[i]'(hlen ▸ hi)).2)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have ihP := fun p hv fv hp hrel ↦ (ih (sizeOf p) hp).1 p hv fv (Nat.le_refl _) hrel
    have ihL := fun ps hvs fvs hps hrel ↦ (ih (sizeOf ps) hps).2 ps hvs fvs (Nat.le_refl _) hrel
    refine ⟨?_, ?_⟩
    · intro p hv fv hp hrel
      cases p with
      | unit =>
        cases hrel <;> simp [matchPatternHO, matchPatternFO]
      | wildcard =>
        simp [matchPatternHO, matchPatternFO]
      | var x τ' =>
        simp only [matchPatternHO, matchPatternFO, reduceCtorEq, iff_self, Option.some.injEq,
          true_and]
        intro hb hEq; subst hEq
        refine ⟨[(x, fv)], rfl, rfl, fun i hi ↦ ?_⟩
        have : i = 0 := by simp at hi; omega
        subst this; exact ⟨rfl, hrel⟩
      | intLit k =>
        cases hrel with
        | int m => by_cases hEq : k = m <;> simp [matchPatternHO, matchPatternFO, hEq]
        | _ => simp [matchPatternHO, matchPatternFO]
      | boolLit b =>
        cases hrel with
        | bool c => by_cases hEq : b = c <;> simp [matchPatternHO, matchPatternFO, hEq]
        | _ => simp [matchPatternHO, matchPatternFO]
      | floatLit q =>
        cases hrel with
        | float r => by_cases hEq : q = r <;> simp [matchPatternHO, matchPatternFO, hEq]
        | _ => simp [matchPatternHO, matchPatternFO]
      | nil =>
        cases hrel with
        | @list hvs fvs hlen _ =>
          cases hvs with
          | nil =>
            cases fvs with
            | nil => simp [matchPatternHO, matchPatternFO]
            | cons _ _ => simp at hlen
          | cons _ _ =>
            cases fvs with
            | nil => simp at hlen
            | cons _ _ => simp [matchPatternHO, matchPatternFO]
        | _ => simp [matchPatternHO, matchPatternFO]
      | cons p₁ p₂ =>
        cases hrel with
        | @list hvs fvs hlen hrel_elem =>
          cases hvs with
          | nil =>
            cases fvs with
            | nil => simp [matchPatternHO, matchPatternFO]
            | cons _ _ => simp at hlen
          | cons hd tl =>
            cases fvs with
            | nil => simp at hlen
            | cons fhd ftl =>
              simp only [matchPatternHO, matchPatternFO]
              have r₁ := ihP p₁ hd fhd (by simp at hp; omega) (hrel_elem 0 (by simp))
              have r₂ := ihP p₂ (.list tl) (.list ftl) (by simp at hp; omega)
                (.list (Nat.succ.inj hlen) (fun j hj ↦ hrel_elem (j + 1) (Nat.succ_lt_succ hj)))
              exact match_combine_rel r₁.1 r₂.1 r₁.2 r₂.2
        | _ => simp [matchPatternHO, matchPatternFO]
      | tuple ps =>
        cases hrel with
        | pair h₁ h₂ =>
          cases ps with
          | nil => simp [matchPatternHO, matchPatternFO]
          | cons p₁ r₁ =>
            cases r₁ with
            | nil => simp [matchPatternHO, matchPatternFO]
            | cons p₂ r₂ =>
              cases r₂ with
              | cons _ _ => simp [matchPatternHO, matchPatternFO]
              | nil =>
                simp only [matchPatternHO, matchPatternFO]
                have e₁ := ihP p₁ _ _ (by simp at hp; omega) h₁
                have e₂ := ihP p₂ _ _ (by simp at hp; omega) h₂
                exact match_combine_rel e₁.1 e₂.1 e₁.2 e₂.2
        | tuple hvsRel =>
          have hps : sizeOf ps < n := by simp only [Pattern.tuple.sizeOf_spec] at hp; omega
          rcases ps with _ | ⟨p₁, _ | ⟨p₂, _ | _⟩⟩ <;>
            simpa [matchPatternHO, matchPatternFO] using ihL _ _ _ hps hvsRel
        | _ =>
          rcases ps with _ | ⟨p₁, _ | ⟨p₂, _ | _⟩⟩ <;>
            simp [matchPatternHO, matchPatternFO]
      | ctor c tyArgs ps =>
        cases hrel with
        | adt hvsRel =>
          simp only [matchPatternHO, matchPatternFO]
          split_ifs with hEq
          · exact ihL ps _ _ (by simp at hp; omega) hvsRel
          · simp
        | _ => simp [matchPatternHO, matchPatternFO]
    · intro ps hvs fvs hps hrel
      cases ps with
      | nil =>
        cases hrel <;> simp [matchPatternHOList, matchPatternFOList]
      | cons p ps' =>
        cases hrel with
        | nil => simp [matchPatternHOList, matchPatternFOList]
        | cons h₁ h₂ =>
          simp only [matchPatternHOList, matchPatternFOList]
          have r₁ := ihP p _ _ (by simp at hps; omega) h₁
          have r₂ := ihL ps' _ _ (by simp at hps; omega) h₂
          exact match_combine_rel r₁.1 r₂.1 r₁.2 r₂.2

private theorem matchPattern_rel_sound {tbl : ApplyTable} {Δ : TypeEnv}
    {p : Pattern} {hv : HOVal} {fv : FOVal} {hbinds : List (String × HOVal)}
    (hrel : ValRelWith tbl Δ hv fv) (hm : matchPatternHO p hv = some hbinds) :
    ∃ fbinds, matchPatternFO p fv = some fbinds ∧
      ∃ hlen : hbinds.length = fbinds.length,
        ∀ (i : ℕ) (hi : i < hbinds.length),
          hbinds[i].1 = (fbinds[i]'(hlen ▸ hi)).1 ∧
          ValRelWith tbl Δ hbinds[i].2 (fbinds[i]'(hlen ▸ hi)).2 :=
  ((matchPattern_rel_aux (sizeOf p)).1 p hv fv (Nat.le_refl _) hrel).2 hbinds hm

private theorem matchPattern_rel_none {tbl : ApplyTable} {Δ : TypeEnv}
    {p : Pattern} {hv : HOVal} {fv : FOVal}
    (hrel : ValRelWith tbl Δ hv fv) :
    matchPatternHO p hv = none ↔ matchPatternFO p fv = none :=
  ((matchPattern_rel_aux (sizeOf p)).1 p hv fv (Nat.le_refl _) hrel).1

private theorem matchPattern_rel_complete {tbl : ApplyTable} {Δ : TypeEnv}
    {p : Pattern} {hv : HOVal} {fv : FOVal} {fbinds : List (String × FOVal)}
    (hrel : ValRelWith tbl Δ hv fv) (hm : matchPatternFO p fv = some fbinds) :
    ∃ hbinds, matchPatternHO p hv = some hbinds ∧
      ∃ hlen : hbinds.length = fbinds.length,
        ∀ (i : ℕ) (hi : i < hbinds.length),
          hbinds[i].1 = (fbinds[i]'(hlen ▸ hi)).1 ∧
          ValRelWith tbl Δ hbinds[i].2 (fbinds[i]'(hlen ▸ hi)).2 := by
  have hneFO : matchPatternFO p fv ≠ none := by rw [hm]; simp
  have hneHO : matchPatternHO p hv ≠ none := fun h ↦
    hneFO ((matchPattern_rel_none hrel).mp h)
  cases hho : matchPatternHO p hv with
  | none => exact absurd hho hneHO
  | some hbinds =>
    rcases matchPattern_rel_sound hrel hho with ⟨fbinds', hm', hlen, hall⟩
    rw [hm] at hm'
    injection hm' with heq
    subst heq
    exact ⟨hbinds, rfl, hlen, hall⟩

private theorem closure_envRelOn {tbl : ApplyTable} {Δ : TypeEnv} {Γc : VarTypeEnv}
    {cenv : List (String × HOVal)} {x : String} {τ₁ τ₂ : Ty} {body : Expr}
    {fields : List FOVal} {entry : LamEntry}
    (hvars : entry.capturedVars = freeVarList (.lam x τ₁ τ₂ body))
    (hdom : ∀ y ∈ entry.capturedVars, ∀ σ, Γc.top y = some σ →
      ∃ hv fv, lookupEnv cenv y = some hv ∧
        lookupEnv (entry.capturedVars.zip fields) y = some fv)
    (henvTy : ∀ y ∈ entry.capturedVars, ∀ σ hv, Γc.top y = some σ →
      lookupEnv cenv y = some hv → ValHasTypeWith Δ hv σ)
    (henvRel : ∀ y ∈ entry.capturedVars, ∀ σ hv fv, Γc.top y = some σ →
      lookupEnv cenv y = some hv →
      lookupEnv (entry.capturedVars.zip fields) y = some fv →
      ValRelWith tbl Δ hv fv) :
    EnvRelOnWith tbl Δ ((freeVars body).erase x) Γc cenv (entry.capturedVars.zip fields) := by
  intro y hy σ hσ
  have hy' : y ∈ entry.capturedVars :=
    hvars.symm ▸ (mem_freeVarList_iff (.lam x τ₁ τ₂ body) y).mpr (by simpa using hy)
  rcases hdom y hy' σ hσ with ⟨hv, fv, hlk, hflk⟩
  exact ⟨hv, fv, hlk, hflk, henvTy y hy' σ hv hσ hlk, henvRel y hy' σ hv fv hσ hlk hflk⟩

private theorem recClosure_envRelOn {tbl : ApplyTable} {Δ : TypeEnv} {Γc : VarTypeEnv}
    {cenv : List (String × HOVal)} {fn x : String} {τ₁ τ₂ : Ty} {body : Expr}
    {fields : List FOVal} {entry : LamEntry}
    (hvars : entry.capturedVars =
      (freeVarList (.lam x τ₁ τ₂ body)).filter (fun y ↦ decide (y ≠ fn)))
    (hdom : ∀ y ∈ entry.capturedVars, ∀ σ, Γc.top y = some σ →
      ∃ hv fv, lookupEnv cenv y = some hv ∧
        lookupEnv (entry.capturedVars.zip fields) y = some fv)
    (henvTy : ∀ y ∈ entry.capturedVars, ∀ σ hv, Γc.top y = some σ →
      lookupEnv cenv y = some hv → ValHasTypeWith Δ hv σ)
    (henvRel : ∀ y ∈ entry.capturedVars, ∀ σ hv fv, Γc.top y = some σ →
      lookupEnv cenv y = some hv →
      lookupEnv (entry.capturedVars.zip fields) y = some fv →
      ValRelWith tbl Δ hv fv) :
    EnvRelOnWith tbl Δ (((freeVars body).erase x).erase fn) Γc cenv
      (entry.capturedVars.zip fields) := by
  intro y hy σ hσ
  have hyf : y ∈ (freeVarList (.lam x τ₁ τ₂ body)).filter (fun z ↦ decide (z ≠ fn)) := by
    simp only [List.mem_filter, decide_eq_true_eq, mem_freeVarList_iff, freeVars_lam,
      Finset.mem_erase] at hy ⊢
    exact ⟨⟨hy.2.1, hy.2.2⟩, hy.1⟩
  have hy' : y ∈ entry.capturedVars := hvars.symm ▸ hyf
  rcases hdom y hy' σ hσ with ⟨hv, fv, hlk, hflk⟩
  exact ⟨hv, fv, hlk, hflk, henvTy y hy' σ hv hσ hlk, henvRel y hy' σ hv fv hσ hlk hflk⟩

private theorem mk_valRel_closure {tbl : ApplyTable} {Δ : TypeEnv} {Γ : VarTypeEnv}
    {env : List (String × HOVal)} {foEnv : List (String × FOVal)}
    {x : String} {τ₁ τ₂ : Ty} {body : Expr} {tag : ℕ} {fields : List FOVal} {entry : LamEntry}
    (hfind : findEntry tbl (Δ.resolveTy τ₁, Δ.resolveTy τ₂) tag = some entry)
    (hrec : entry.recName = none)
    (hparam : entry.param = x)
    (hvars : entry.capturedVars = freeVarList (.lam x τ₁ τ₂ body))
    (hb : HasTypeWith Δ (Γ.push x (Δ.resolveTy τ₁)) body (Δ.resolveTy τ₂))
    (hbody : DefuncRelWith tbl Δ (Γ.push x (Δ.resolveTy τ₁)) body entry.body)
    (henv : EnvRelOnWith tbl Δ (freeVars (.lam x τ₁ τ₂ body)) Γ env foEnv)
    (hlen : (freeVarList (.lam x τ₁ τ₂ body)).length = fields.length)
    (hget : ∀ (i : ℕ) (hi : i < (freeVarList (.lam x τ₁ τ₂ body)).length),
      lookupEnv foEnv (freeVarList (.lam x τ₁ τ₂ body))[i] = some (fields[i]'(hlen ▸ hi))) :
    ValRelWith tbl Δ
      (.closure (restrictEnv (freeVarList (.lam x τ₁ τ₂ body)) env) x τ₁ τ₂ body)
      (.kont (Δ.resolveTy τ₁, Δ.resolveTy τ₂) tag fields) := by
  refine .closure hfind hrec hparam hvars hb hbody (hvars.symm ▸ hlen) ?_ ?_ ?_
  · intro y hy σ hσ
    rw [hvars] at hy
    rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
    have hyfv : (freeVarList (.lam x τ₁ τ₂ body))[i] ∈ freeVars (.lam x τ₁ τ₂ body) :=
      (mem_freeVarList_iff _ _).mp hy
    rcases henv _ hyfv σ hσ with ⟨hv, fv, hlk, hflk, _, _⟩
    have hfg := hget i hi
    rw [hflk] at hfg
    injection hfg with hfeq
    refine ⟨hv, fv, ?_, ?_⟩
    · rw [lookupEnv_restrictEnv_of_mem (freeVarList_nodup _) hy, hlk]
    · rw [hvars, lookupEnv_zip_getElem (freeVarList_nodup _) hlen i hi, ← hfeq]
  · intro y hy σ hv hσ hlk
    rw [hvars] at hy
    have hyfv := (mem_freeVarList_iff (.lam x τ₁ τ₂ body) y).mp hy
    rcases henv y hyfv σ hσ with ⟨hv', _, hlk', _, hvt, _⟩
    rw [lookupEnv_restrictEnv_of_mem (freeVarList_nodup _) hy, hlk'] at hlk
    injection hlk with heq
    exact heq ▸ hvt
  · intro y hy σ hv fv hσ hlk hflk
    rw [hvars] at hy
    rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
    have hyfv := (mem_freeVarList_iff (.lam x τ₁ τ₂ body) _).mp hy
    rcases henv _ hyfv σ hσ with ⟨hv', fv', hlk', hflk', _, hvr⟩
    rw [lookupEnv_restrictEnv_of_mem (freeVarList_nodup _) hy, hlk'] at hlk
    injection hlk with heqH
    have hfg := hget i hi
    rw [hflk'] at hfg
    injection hfg with hfeq
    rw [hvars, lookupEnv_zip_getElem (freeVarList_nodup _) hlen i hi, ← hfeq] at hflk
    injection hflk with heqF
    exact heqH ▸ heqF ▸ hvr

private theorem mk_valRel_recClosure {tbl : ApplyTable} {Δ : TypeEnv} {Γ : VarTypeEnv}
    {env : List (String × HOVal)} {foEnv : List (String × FOVal)}
    {fn x : String} {τ₁ τ₂ : Ty} {body : Expr} {tag : ℕ} {fields : List FOVal} {entry : LamEntry}
    (hfind : findEntry tbl (Δ.resolveTy τ₁, Δ.resolveTy τ₂) tag = some entry)
    (hrec : entry.recName = some fn)
    (hparam : entry.param = x)
    (hvars : entry.capturedVars =
      (freeVarList (.lam x τ₁ τ₂ body)).filter (fun y ↦ decide (y ≠ fn)))
    (hb : HasTypeWith Δ
      ((Γ.push fn (.arrow (Δ.resolveTy τ₁) (Δ.resolveTy τ₂))).push x (Δ.resolveTy τ₁))
      body (Δ.resolveTy τ₂))
    (hbody : DefuncRelWith tbl Δ
      ((Γ.push fn (.arrow (Δ.resolveTy τ₁) (Δ.resolveTy τ₂))).push x (Δ.resolveTy τ₁))
      body entry.body)
    (henv : EnvRelOnWith tbl Δ (((freeVars body).erase x).erase fn) Γ env foEnv)
    (hlen : ((freeVarList (.lam x τ₁ τ₂ body)).filter (fun y ↦ decide (y ≠ fn))).length =
      fields.length)
    (hget : ∀ (i : ℕ)
      (hi : i < ((freeVarList (.lam x τ₁ τ₂ body)).filter (fun y ↦ decide (y ≠ fn))).length),
      lookupEnv foEnv ((freeVarList (.lam x τ₁ τ₂ body)).filter (fun y ↦ decide (y ≠ fn)))[i] =
        some (fields[i]'(hlen ▸ hi))) :
    ValRelWith tbl Δ
      (.recClosure (restrictEnv ((freeVarList (.lam x τ₁ τ₂ body)).filter
        (fun y ↦ decide (y ≠ fn))) env) fn x τ₁ τ₂ body)
      (.kont (Δ.resolveTy τ₁, Δ.resolveTy τ₂) tag fields) := by
  have hnd : ((freeVarList (.lam x τ₁ τ₂ body)).filter (fun y ↦ decide (y ≠ fn))).Nodup :=
    (freeVarList_nodup _).filter _
  refine .recClosure hfind hrec hparam hvars hb hbody (hvars.symm ▸ hlen) ?_ ?_ ?_
  · intro y hy σ hσ
    rw [hvars] at hy
    rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
    have hyfv : ((freeVarList (.lam x τ₁ τ₂ body)).filter (fun y ↦ decide (y ≠ fn)))[i] ∈
        ((freeVars body).erase x).erase fn := by
      have hm := List.getElem_mem hi
      simp only [List.mem_filter, decide_eq_true_eq, mem_freeVarList_iff, freeVars_lam,
        Finset.mem_erase] at hm ⊢
      exact ⟨hm.2, hm.1.1, hm.1.2⟩
    rcases henv _ hyfv σ hσ with ⟨hv, fv, hlk, hflk, _, _⟩
    have hfg := hget i hi
    rw [hflk] at hfg
    injection hfg with hfeq
    refine ⟨hv, fv, ?_, ?_⟩
    · rw [lookupEnv_restrictEnv_of_mem hnd hy, hlk]
    · rw [hvars, lookupEnv_zip_getElem hnd hlen i hi, ← hfeq]
  · intro y hy σ hv hσ hlk
    rw [hvars] at hy
    have hyfv : y ∈ ((freeVars body).erase x).erase fn := by
      simp only [List.mem_filter, decide_eq_true_eq, mem_freeVarList_iff, freeVars_lam,
        Finset.mem_erase] at hy ⊢
      exact ⟨hy.2, hy.1.1, hy.1.2⟩
    rcases henv y hyfv σ hσ with ⟨hv', _, hlk', _, hvt, _⟩
    rw [lookupEnv_restrictEnv_of_mem hnd hy, hlk'] at hlk
    injection hlk with heq
    exact heq ▸ hvt
  · intro y hy σ hv fv hσ hlk hflk
    rw [hvars] at hy
    rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
    have hyfv : ((freeVarList (.lam x τ₁ τ₂ body)).filter (fun y ↦ decide (y ≠ fn)))[i] ∈
        ((freeVars body).erase x).erase fn := by
      have hm := List.getElem_mem hi
      simp only [List.mem_filter, decide_eq_true_eq, mem_freeVarList_iff, freeVars_lam,
        Finset.mem_erase] at hm ⊢
      exact ⟨hm.2, hm.1.1, hm.1.2⟩
    rcases henv _ hyfv σ hσ with ⟨hv', fv', hlk', hflk', _, hvr⟩
    rw [lookupEnv_restrictEnv_of_mem hnd hy, hlk'] at hlk
    injection hlk with heqH
    have hfg := hget i hi
    rw [hflk'] at hfg
    injection hfg with hfeq
    rw [hvars, lookupEnv_zip_getElem hnd hlen i hi, ← hfeq] at hflk
    injection hflk with heqF
    exact heqH ▸ heqF ▸ hvr

private theorem valHasTypeWith_recClosure {Δ : TypeEnv} {Γ : VarTypeEnv}
    {env : List (String × HOVal)} {foEnv : List (String × FOVal)} {tbl : ApplyTable}
    {fn x : String} {τ₁ τ₂ : Ty} {body : Expr}
    (hb : HasTypeWith Δ
      ((Γ.push fn (.arrow (Δ.resolveTy τ₁) (Δ.resolveTy τ₂))).push x (Δ.resolveTy τ₁))
      body (Δ.resolveTy τ₂))
    (henv : EnvRelOnWith tbl Δ (((freeVars body).erase x).erase fn) Γ env foEnv) :
    ValHasTypeWith Δ
      (.recClosure (restrictEnv ((freeVarList (.lam x τ₁ τ₂ body)).filter
        (fun y ↦ decide (y ≠ fn))) env) fn x τ₁ τ₂ body)
      (.arrow (Δ.resolveTy τ₁) (Δ.resolveTy τ₂)) := by
  have hnd : ((freeVarList (.lam x τ₁ τ₂ body)).filter (fun y ↦ decide (y ≠ fn))).Nodup :=
    (freeVarList_nodup _).filter _
  refine .recClosure hb ?_ ?_
  · intro y hy
    rcases hasTypeWith_freeVar_bound hb y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      with ⟨σ, hσ⟩
    rw [VarTypeEnv.top_push_ne _ _ (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy)),
      VarTypeEnv.top_push_ne _ _ (Finset.ne_of_mem_erase hy)] at hσ
    rcases henv y hy σ hσ with ⟨hv, _, hlk, _, _, _⟩
    have hmem : y ∈ (freeVarList (.lam x τ₁ τ₂ body)).filter (fun z ↦ decide (z ≠ fn)) := by
      simp only [List.mem_filter, decide_eq_true_eq, mem_freeVarList_iff, freeVars_lam,
        Finset.mem_erase]
      exact ⟨⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy),
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)⟩, Finset.ne_of_mem_erase hy⟩
    refine ⟨σ, hv, hσ, ?_⟩
    rw [lookupEnv_restrictEnv_of_mem hnd hmem, hlk]
  · intro y hy σ hv hσ hlk
    have hmem : y ∈ (freeVarList (.lam x τ₁ τ₂ body)).filter (fun z ↦ decide (z ≠ fn)) := by
      simp only [List.mem_filter, decide_eq_true_eq, mem_freeVarList_iff, freeVars_lam,
        Finset.mem_erase]
      exact ⟨⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy),
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)⟩, Finset.ne_of_mem_erase hy⟩
    rw [lookupEnv_restrictEnv_of_mem hnd hmem] at hlk
    rcases henv y hy σ hσ with ⟨hv', _, hlk', _, hvt, _⟩
    rw [hlk] at hlk'
    injection hlk' with heq
    exact heq ▸ hvt

/-! ### Forward and Backward Semantic Preservation (`defunc_sound_with`, `defunc_complete_with`) -/

/-- Forward simulation (soundness of defunctionalization) relative to `TypeEnv` `Δ`: every
higher-order evaluation of a well-typed expression is simulated by first-order `FOEval` on its
defunctionalized translation. -/
theorem defunc_sound_with {tbl : ApplyTable} {Δ : TypeEnv} {Γ : VarTypeEnv} {e : Expr}
    {fo : FOExpr} {τ : Ty} {env : List (String × HOVal)} {foEnv : List (String × FOVal)}
    {hv : HOVal}
    (hdef : DefuncRelWith tbl Δ Γ e fo) (ht : HasTypeWith Δ Γ e τ)
    (henv : EnvRelOnWith tbl Δ (freeVars e) Γ env foEnv) (heval : HOEval env e hv) :
    ∃ fv, FOEval tbl foEnv fo fv ∧ ValRelWith tbl Δ hv fv := by
  refine (@HOEval.rec
    (motive_1 := fun env e hv _ ↦ ∀ {Γ : VarTypeEnv} {fo : FOExpr} {τ : Ty}
      {foEnv : List (String × FOVal)},
      DefuncRelWith tbl Δ Γ e fo → HasTypeWith Δ Γ e τ →
      EnvRelOnWith tbl Δ (freeVars e) Γ env foEnv →
      ∃ fv, FOEval tbl foEnv fo fv ∧ ValRelWith tbl Δ hv fv)
    (motive_2 := fun env es hvs _ ↦ ∀ {Γ : VarTypeEnv} {fos : List FOExpr} {τs : List Ty}
      {foEnv : List (String × FOVal)},
      DefuncRelList tbl Δ Γ es fos → HasTypeList Δ Γ es τs →
      EnvRelOnWith tbl Δ (freeVarsList es) Γ env foEnv →
      ∃ fvs, FOEvalList tbl foEnv fos fvs ∧ ValRelListWith tbl Δ hvs fvs)
    (motive_3 := fun env arms sv hv _ ↦ ∀ {Γ : VarTypeEnv} {foArms : List (Pattern × FOExpr)}
      {τScr τ : Ty} {foEnv : List (String × FOVal)} {fsv : FOVal},
      ValHasTypeWith Δ sv τScr → ValRelWith tbl Δ sv fsv →
      DefuncRelArms tbl Δ Γ τScr arms foArms → HasTypeArms Δ Γ arms τScr τ →
      EnvRelOnWith tbl Δ (freeVarsArms arms) Γ env foEnv →
      ∃ fv, FOEvalMatchArms tbl foEnv foArms fsv fv ∧ ValRelWith tbl Δ hv fv)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ env e hv heval) hdef ht henv
  · intro _ Γ fo τ foEnv hdef _ _
    cases hdef; exact ⟨.unit, .unit foEnv, .unit⟩
  · intro _ x hv hlk Γ fo τ foEnv hdef ht henv
    cases hdef
    cases ht with | var htop =>
      rcases henv x (by simp) _ htop with ⟨hv', fv, hlk', hflk, _, hvr⟩
      rw [hlk] at hlk'; injection hlk' with heq; subst heq
      exact ⟨fv, .var hflk, hvr⟩
  · intro _ _ Γ fo τ foEnv hdef _ _
    cases hdef; exact ⟨.list [], .nil foEnv, .list rfl (fun _ hi ↦ by simp at hi)⟩
  · intro _ n Γ fo τ foEnv hdef _ _
    cases hdef; exact ⟨.int n, .intLit foEnv n, .int n⟩
  · intro _ b Γ fo τ foEnv hdef _ _
    cases hdef; exact ⟨.bool b, .boolLit foEnv b, .bool b⟩
  · intro _ q Γ fo τ foEnv hdef _ _
    cases hdef; exact ⟨.float q, .floatLit foEnv q, .float q⟩
  · intro _ _ _ _ _ _ _ ih₁ ih₂ Γ fo τ foEnv hdef ht henv
    cases hdef with | pair hd₁ hd₂ =>
      cases ht with | pair ht₁ ht₂ =>
        rcases ih₁ hd₁ ht₁ (henv.mono (by simp)) with ⟨fv₁, hf₁, hr₁⟩
        rcases ih₂ hd₂ ht₂ (henv.mono (by simp)) with ⟨fv₂, hf₂, hr₂⟩
        exact ⟨.pair fv₁ fv₂, .pair hf₁ hf₂, .pair hr₁ hr₂⟩
  · intro _ _ _ _ ihL Γ fo τ foEnv hdef ht henv
    cases hdef with | tuple hds =>
      cases ht with | tuple hts =>
        rcases ihL hds hts henv with ⟨fvs, hfs, hrs⟩
        exact ⟨.tuple fvs, .tuple hfs, .tuple hrs⟩
  · intro _ c tyArgs _ _ _ ihL Γ fo τ foEnv hdef ht henv
    cases hdef with | adtCtor hds =>
      cases ht with | adtCtor _ _ hts =>
        rcases ihL hds hts henv with ⟨fvs, hfs, hrs⟩
        exact ⟨.adt c fvs, .adtCtor hfs, .adt hrs⟩
  · intro env tn tyArgs fields fvals hev ihL Γ fo τ foEnv hdef ht henv
    cases hdef with | @record _ _ _ _ fofields hdfs =>
      cases ht with | record _ _ _ hts =>
        rcases defuncRelFields_keys_vals hdfs with ⟨hkeys, hdl⟩
        have henv' : EnvRelOnWith tbl Δ (freeVarsList (fields.map Prod.snd)) Γ env foEnv :=
          henv.mono (by rw [freeVars_record, freeVarsFields_eq_list])
        rcases ihL hdl hts henv' with ⟨ffvals, hffs, hrs⟩
        have hlen₁ : fields.length = fvals.length := by simpa using hoEvalList_length hev
        have hlen₂ : fofields.length = ffvals.length := by simpa using foEvalList_length hffs
        have hnames : ((fields.map Prod.fst).zip fvals).map Prod.fst =
            ((fofields.map Prod.fst).zip ffvals).map Prod.fst := by
          rw [List.map_fst_zip (by simp [hlen₁]), List.map_fst_zip (by simp [hlen₂])]
          exact hkeys
        have hsnd : ValRelListWith tbl Δ (((fields.map Prod.fst).zip fvals).map Prod.snd)
            (((fofields.map Prod.fst).zip ffvals).map Prod.snd) := by
          rw [List.map_snd_zip (by simp [hlen₁]), List.map_snd_zip (by simp [hlen₂])]
          exact hrs
        exact ⟨.record ((fofields.map Prod.fst).zip ffvals), .record hffs, .record hnames hsnd⟩
  · intro _ _ field _ _ _ hf ih Γ fo τ foEnv hdef ht henv
    cases hdef with | proj hd =>
      cases ht with | proj hte _ _ _ =>
        rcases ih hd hte henv with ⟨fv, hfv, hr⟩
        cases hr with | record hnames hvals =>
          rcases lookupEnv_record_rel hnames hvals hf with ⟨fval, hflk, hvr⟩
          exact ⟨fval, .proj hfv hflk, hvr⟩
  · intro _ _ _ _ _ _ _ _ _ hop ih₁ ih₂ Γ fo τ foEnv hdef ht henv
    cases hdef with | binOp hd₁ hd₂ =>
      cases ht with | binOp ht₁ ht₂ =>
        rcases ih₁ hd₁ ht₁ (henv.mono (by simp)) with ⟨fv₁, hf₁, hr₁⟩
        rcases ih₂ hd₂ ht₂ (henv.mono (by simp)) with ⟨fv₂, hf₂, hr₂⟩
        rcases evalBinOp_sound hr₁ hr₂ hop with ⟨fv, hfop, hvr⟩
        exact ⟨fv, .binOp hf₁ hf₂ hfop, hvr⟩
  · intro _ _ _ _ _ _ _ ih₁ ih₂ Γ fo τ foEnv hdef ht henv
    cases hdef with | cons hd₁ hd₂ =>
      cases ht with | cons ht₁ ht₂ =>
        rcases ih₁ hd₁ ht₁ (henv.mono (by simp)) with ⟨fhd, hf₁, hr₁⟩
        rcases ih₂ hd₂ ht₂ (henv.mono (by simp)) with ⟨ftl, hf₂, hr₂⟩
        cases hr₂ with | list hlen hrel =>
          exact ⟨.list (fhd :: _), .cons hf₁ hf₂, valRel_list_cons hr₁ (.list hlen hrel)⟩
  · intro _ _ _ _ _ _ _ ih₁ ih₂ Γ fo τ foEnv hdef ht henv
    cases hdef with | seq hd₁ hd₂ =>
      cases ht with | seq ht₁ ht₂ =>
        rcases ih₁ hd₁ ht₁ (henv.mono (by simp)) with ⟨fv₁, hf₁, _⟩
        rcases ih₂ hd₂ ht₂ (henv.mono (by simp)) with ⟨fv₂, hf₂, hr₂⟩
        exact ⟨fv₂, .seq hf₁ hf₂, hr₂⟩
  · intro _ _ _ _ _ _ _ he₁ _ ih₁ ih₂ Γ fo τ foEnv hdef ht henv
    cases hdef with | letIn hd₁ hd₂ =>
      cases ht with | letIn ht₁ ht₂ =>
        have hvt₁ := hoEval_preservation_with ht₁ he₁ (henv.mono (by simp)).ho_env
        rcases ih₁ hd₁ ht₁ (henv.mono (by simp)) with ⟨fv₁, hf₁, hr₁⟩
        rcases ih₂ hd₂ ht₂ ((henv.mono (by simp)).extend hvt₁ hr₁) with ⟨fv₂, hf₂, hr₂⟩
        exact ⟨fv₂, .letIn hf₁ hf₂, hr₂⟩
  · intro env fn x τ₁ τ₂ body rest v _ ihr Γ fo τ foEnv hdef ht henv
    cases hdef with | letRec hfind hrec hparam hvars _ hbody hrest =>
      cases ht with | letRec hb hr =>
        let fvs := (freeVarList (.lam x τ₁ τ₂ body)).filter (fun y ↦ decide (y ≠ fn))
        have hbound : ∀ y ∈ fvs, ∃ fv, lookupEnv foEnv y = some fv := by
          intro y hy
          have hy' : y ∈ freeVars (.letRec fn x τ₁ τ₂ body rest) := by
            simp only [fvs, List.mem_filter, decide_eq_true_eq, mem_freeVarList_iff,
              freeVars_lam, Finset.mem_erase] at hy
            simp [hy.1.1, hy.1.2, hy.2]
          rcases hasTypeWith_freeVar_bound (.letRec hb hr) y hy' with ⟨σ, hσ⟩
          rcases henv y hy' σ hσ with ⟨_, fv, _, hflk, _, _⟩
          exact ⟨fv, hflk⟩
        rcases foEvalList_vars_exists fvs hbound with ⟨fields, hlen, hflist, hget⟩
        have henvB : EnvRelOnWith tbl Δ (((freeVars body).erase x).erase fn) Γ env foEnv := by
          refine henv.mono fun y hy ↦ ?_
          simp only [Finset.mem_erase] at hy
          simp [freeVars_letRec, hy.1, hy.2.1, hy.2.2]
        have hvtRC := valHasTypeWith_recClosure hb henvB
        have hvrRC := mk_valRel_recClosure hfind hrec hparam hvars hb hbody henvB hlen hget
        rcases ihr hrest hr ((henv.mono (by intro y hy; simp [hy])).extend hvtRC hvrRC) with
          ⟨fv, hfoRest, hvr⟩
        exact ⟨fv, .letIn (.ctor hflist) hfoRest, hvr⟩
  · intro _ _ _ _ _ _ _ _ _ ihs ihn Γ fo τ foEnv hdef ht henv
    cases hdef with | matchList _ hds hdn _ =>
      cases ht with | matchList hts htn _ =>
        rcases ihs hds hts (henv.mono (by intro y hy; simp [hy])) with ⟨fs, hfs, hrs⟩
        cases hrs with | @list _ fvs hlen _ =>
          cases fvs with
          | nil =>
            rcases ihn hdn htn (henv.mono (by intro y hy; simp [hy])) with ⟨fn, hfn, hrn⟩
            exact ⟨fn, .matchNil hfs hfn, hrn⟩
          | cons _ _ => simp at hlen
  · intro _ _ _ _ _ _ _ _ _ hs _ ihs ihc Γ fo τ foEnv hdef ht henv
    cases hdef with | matchList hsTy' hds _ hdc =>
      cases ht with | matchList hts _ htc =>
        have hEqList : Ty.list _ = Ty.list _ := hasTypeWith_unique hts hsTy'
        injection hEqList with hEqElem; subst hEqElem
        have hvs := hoEval_preservation_with hts hs (henv.mono (by intro y hy; simp [hy])).ho_env
        cases hvs with | list hall =>
          have hhdTy := hall _ List.mem_cons_self
          have htlTy : ValHasTypeWith Δ (.list _) (.list _) :=
            .list (fun u hu ↦ hall u (List.mem_cons_of_mem _ hu))
          rcases ihs hds hts (henv.mono (by intro y hy; simp [hy])) with ⟨fs, hfs, hrs⟩
          cases hrs with | @list _ fvs hlen hrel =>
            cases fvs with
            | nil => simp at hlen
            | cons _ _ =>
              rcases valRel_list_cons_inv (.list hlen hrel) with ⟨hrhd, hrtl⟩
              rcases ihc hdc htc
                (((henv.mono (by intro y hy; simp [hy])).extend hhdTy hrhd).extend htlTy hrtl) with
                ⟨fc, hfc, hrc⟩
              exact ⟨fc, .matchCons hfs hfc, hrc⟩
  · intro _ _ _ _ _ hs _ ihs iha Γ fo τ foEnv hdef ht henv
    cases hdef with | matchExpr hsTy' hds hda =>
      cases ht with | matchExpr hts _ hta =>
        have hScrEq := hasTypeWith_unique hts hsTy'; subst hScrEq
        have hsv := hoEval_preservation_with hts hs (henv.mono (by simp)).ho_env
        rcases ihs hds hts (henv.mono (by simp)) with ⟨fsv, hfsv, hrs⟩
        rcases iha hsv hrs hda hta (henv.mono (by simp)) with ⟨fv, hfa, hrv⟩
        exact ⟨fv, .matchExpr hfsv hfa, hrv⟩
  · intro _ _ _ _ _ _ _ ihc iht Γ fo τ foEnv hdef ht henv
    cases hdef with | ite hdc hdt _ =>
      cases ht with | ite htc htt _ =>
        rcases ihc hdc htc (henv.mono (by intro y hy; simp [hy])) with ⟨fc, hfc, hrc⟩
        cases hrc
        rcases iht hdt htt (henv.mono (by intro y hy; simp [hy])) with ⟨ft, hft, hrt⟩
        exact ⟨ft, .iteTrue hfc hft, hrt⟩
  · intro _ _ _ _ _ _ _ ihc ihf Γ fo τ foEnv hdef ht henv
    cases hdef with | ite hdc _ hdf =>
      cases ht with | ite htc _ htf =>
        rcases ihc hdc htc (henv.mono (by intro y hy; simp [hy])) with ⟨fc, hfc, hrc⟩
        cases hrc
        rcases ihf hdf htf (henv.mono (by intro y hy; simp [hy])) with ⟨ff, hff, hrf⟩
        exact ⟨ff, .iteFalse hfc hff, hrf⟩
  · intro env x τ₁ τ₂ body Γ fo τ foEnv hdef ht henv
    cases hdef with | lam hfind hrec hparam hvars _ hbody =>
      cases ht with | lam hb =>
        have hbound : ∀ y ∈ freeVarList (.lam x τ₁ τ₂ body), ∃ fv, lookupEnv foEnv y = some fv := by
          intro y hy
          have hy' := (mem_freeVarList_iff (.lam x τ₁ τ₂ body) y).mp hy
          rcases hasTypeWith_freeVar_bound (.lam hb) y hy' with ⟨σ, hσ⟩
          rcases henv y hy' σ hσ with ⟨_, fv, _, hflk, _, _⟩
          exact ⟨fv, hflk⟩
        rcases foEvalList_vars_exists (freeVarList (.lam x τ₁ τ₂ body)) hbound with
          ⟨fields, hlen, hflist, hget⟩
        exact ⟨.kont (Δ.resolveTy τ₁, Δ.resolveTy τ₂) _ fields, .ctor hflist,
          mk_valRel_closure hfind hrec hparam hvars hb hbody henv hlen hget⟩
  · intro env x τ₁ τ₂ sp body Γ fo τ foEnv hdef ht henv
    cases hdef with | lamAnnot hfind hrec hparam hvars _ hbody =>
      cases ht with | lamAnnot hb =>
        have hbound : ∀ y ∈ freeVarList (.lam x τ₁ τ₂ body), ∃ fv, lookupEnv foEnv y = some fv := by
          intro y hy
          have hy' := (mem_freeVarList_iff (.lamAnnot x τ₁ τ₂ sp body) y).mp hy
          rcases hasTypeWith_freeVar_bound (.lamAnnot hb) y hy' with ⟨σ, hσ⟩
          rcases henv y hy' σ hσ with ⟨_, fv, _, hflk, _, _⟩
          exact ⟨fv, hflk⟩
        rcases foEvalList_vars_exists (freeVarList (.lam x τ₁ τ₂ body)) hbound with
          ⟨fields, hlen, hflist, hget⟩
        exact ⟨.kont (Δ.resolveTy τ₁, Δ.resolveTy τ₂) _ fields, .ctor hflist,
          mk_valRel_closure hfind hrec hparam hvars hb hbody henv hlen hget⟩
  · intro _ _ _ _ _ _ _ _ _ _ he₁ he₂ _ ih₁ ih₂ ihb Γ fo τ foEnv hdef ht henv
    cases hdef with | app hfnTy' hd₁ hd₂ =>
      cases ht with | app ht₁ ht₂ =>
        have hArrowEq : Ty.arrow _ _ = Ty.arrow _ _ := hasTypeWith_unique ht₁ hfnTy'
        injection hArrowEq with hDomEq hCodEq; subst hDomEq; subst hCodEq
        have hv₁Ty := hoEval_preservation_with ht₁ he₁ (henv.mono (by simp)).ho_env
        cases hv₁Ty
        have hvt₂ := hoEval_preservation_with ht₂ he₂ (henv.mono (by simp)).ho_env
        rcases ih₁ hd₁ ht₁ (henv.mono (by simp)) with ⟨fv₁, hf₁, hr₁⟩
        rcases ih₂ hd₂ ht₂ (henv.mono (by simp)) with ⟨fv₂, hf₂, hr₂⟩
        cases hr₁ with
        | closure hfind hrec hparam hvars htb hdb hlen hdom henvTy henvRel =>
          have henvB := (closure_envRelOn hvars hdom henvTy henvRel).extend hvt₂ hr₂
          rcases ihb hdb htb henvB with ⟨fv, hfb, hrb⟩
          rw [← hparam] at hfb
          exact ⟨fv, .applyCall hf₁ hf₂ hfind hlen (by rw [LamEntry.callEnv_none hrec]; exact hfb),
            hrb⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ he₁ he₂ _ ih₁ ih₂ ihb Γ fo τ foEnv hdef ht henv
    cases hdef with | app hfnTy' hd₁ hd₂ =>
      cases ht with | app ht₁ ht₂ =>
        have hArrowEq : Ty.arrow _ _ = Ty.arrow _ _ := hasTypeWith_unique ht₁ hfnTy'
        injection hArrowEq with hDomEq hCodEq; subst hDomEq; subst hCodEq
        have hv₁Ty := hoEval_preservation_with ht₁ he₁ (henv.mono (by simp)).ho_env
        cases hv₁Ty with | recClosure hrcB hrcDom hrcEnv =>
          have hvt₂ := hoEval_preservation_with ht₂ he₂ (henv.mono (by simp)).ho_env
          rcases ih₁ hd₁ ht₁ (henv.mono (by simp)) with ⟨fv₁, hf₁, hr₁⟩
          rcases ih₂ hd₂ ht₂ (henv.mono (by simp)) with ⟨fv₂, hf₂, hr₂⟩
          cases hr₁ with
          | recClosure hfind hrec hparam hvars htb hdb hlen hdom henvTy henvRel =>
            have hrcSelfVal : ValHasTypeWith Δ (.recClosure _ _ _ _ _ _) (.arrow _ _) :=
              .recClosure hrcB hrcDom hrcEnv
            have hrcSelfRel : ValRelWith tbl Δ (.recClosure _ _ _ _ _ _) (.kont _ _ _) :=
              .recClosure hfind hrec hparam hvars htb hdb hlen hdom henvTy henvRel
            have henvB :=
              ((recClosure_envRelOn hvars hdom henvTy henvRel).extend hrcSelfVal hrcSelfRel).extend
                hvt₂ hr₂
            rcases ihb hdb htb henvB with ⟨fv, hfb, hrb⟩
            rw [← hparam] at hfb
            exact ⟨fv, .applyCall hf₁ hf₂ hfind hlen
              (by rw [LamEntry.callEnv_some hrec]; exact hfb), hrb⟩
  · intro _ Γ fos τs foEnv hdef ht _; cases hdef; cases ht; exact ⟨[], .nil foEnv, .nil⟩
  · intro _ _ _ _ _ _ _ ihe ihes Γ fos τs foEnv hdef ht henv
    cases hdef with | cons hde hdes =>
      cases ht with | cons hte htes =>
        rcases ihe hde hte (henv.mono (by simp)) with ⟨fv, hfe, hre⟩
        rcases ihes hdes htes (henv.mono (by simp)) with ⟨fvs, hfes, hres⟩
        exact ⟨fv :: fvs, .cons hfe hfes, .cons hre hres⟩
  · intro _ p rhs arms sv hv binds hpat _ ihr Γ foArms τScr τ foEnv fsv hsv hrs hda hta henv
    cases hda with | cons hchk hdr _ =>
      cases hta with | cons hchk' htr _ =>
        rw [hchk] at hchk'; injection hchk' with hbeq; subst hbeq
        rcases matchPattern_rel_sound hrs hpat with ⟨fbinds, hfm, hlen, hall⟩
        rcases matchPatternHO_preserves_type hsv hchk hpat with ⟨hmLen, hm⟩
        have hExt := EnvRelOnWith.extendMany hmLen (hmLen.trans hlen) (fun i hi ↦
          ⟨(hm i hi).1, ((hm i hi).1).trans (hall i (hmLen ▸ hi)).1, (hm i hi).2,
            (hall i (hmLen ▸ hi)).2⟩)
          (henv.mono (fun y hy ↦ by
            simp only [freeVarsArms_cons, Finset.mem_union]
            rw [← checkPattern_boundVarNames hchk]
            exact Or.inl hy))
        rcases ihr hdr htr hExt with ⟨fv, hfrhs, hrv⟩
        exact ⟨fv, .matchHit hfm hfrhs, hrv⟩
  · intro _ p rhs arms sv hv hpat _ iha Γ foArms τScr τ foEnv fsv hsv hrs hda hta henv
    cases hda with | cons _ _ hda' =>
      cases hta with | cons _ _ hta' =>
        have hfm : matchPatternFO p fsv = none := (matchPattern_rel_none hrs).mp hpat
        rcases iha hsv hrs hda' hta' (henv.mono (by simp)) with ⟨fv, hfa, hrv⟩
        exact ⟨fv, .matchMiss hfm hfa, hrv⟩

/-- Forward simulation (soundness of defunctionalization) relative to `TypeEnv.empty`. -/
theorem defunc_sound {tbl : ApplyTable} {Γ : VarTypeEnv} {e : Expr} {fo : FOExpr} {τ : Ty}
    {env : List (String × HOVal)} {foEnv : List (String × FOVal)} {hv : HOVal}
    (hdef : DefuncRel tbl Γ e fo) (ht : HasType Γ e τ)
    (henv : EnvRelOn tbl (freeVars e) Γ env foEnv) (heval : HOEval env e hv) :
    ∃ fv, FOEval tbl foEnv fo fv ∧ ValRel tbl hv fv :=
  defunc_sound_with hdef ht henv heval

/-- Backward simulation (completeness of defunctionalization) relative to `TypeEnv` `Δ`: every
first-order evaluation of a defunctionalized well-typed expression is matched by a higher-order
`HOEval` producing a `ValRelWith`-related value. -/
theorem defunc_complete_with {tbl : ApplyTable} {Δ : TypeEnv} {Γ : VarTypeEnv} {e : Expr}
    {fo : FOExpr} {τ : Ty} {env : List (String × HOVal)} {foEnv : List (String × FOVal)}
    {fv : FOVal}
    (hdef : DefuncRelWith tbl Δ Γ e fo) (ht : HasTypeWith Δ Γ e τ)
    (henv : EnvRelOnWith tbl Δ (freeVars e) Γ env foEnv) (heval : FOEval tbl foEnv fo fv) :
    ∃ hv, HOEval env e hv ∧ ValRelWith tbl Δ hv fv := by
  refine (@FOEval.rec tbl
    (motive_1 := fun foEnv fo fv _ ↦ ∀ {Γ : VarTypeEnv} {e : Expr} {τ : Ty}
      {env : List (String × HOVal)},
      DefuncRelWith tbl Δ Γ e fo → HasTypeWith Δ Γ e τ →
      EnvRelOnWith tbl Δ (freeVars e) Γ env foEnv →
      ∃ hv, HOEval env e hv ∧ ValRelWith tbl Δ hv fv)
    (motive_2 := fun foEnv fos fvs _ ↦ ∀ {Γ : VarTypeEnv} {es : List Expr} {τs : List Ty}
      {env : List (String × HOVal)},
      DefuncRelList tbl Δ Γ es fos → HasTypeList Δ Γ es τs →
      EnvRelOnWith tbl Δ (freeVarsList es) Γ env foEnv →
      ∃ hvs, HOEvalList env es hvs ∧ ValRelListWith tbl Δ hvs fvs)
    (motive_3 := fun foEnv foArms fsv fv _ ↦ ∀ {Γ : VarTypeEnv} {arms : List (Pattern × Expr)}
      {τScr τ : Ty} {env : List (String × HOVal)} {sv : HOVal},
      ValHasTypeWith Δ sv τScr → ValRelWith tbl Δ sv fsv →
      DefuncRelArms tbl Δ Γ τScr arms foArms → HasTypeArms Δ Γ arms τScr τ →
      EnvRelOnWith tbl Δ (freeVarsArms arms) Γ env foEnv →
      ∃ hv, HOEvalMatchArms env arms sv hv ∧ ValRelWith tbl Δ hv fv)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    foEnv fo fv heval) hdef ht henv
  · intro _ Γ e τ env hdef _ _; cases hdef; exact ⟨.unit, .unit env, .unit⟩
  · intro _ x fv hflk Γ e τ env hdef ht henv
    cases hdef
    cases ht with | var htop =>
      rcases henv x (by simp) _ htop with ⟨hv, fv', hlk, hflk', _, hvr⟩
      rw [hflk] at hflk'; injection hflk' with heq; subst heq
      exact ⟨hv, .var hlk, hvr⟩
  · intro _ Γ e τ env hdef _ _
    cases hdef; exact ⟨.list [], .nil env _, .list rfl (fun _ hi ↦ by simp at hi)⟩
  · intro _ n Γ e τ env hdef _ _; cases hdef; exact ⟨.int n, .intLit env n, .int n⟩
  · intro _ b Γ e τ env hdef _ _; cases hdef; exact ⟨.bool b, .boolLit env b, .bool b⟩
  · intro _ q Γ e τ env hdef _ _; cases hdef; exact ⟨.float q, .floatLit env q, .float q⟩
  · intro _ _ _ _ _ _ _ ih₁ ih₂ Γ e τ env hdef ht henv
    cases hdef with | pair hd₁ hd₂ =>
      cases ht with | pair ht₁ ht₂ =>
        rcases ih₁ hd₁ ht₁ (henv.mono (by simp)) with ⟨hv₁, hh₁, hr₁⟩
        rcases ih₂ hd₂ ht₂ (henv.mono (by simp)) with ⟨hv₂, hh₂, hr₂⟩
        exact ⟨.pair hv₁ hv₂, .pair hh₁ hh₂, .pair hr₁ hr₂⟩
  · intro _ _ _ _ ihL Γ e τ env hdef ht henv
    cases hdef with | tuple hds =>
      cases ht with | tuple hts =>
        rcases ihL hds hts henv with ⟨hvs, hhs, hrs⟩
        exact ⟨.tuple hvs, .tuple hhs, .tuple hrs⟩
  · intro _ c _ _ _ ihL Γ e τ env hdef ht henv
    cases hdef with | adtCtor hds =>
      cases ht with | adtCtor _ _ hts =>
        rcases ihL hds hts henv with ⟨hvs, hhs, hrs⟩
        exact ⟨.adt c hvs, .adtCtor hhs, .adt hrs⟩
  · intro foEnv fofields ffvals hev ihL Γ e τ env hdef ht henv
    cases hdef with | @record _ tn tyArgs fields _ hdfs =>
      cases ht with | record _ _ _ hts =>
        rcases defuncRelFields_keys_vals hdfs with ⟨hkeys, hdl⟩
        have henv' : EnvRelOnWith tbl Δ (freeVarsList (fields.map Prod.snd)) Γ env foEnv :=
          henv.mono (by rw [freeVars_record, freeVarsFields_eq_list])
        rcases ihL hdl hts henv' with ⟨fvals, hhs, hrs⟩
        have hlen₁ : fields.length = fvals.length := by simpa using hoEvalList_length hhs
        have hlen₂ : fofields.length = ffvals.length := by simpa using foEvalList_length hev
        have hnames : ((fields.map Prod.fst).zip fvals).map Prod.fst =
            ((fofields.map Prod.fst).zip ffvals).map Prod.fst := by
          rw [List.map_fst_zip (by simp [hlen₁]), List.map_fst_zip (by simp [hlen₂])]
          exact hkeys
        have hsnd : ValRelListWith tbl Δ (((fields.map Prod.fst).zip fvals).map Prod.snd)
            (((fofields.map Prod.fst).zip ffvals).map Prod.snd) := by
          rw [List.map_snd_zip (by simp [hlen₁]), List.map_snd_zip (by simp [hlen₂])]
          exact hrs
        exact ⟨.record ((fields.map Prod.fst).zip fvals), .record hhs, .record hnames hsnd⟩
  · intro _ _ field _ _ _ hf ih Γ e τ env hdef ht henv
    cases hdef with | proj hd =>
      cases ht with | proj hte _ _ _ =>
        rcases ih hd hte henv with ⟨hv, hhv, hr⟩
        cases hr with | record hnames hvals =>
          rcases lookupEnv_record_rel_rev hnames hvals hf with ⟨hval, hhlk, hvr⟩
          exact ⟨hval, .proj hhv hhlk, hvr⟩
  · intro _ op _ _ _ _ _ _ _ hop ih₁ ih₂ Γ e τ env hdef ht henv
    cases hdef with | binOp hd₁ hd₂ =>
      cases ht with | binOp ht₁ ht₂ =>
        rcases ih₁ hd₁ ht₁ (henv.mono (by simp)) with ⟨hv₁, hh₁, hr₁⟩
        rcases ih₂ hd₂ ht₂ (henv.mono (by simp)) with ⟨hv₂, hh₂, hr₂⟩
        rcases evalBinOp_complete hr₁ hr₂ hop with ⟨hv, hhop, hvr⟩
        exact ⟨hv, .binOp hh₁ hh₂ hhop, hvr⟩
  · intro _ _ _ _ _ _ _ ih₁ ih₂ Γ e τ env hdef ht henv
    cases hdef with | cons hd₁ hd₂ =>
      cases ht with | cons ht₁ ht₂ =>
        rcases ih₁ hd₁ ht₁ (henv.mono (by simp)) with ⟨hhd, hh₁, hr₁⟩
        rcases ih₂ hd₂ ht₂ (henv.mono (by simp)) with ⟨htl, hh₂, hr₂⟩
        cases hr₂ with | list hlen hrel =>
          exact ⟨.list (hhd :: _), .cons hh₁ hh₂, valRel_list_cons hr₁ (.list hlen hrel)⟩
  · intro _ _ _ _ _ _ _ ih₁ ih₂ Γ e τ env hdef ht henv
    cases hdef with | seq hd₁ hd₂ =>
      cases ht with | seq ht₁ ht₂ =>
        rcases ih₁ hd₁ ht₁ (henv.mono (by simp)) with ⟨hv₁, hh₁, _⟩
        rcases ih₂ hd₂ ht₂ (henv.mono (by simp)) with ⟨hv₂, hh₂, hr₂⟩
        exact ⟨hv₂, .seq hh₁ hh₂, hr₂⟩
  · intro foEnv fn _ _ v₁ _ h₁ _ ih₁ ih₂ Γ e τ env hdef ht henv
    cases hdef with
    | letIn hd₁ hd₂ =>
      cases ht with | letIn ht₁ ht₂ =>
        rcases ih₁ hd₁ ht₁ (henv.mono (by simp)) with ⟨hv₁, hh₁, hr₁⟩
        have hvt₁ := hoEval_preservation_with ht₁ hh₁ (henv.mono (by simp)).ho_env
        rcases ih₂ hd₂ ht₂ ((henv.mono (by simp)).extend hvt₁ hr₁) with ⟨hv₂, hh₂, hr₂⟩
        exact ⟨hv₂, .letIn hh₁ hh₂, hr₂⟩
    | @letRec _ _ x τ₁ τ₂ body rest _ tag entry hfind hrec hparam hvars _ hbody hrest =>
      cases ht with | letRec hb hr =>
        cases h₁ with | ctor hargs =>
          rcases foEvalList_vars_inv hargs with ⟨hlen, hget⟩
          have henvB : EnvRelOnWith tbl Δ (((freeVars body).erase x).erase fn) Γ env foEnv := by
            refine henv.mono fun y hy ↦ ?_
            simp only [Finset.mem_erase] at hy
            simp [freeVars_letRec, hy.1, hy.2.1, hy.2.2]
          have hvtRC := valHasTypeWith_recClosure hb henvB
          have hvrRC := mk_valRel_recClosure hfind hrec hparam hvars hb hbody henvB hlen hget
          rcases ih₂ hrest hr ((henv.mono (by intro y hy; simp [hy])).extend hvtRC hvrRC) with
            ⟨hv₂, hh₂, hr₂⟩
          exact ⟨hv₂, .letRec hh₂, hr₂⟩
  · intro _ _ _ _ _ _ _ _ _ ihs ihn Γ e τ env hdef ht henv
    cases hdef with | matchList _ hds hdn _ =>
      cases ht with | matchList hts htn _ =>
        rcases ihs hds hts (henv.mono (by intro y hy; simp [hy])) with ⟨hs, hhs, hrs⟩
        cases hrs with | @list hvs _ hlen _ =>
          cases hvs with
          | nil =>
            rcases ihn hdn htn (henv.mono (by intro y hy; simp [hy])) with ⟨hn, hhn, hrn⟩
            exact ⟨hn, .matchNil hhs hhn, hrn⟩
          | cons _ _ => simp at hlen
  · intro _ _ _ _ _ _ _ _ _ _ _ ihs ihc Γ e τ env hdef ht henv
    cases hdef with | matchList hsTy' hds _ hdc =>
      cases ht with | matchList hts _ htc =>
        have hEqList : Ty.list _ = Ty.list _ := hasTypeWith_unique hts hsTy'
        injection hEqList with hEqElem; subst hEqElem
        rcases ihs hds hts (henv.mono (by intro y hy; simp [hy])) with ⟨hs, hhs, hrs⟩
        cases hrs with | @list hvs _ hlen hrel =>
          cases hvs with
          | nil => simp at hlen
          | cons hhd htl =>
            have hvs := hoEval_preservation_with hts hhs
              (henv.mono (by intro y hy; simp [hy])).ho_env
            cases hvs with | list hall =>
              have hhdTy := hall hhd List.mem_cons_self
              have htlTy : ValHasTypeWith Δ (.list htl) (.list _) :=
                .list (fun u hu ↦ hall u (List.mem_cons_of_mem hhd hu))
              rcases valRel_list_cons_inv (.list hlen hrel) with ⟨hrhd, hrtl⟩
              rcases ihc hdc htc
                (((henv.mono (by intro y hy; simp [hy])).extend hhdTy hrhd).extend htlTy hrtl) with
                ⟨hc, hhc, hrc⟩
              exact ⟨hc, .matchCons hhs hhc, hrc⟩
  · intro _ _ _ _ _ _ _ ihs iha Γ e τ env hdef ht henv
    cases hdef with | matchExpr hsTy' hds hda =>
      cases ht with | matchExpr hts _ hta =>
        have hScrEq := hasTypeWith_unique hts hsTy'; subst hScrEq
        rcases ihs hds hts (henv.mono (by simp)) with ⟨sv, hhsv, hrs⟩
        have hsv := hoEval_preservation_with hts hhsv (henv.mono (by simp)).ho_env
        rcases iha hsv hrs hda hta (henv.mono (by simp)) with ⟨hv, hha, hrv⟩
        exact ⟨hv, .matchExpr hhsv hha, hrv⟩
  · intro _ _ _ _ _ _ _ ihc iht Γ e τ env hdef ht henv
    cases hdef with | ite hdc hdt _ =>
      cases ht with | ite htc htt _ =>
        rcases ihc hdc htc (henv.mono (by intro y hy; simp [hy])) with ⟨hc, hhc, hrc⟩
        cases hrc
        rcases iht hdt htt (henv.mono (by intro y hy; simp [hy])) with ⟨ht', hht', hrt⟩
        exact ⟨ht', .iteTrue hhc hht', hrt⟩
  · intro _ _ _ _ _ _ _ ihc ihf Γ e τ env hdef ht henv
    cases hdef with | ite hdc _ hdf =>
      cases ht with | ite htc _ htf =>
        rcases ihc hdc htc (henv.mono (by intro y hy; simp [hy])) with ⟨hc, hhc, hrc⟩
        cases hrc
        rcases ihf hdf htf (henv.mono (by intro y hy; simp [hy])) with ⟨hf', hhf', hrf⟩
        exact ⟨hf', .iteFalse hhc hhf', hrf⟩
  · intro _ _ _ _ fields hargs _ Γ e τ env hdef ht henv
    cases hdef with
    | lam hfind hrec hparam hvars _ hbody =>
      cases ht with | lam hb =>
        rcases foEvalList_vars_inv hargs with ⟨hlen, hget⟩
        exact ⟨.closure (restrictEnv (freeVarList (.lam _ _ _ _)) env) _ _ _ _,
          .lam env _ _ _ _,
          mk_valRel_closure hfind hrec hparam hvars hb hbody henv hlen hget⟩
    | lamAnnot hfind hrec hparam hvars _ hbody =>
      cases ht with | lamAnnot hb =>
        rcases foEvalList_vars_inv hargs with ⟨hlen, hget⟩
        exact ⟨.closure (restrictEnv (freeVarList (.lamAnnot _ _ _ _ _)) env) _ _ _ _,
          .lamAnnot env _ _ _ _ _,
          mk_valRel_closure hfind hrec hparam hvars hb hbody henv hlen hget⟩
  · intro _ _ _ _ tag fields vArg _ entry _ _ hfind _ _ ih₁ ih₂ ihb Γ e τ env hdef ht henv
    cases hdef with | app hfnTy' hd₁ hd₂ =>
      cases ht with | app ht₁ ht₂ =>
        have hArrowEq : Ty.arrow _ _ = Ty.arrow _ _ := hasTypeWith_unique ht₁ hfnTy'
        injection hArrowEq with hDomEq hCodEq; subst hDomEq; subst hCodEq
        rcases ih₁ hd₁ ht₁ (henv.mono (by simp)) with ⟨hv₁, hh₁, hr₁⟩
        rcases ih₂ hd₂ ht₂ (henv.mono (by simp)) with ⟨hv₂, hh₂, hr₂⟩
        have hvt₂ := hoEval_preservation_with ht₂ hh₂ (henv.mono (by simp)).ho_env
        cases hr₁ with
        | closure hfind' hrec' hparam' hvars' htb hdb _ hdom henvTy henvRel =>
          rw [hfind] at hfind'; injection hfind' with hentryEq; subst hentryEq; subst hparam'
          have henvB := (closure_envRelOn hvars' hdom henvTy henvRel).extend hvt₂ hr₂
          rw [← LamEntry.callEnv_none hrec'] at henvB
          rcases ihb hdb htb henvB with ⟨hv, hhb, hrb⟩
          exact ⟨hv, .app hh₁ hh₂ hhb, hrb⟩
        | @recClosure _ cenv fn x _ _ body _ _ _ hfind' hrec' hparam' hvars' htb hdb hlen'
            hdom henvTy henvRel =>
          rw [hfind] at hfind'; injection hfind' with hentryEq; subst hentryEq; subst hparam'
          have hrcSelfVal :
              ValHasTypeWith Δ (.recClosure cenv fn entry.param _ _ body) (.arrow _ _) :=
            .recClosure htb
              (fun y hy ↦ by
                rcases hasTypeWith_freeVar_bound htb y
                  (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)) with ⟨σ, hσ⟩
                rw [VarTypeEnv.top_push_ne _ _
                    (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy)),
                  VarTypeEnv.top_push_ne _ _ (Finset.ne_of_mem_erase hy)] at hσ
                have hyc : y ∈ entry.capturedVars := by
                  rw [hvars']
                  simp only [List.mem_filter, decide_eq_true_eq, mem_freeVarList_iff,
                    freeVars_lam, Finset.mem_erase] at hy ⊢
                  exact ⟨⟨hy.2.1, hy.2.2⟩, hy.1⟩
                rcases hdom y hyc σ hσ with ⟨hv, _, hlk, _⟩
                exact ⟨σ, hv, hσ, hlk⟩)
              (fun y hy σ hv hσ hlk ↦ by
                have hyc : y ∈ entry.capturedVars := by
                  rw [hvars']
                  simp only [List.mem_filter, decide_eq_true_eq, mem_freeVarList_iff,
                    freeVars_lam, Finset.mem_erase] at hy ⊢
                  exact ⟨⟨hy.2.1, hy.2.2⟩, hy.1⟩
                exact henvTy y hyc σ hv hσ hlk)
          have hrcSelfRel :
              ValRelWith tbl Δ (.recClosure cenv fn entry.param _ _ body) (.kont _ _ _) :=
            .recClosure hfind hrec' rfl hvars' htb hdb hlen' hdom henvTy henvRel
          have henvB :=
            ((recClosure_envRelOn hvars' hdom henvTy henvRel).extend hrcSelfVal hrcSelfRel).extend
              hvt₂ hr₂
          rw [← LamEntry.callEnv_some hrec'] at henvB
          rcases ihb hdb htb henvB with ⟨hv, hhb, hrb⟩
          exact ⟨hv, .appRec hh₁ hh₂ hhb, hrb⟩
  · intro _ Γ es τs env hdef ht _; cases hdef; cases ht; exact ⟨[], .nil env, .nil⟩
  · intro _ _ _ _ _ _ _ ihe ihes Γ es τs env hdef ht henv
    cases hdef with | cons hde hdes =>
      cases ht with | cons hte htes =>
        rcases ihe hde hte (henv.mono (by simp)) with ⟨hv, hhe, hre⟩
        rcases ihes hdes htes (henv.mono (by simp)) with ⟨hvs, hhes, hres⟩
        exact ⟨hv :: hvs, .cons hhe hhes, .cons hre hres⟩
  · intro _ p rhs arms fsv fv fbinds hpat _ ihr Γ arms₀ τScr τ env sv hsv hrs hda hta henv
    cases hda with | cons hchk hdr _ =>
      cases hta with | cons hchk' htr _ =>
        rw [hchk] at hchk'; injection hchk' with hbeq; subst hbeq
        rcases matchPattern_rel_complete hrs hpat with ⟨hbinds, hhm, hlen, hall⟩
        rcases matchPatternHO_preserves_type hsv hchk hhm with ⟨hmLen, hm⟩
        have hExt := EnvRelOnWith.extendMany hmLen (hmLen.trans hlen) (fun i hi ↦
          ⟨(hm i hi).1, ((hm i hi).1).trans (hall i (hmLen ▸ hi)).1, (hm i hi).2,
            (hall i (hmLen ▸ hi)).2⟩)
          (henv.mono (fun y hy ↦ by
            simp only [freeVarsArms_cons, Finset.mem_union]
            rw [← checkPattern_boundVarNames hchk]
            exact Or.inl hy))
        rcases ihr hdr htr hExt with ⟨hv, hhrhs, hrv⟩
        exact ⟨hv, .matchHit hhm hhrhs, hrv⟩
  · intro _ p rhs arms fsv fv hpat _ iha Γ arms₀ τScr τ env sv hsv hrs hda hta henv
    cases hda with | cons _ _ hda' =>
      cases hta with | cons _ _ hta' =>
        have hhm : matchPatternHO p sv = none := (matchPattern_rel_none hrs).mpr hpat
        rcases iha hsv hrs hda' hta' (henv.mono (by simp)) with ⟨hv, hha, hrv⟩
        exact ⟨hv, .matchMiss hhm hha, hrv⟩

/-- Backward simulation (completeness of defunctionalization) relative to `TypeEnv.empty`. -/
theorem defunc_complete {tbl : ApplyTable} {Γ : VarTypeEnv} {e : Expr} {fo : FOExpr} {τ : Ty}
    {env : List (String × HOVal)} {foEnv : List (String × FOVal)} {fv : FOVal}
    (hdef : DefuncRel tbl Γ e fo) (ht : HasType Γ e τ)
    (henv : EnvRelOn tbl (freeVars e) Γ env foEnv) (heval : FOEval tbl foEnv fo fv) :
    ∃ hv, HOEval env e hv ∧ ValRel tbl hv fv :=
  defunc_complete_with hdef ht henv heval

/-- End-to-end equivalence for closed integer expressions compiled with `defuncExpr`: higher-order
evaluation to `.int n` holds if and only if first-order `FOEval` under the generated `ApplyTable`
evaluates to `.int n`. -/
theorem defuncExpr_int_iff {e : Expr} {fo : FOExpr} {tbl : ApplyTable}
    (ht : HasType VarTypeEnv.empty e .int)
    (hcomp : defuncExpr VarTypeEnv.empty e [] = some (fo, tbl)) (n : ℤ) :
    HOEval [] e (.int n) ↔ FOEval tbl [] fo (.int n) := by
  rcases defuncExpr_of_hasType ht [] tableWellFormed_nil with
    ⟨fo', tbl', _, hcomp', _, _, hdef'⟩
  rw [hcomp] at hcomp'
  injection hcomp' with hpair
  injection hpair with hfo htbl
  subst hfo
  subst htbl
  have henv : EnvRelOn tbl (freeVars e) VarTypeEnv.empty [] [] := by
    intro y _ σ hσ
    rw [VarTypeEnv.top_empty] at hσ
    cases hσ
  constructor
  · intro hho
    rcases defunc_sound hdef' ht henv hho with ⟨fv, hfo, hrel⟩
    cases hrel
    exact hfo
  · intro hfo
    rcases defunc_complete hdef' ht henv hfo with ⟨hv, hho, hrel⟩
    cases hrel
    exact hho

end Papers.arxiv_2011_14044
