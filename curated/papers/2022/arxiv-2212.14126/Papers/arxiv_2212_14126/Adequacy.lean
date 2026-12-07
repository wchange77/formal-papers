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

public import Papers.arxiv_2212_14126.WeakestPrecondition

/-!
# Adequacy and End-to-End Safe Termination for HeapLang^<

This module establishes Iris-style adequacy for `wp` (adapted for call permissions as in
Section 3 of `arXiv:2212.14126`) and combines it with Theorem 1 (`no_infinite_executions`) to
obtain full total correctness (termination, safety, and postcondition satisfaction).

## Main definitions

- `TpStepUnlabelled`, `TpSteps`: reflexive-transitive multi-step thread-pool reduction.
- `SafeExpr`, `SafeCfg`, `TerminalCfg`: thread safety, configuration safety, and all-values
  terminal configurations.

## Main results

- `wp_adequacy`: any configuration reachable from `⟨[e], State.withCallPerms cps⟩` under
  `ownCPFrag cps ⊢ wp Set.univ e (fun v => iPure (φ v))` is safe and satisfies `φ v` whenever
  the main thread has evaluated to `Val v`.
- `safe_termination_of_wp_and_enoughBurns`: combining `wp_adequacy` with `no_infinite_executions`
  and well-foundedness of `SizeLT` proves non-divergence, safety of all reachable states,
  postcondition validity, and existence of a terminating all-values execution satisfying `φ`.
-/

public section

namespace Papers.arxiv_2212_14126

local instance instStdAssocHeapLangResAd :
    Std.Associative (ResourceAlgebra.op : HeapLangRes → HeapLangRes → HeapLangRes) where
  assoc := ResourceAlgebra.op_assoc

local instance instStdCommHeapLangResAd :
    Std.Commutative (ResourceAlgebra.op : HeapLangRes → HeapLangRes → HeapLangRes) where
  comm := ResourceAlgebra.op_comm

/-! ### Multi-step executions, safety, and terminal configurations -/

/-- Single unlabelled thread-pool step. -/
public def TpStepUnlabelled (ρ₁ ρ₂ : Cfg) : Prop :=
  ∃ κ : List Observation, TpStep ρ₁ κ ρ₂

/-- Multi-step thread-pool reduction `ρ₁ →*_tp ρ₂`. -/
public abbrev TpSteps (ρ₁ ρ₂ : Cfg) : Prop :=
  Relation.ReflTransGen TpStepUnlabelled ρ₁ ρ₂

/-- `n`-step indexed thread-pool reduction. -/
public inductive TpStepsN : ℕ → Cfg → Cfg → Prop where
  | refl (ρ : Cfg) : TpStepsN 0 ρ ρ
  | step {n : ℕ} {ρ₁ ρ₂ ρ₃ : Cfg} (h : TpStepUnlabelled ρ₁ ρ₂) (hs : TpStepsN n ρ₂ ρ₃) :
      TpStepsN (n + 1) ρ₁ ρ₃

/-- Every reflexive-transitive reduction has a finite step count `n`. -/
public theorem tpSteps_iff_exists_tpStepsN {ρ₁ ρ₂ : Cfg} :
    TpSteps ρ₁ ρ₂ ↔ ∃ n : ℕ, TpStepsN n ρ₁ ρ₂ := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, .refl _⟩
    | head hstep _ ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, .step hstep hn⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | refl => exact .refl
    | step h _ ih => exact .head h ih

/-- An expression is safe in state `σ` if it is a value or primitive-step reducible. -/
public def SafeExpr (e : Expr) (σ : State) : Prop :=
  (toVal e).isSome ∨ Reducible e σ

/-- A configuration is safe if every thread expression is safe in its current state. -/
public def SafeCfg (ρ : Cfg) : Prop :=
  ∀ e ∈ ρ.threads, SafeExpr e ρ.state

/-- A configuration is terminal if every thread has reduced to a value. -/
public def TerminalCfg (ρ : Cfg) : Prop :=
  ∀ e ∈ ρ.threads, (toVal e).isSome

/-! ### Thread-pool WP invariant and step preservation -/

/-- Resource-monotone splitting/joining of `bigSepL` along list append (at valid resources). -/
private theorem bigSepL_append_equiv {α : Type*} (Φ : α → IProp) (l₁ l₂ : List α) :
    IPropEquiv (bigSepL Φ (l₁ ++ l₂)) (iSep (bigSepL Φ l₁) (bigSepL Φ l₂)) := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, bigSepL_nil]
    exact IPropEquiv.intro (sep_true_left_intro _) (sep_true_left_elim _)
  | cons x xs ih =>
    simp only [List.cons_append, bigSepL_cons]
    exact IPropEquiv.intro
      (entails_trans (sep_mono (entails_refl _) ih.mp) (sep_assoc_right _ _ _))
      (entails_trans (sep_assoc_left _ _ _) (sep_mono (entails_refl _) ih.mpr))

/-- Separating conjunction of weakest preconditions across all threads in a thread pool:
the head thread carries postcondition `Φ`, while all forked threads carry `fun _ => iTrue`. -/
private noncomputable def threadPoolWp (Φ : Val → IProp) : List Expr → IProp
  | [] => iTrue
  | e :: ts => iSep (wp Set.univ e Φ) (bigSepL (fun ef => wp Set.univ ef (fun _ => iTrue)) ts)

/-- Step-indexed adequacy invariant at remaining step budget `k` for configuration `ρ`. -/
private def AdequateInv (Φ : Val → IProp) (k : ℕ) (ρ : Cfg) : Prop :=
  ∃ (w : World (k + 1)) (r_s r_t r_w : HeapLangRes),
    WorldSat k w r_w ∧
    ResourceAlgebra.valid
      (ResourceAlgebra.op (ResourceAlgebra.op r_s r_t)
        (ResourceAlgebra.op (HeapLangRes.ofMask (.ok Set.univ)) r_w)) ∧
    (stateInterp ρ.state).holds (k + 1) w r_s ∧
    (threadPoolWp Φ ρ.threads).holds (k + 1) w r_t

private theorem valid_initial_res (cps : Multiset CP) :
    ResourceAlgebra.valid
      (ResourceAlgebra.op
        (ResourceAlgebra.op
          (ResourceAlgebra.op (HeapLangRes.ofHeap (Auth.full (.ok Heap.empty)))
            (HeapLangRes.ofCP (Auth.full cps)))
          (HeapLangRes.ofCP (Auth.fragElem cps)))
        (ResourceAlgebra.op (HeapLangRes.ofMask (.ok Set.univ))
          (HeapLangRes.ofOpenInvs (Auth.full (0 : Multiset InvId))))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- heap component: `● empty • unit = ● empty`
    change ResourceAlgebra.valid
      (ResourceAlgebra.op (ResourceAlgebra.op
        (ResourceAlgebra.op (Auth.full (HeapFrag.ok Heap.empty)) ResourceAlgebra.unit)
        ResourceAlgebra.unit) (ResourceAlgebra.op ResourceAlgebra.unit ResourceAlgebra.unit))
    simp only [ResourceAlgebra.op_unit]
    exact ⟨trivial, ResourceAlgebra.included_iff.mpr
      ⟨HeapFrag.ok Heap.empty, (ResourceAlgebra.unit_op _).symm⟩⟩
  · -- callPerms component: `● cps • ◯ cps`
    change ResourceAlgebra.valid
      (ResourceAlgebra.op (ResourceAlgebra.op
        (ResourceAlgebra.op ResourceAlgebra.unit (Auth.full cps)) (Auth.fragElem cps))
        (ResourceAlgebra.op ResourceAlgebra.unit ResourceAlgebra.unit))
    simp only [ResourceAlgebra.unit_op, ResourceAlgebra.op_unit]
    exact (Auth.valid_multiset_full_frag cps cps).mpr (le_refl cps)
  · -- inProg component: empty ghost map
    intro γ
    change ResourceAlgebra.valid
      (ResourceAlgebra.op (ResourceAlgebra.op
        (ResourceAlgebra.op ResourceAlgebra.unit ResourceAlgebra.unit) ResourceAlgebra.unit)
        (ResourceAlgebra.op ResourceAlgebra.unit ResourceAlgebra.unit))
    simp only [ResourceAlgebra.op_unit]
    exact ResourceAlgebra.valid_unit
  · -- offers component: empty ghost map
    intro γ
    change ResourceAlgebra.valid
      (ResourceAlgebra.op (ResourceAlgebra.op
        (ResourceAlgebra.op ResourceAlgebra.unit ResourceAlgebra.unit) ResourceAlgebra.unit)
        (ResourceAlgebra.op ResourceAlgebra.unit ResourceAlgebra.unit))
    simp only [ResourceAlgebra.op_unit]
    exact ResourceAlgebra.valid_unit
  · -- mask component: `ok Set.univ`
    change ResourceAlgebra.valid
      (ResourceAlgebra.op (ResourceAlgebra.op
        (ResourceAlgebra.op ResourceAlgebra.unit ResourceAlgebra.unit) ResourceAlgebra.unit)
        (ResourceAlgebra.op (MaskRA.ok Set.univ) ResourceAlgebra.unit))
    simp only [ResourceAlgebra.unit_op, ResourceAlgebra.op_unit]
    trivial
  · -- openInvs component: `● 0`
    change ResourceAlgebra.valid
      (ResourceAlgebra.op (ResourceAlgebra.op
        (ResourceAlgebra.op ResourceAlgebra.unit ResourceAlgebra.unit) ResourceAlgebra.unit)
        (ResourceAlgebra.op ResourceAlgebra.unit (Auth.full (0 : Multiset InvId))))
    simp only [ResourceAlgebra.unit_op, ResourceAlgebra.op_unit]
    exact ⟨trivial, ResourceAlgebra.included_iff.mpr ⟨0, (ResourceAlgebra.unit_op _).symm⟩⟩

/-- Initializing `AdequateInv` at any step budget `k` from `ownCPFrag cps ⊢ wp Set.univ e Φ`. -/
private theorem adequateInv_init {cps : Multiset CP} {e : Expr} {Φ : Val → IProp}
    (hwp : Entails (ownCPFrag cps) (wp Set.univ e Φ)) (k : ℕ) :
    AdequateInv Φ k ⟨[e], State.withCallPerms cps⟩ := by
  let w : World (k + 1) := WorldMap.empty
  let r_s : HeapLangRes :=
    ResourceAlgebra.op (HeapLangRes.ofHeap (Auth.full (.ok Heap.empty)))
      (HeapLangRes.ofCP (Auth.full cps))
  let r_t : HeapLangRes := HeapLangRes.ofCP (Auth.fragElem cps)
  let r_w : HeapLangRes := HeapLangRes.ofOpenInvs (Auth.full (0 : Multiset InvId))
  have hv : ResourceAlgebra.valid
      (ResourceAlgebra.op (ResourceAlgebra.op r_s r_t)
        (ResourceAlgebra.op (HeapLangRes.ofMask (.ok Set.univ)) r_w)) :=
    valid_initial_res cps
  have hv_rt : ResourceAlgebra.valid r_t :=
    ResourceAlgebra.valid_op_right (ResourceAlgebra.valid_op_left _ _ hv)
  have hs : (stateInterp (State.withCallPerms cps)).holds (k + 1) w r_s := by
    rw [iSep_holds_iff]
    refine ⟨HeapLangRes.ofHeap (Auth.full (.ok Heap.empty)), HeapLangRes.ofCP (Auth.full cps),
      rfl, ?_, ?_⟩
    · rw [State.withCallPerms_heap, iOwn_holds_iff]
      exact ResourceAlgebra.included_refl _
    · rw [State.withCallPerms_callPerms, iOwn_holds_iff]
      exact ResourceAlgebra.included_refl _
  have ht : (threadPoolWp Φ [e]).holds (k + 1) w r_t := by
    simp only [threadPoolWp, bigSepL_nil]
    rw [iSep_holds_iff]
    refine ⟨r_t, ResourceAlgebra.unit, (ResourceAlgebra.op_unit r_t).symm, ?_,
      iTrue_holds_iff.mpr trivial⟩
    exact hwp.apply hv_rt (iOwn_holds_iff.mpr (ResourceAlgebra.included_refl _))
  exact ⟨w, r_s, r_t, r_w, worldSat_empty k, hv, hs, ht⟩

/-- Core single-thread step lemma: executing one `PrimStep e₁ σ₁ κ e₂ σ₂ efs` advances `wp` by
one step index (`k + 2 → k + 1`), updating `stateInterp` and collecting forked thread WPs. -/
private theorem adequacy_primStep {k : ℕ} {w : World (k + 2)}
    {r_s r_e r_f r_w : HeapLangRes} {e₁ e₂ : Expr} {σ₁ σ₂ : State}
    {κ : List Observation} {efs : List Expr} {Ψ : Val → IProp}
    (hws : WorldSat (k + 1) w r_w)
    (hv : ResourceAlgebra.valid
      (ResourceAlgebra.op (ResourceAlgebra.op r_s (ResourceAlgebra.op r_e r_f))
        (ResourceAlgebra.op (HeapLangRes.ofMask (.ok Set.univ)) r_w)))
    (hs : (stateInterp σ₁).holds (k + 2) w r_s)
    (he : (wp Set.univ e₁ Ψ).holds (k + 2) w r_e)
    (hprim : PrimStep e₁ σ₁ κ e₂ σ₂ efs) :
    ∃ (w₂ : World (k + 1)) (r_s2 r_e2 r_efs r_w2 : HeapLangRes),
      WorldMap.Extends w.stepDown w₂ ∧
      WorldSat k w₂ r_w2 ∧
      ResourceAlgebra.valid
        (ResourceAlgebra.op
          (ResourceAlgebra.op r_s2 (ResourceAlgebra.op (ResourceAlgebra.op r_e2 r_efs) r_f))
          (ResourceAlgebra.op (HeapLangRes.ofMask (.ok Set.univ)) r_w2)) ∧
      (stateInterp σ₂).holds (k + 1) w₂ r_s2 ∧
      (wp Set.univ e₂ Ψ).holds (k + 1) w₂ r_e2 ∧
      (bigSepL (fun ef => wp Set.univ ef (fun _ => iTrue)) efs).holds (k + 1) w₂ r_efs := by
  have hval : toVal e₁ = none := by
    cases h : toVal e₁ with
    | none => rfl
    | some v =>
      exact absurd (toVal_eq_some_iff.mp h) (primStep_ne_val hprim v)
  rw [wp_not_val_eq Set.univ hval Ψ] at he
  rw [iForall_holds_iff] at he
  have hwand := (iWand_holds_iff.mp (he σ₁))
  have hrefl2 : WorldMap.Extends (World.restrict (le_refl (k + 2)) w) w := by
    rw [World.restrict_refl]; exact WorldMap.Extends.refl w
  have hv_es : ResourceAlgebra.valid (ResourceAlgebra.op r_e r_s) :=
    ResourceAlgebra.valid_op_left (ResourceAlgebra.op r_e r_s)
      (ResourceAlgebra.op r_f (ResourceAlgebra.op (HeapLangRes.ofMask (.ok Set.univ)) r_w))
      (by convert hv using 1; ac_rfl)
  have hfupd1 := fupd_holds_iff.mp (hwand (k + 2) (le_refl _) w r_s hrefl2 hv_es hs)
  have hv1 : ResourceAlgebra.valid
      (ResourceAlgebra.op (ResourceAlgebra.op (ResourceAlgebra.op r_e r_s)
        (HeapLangRes.ofMask (.ok Set.univ))) (ResourceAlgebra.op r_f r_w)) := by
    convert hv using 1; ac_rfl
  obtain ⟨w₁, r₁, r_w1, hw₁, hws₁, hv_mid, hmid⟩ :=
    hfupd1 (k + 1) (le_refl _) w r_f r_w hrefl2 hws hv1
  rw [iSep_holds_iff] at hmid
  rcases hmid with ⟨r_red, r_cont, rfl, _, hall⟩
  have hprim_wand :=
    iWand_holds_iff.mp (iForall_holds_iff.mp (iForall_holds_iff.mp (iForall_holds_iff.mp
      (iForall_holds_iff.mp hall κ) e₂) σ₂) efs)
  have hrefl_w1 : WorldMap.Extends (World.restrict (le_refl (k + 2)) w₁) w₁ := by
    rw [World.restrict_refl]; exact WorldMap.Extends.refl w₁
  have hv_cont_unit : ResourceAlgebra.valid (ResourceAlgebra.op r_cont ResourceAlgebra.unit) := by
    rw [ResourceAlgebra.op_unit]
    exact ResourceAlgebra.valid_op_left r_cont
      (ResourceAlgebra.op r_red (ResourceAlgebra.op (HeapLangRes.ofMask (.ok ∅))
        (ResourceAlgebra.op r_f r_w1)))
      (by convert hv_mid using 1; ac_rfl)
  have hlat := hprim_wand (k + 2) (le_refl _) w₁ ResourceAlgebra.unit hrefl_w1 hv_cont_unit
    (iPure_holds_iff.mpr hprim)
  rw [ResourceAlgebra.op_unit, iLater_holds_succ] at hlat
  have hfupd2 := fupd_holds_iff.mp hlat
  have hrefl_sd : WorldMap.Extends (World.restrict (le_refl (k + 1)) w₁.stepDown) w₁.stepDown := by
    rw [World.restrict_refl]; exact WorldMap.Extends.refl w₁.stepDown
  have hv2 : ResourceAlgebra.valid
      (ResourceAlgebra.op (ResourceAlgebra.op r_cont (HeapLangRes.ofMask (.ok ∅)))
        (ResourceAlgebra.op r_f r_w1)) :=
    ResourceAlgebra.valid_op_right (a := r_red) (by convert hv_mid using 1; ac_rfl)
  obtain ⟨w₂, r₂, r_w2, hw₂, hws₂, hv_post, hpost⟩ :=
    hfupd2 k (le_refl _) w₁.stepDown r_f r_w1 hrefl_sd hws₁.stepDown hv2
  rw [iSep_holds_iff] at hpost
  rcases hpost with ⟨r_s2, r_rest2, rfl, hs₂, hrest2⟩
  rw [iSep_holds_iff] at hrest2
  rcases hrest2 with ⟨r_e2, r_efs, rfl, he₂, hefs⟩
  refine ⟨w₂, r_s2, r_e2, r_efs, r_w2, (World.extends_stepDown hw₁).trans hw₂, hws₂, ?_,
    hs₂, he₂, hefs⟩
  convert hv_post using 1; ac_rfl

/-- Stepping any thread in `ρ₁ →_tp ρ₂` preserves `AdequateInv` while decrementing `k + 1 → k`. -/
private theorem adequateInv_step {Φ : Val → IProp} {k : ℕ} {ρ₁ ρ₂ : Cfg}
    {κ : List Observation} (hinv : AdequateInv Φ (k + 1) ρ₁) (hstep : TpStep ρ₁ κ ρ₂) :
    AdequateInv Φ k ρ₂ := by
  rcases hinv with ⟨w, r_s, r_t, r_w, hws, hv, hs, ht⟩
  rcases tpStep_iff.mp hstep with ⟨t₁, t₂, e₁, e₂, efs, hth1, hth2, hprim⟩
  have hv_rt : ResourceAlgebra.valid r_t :=
    ResourceAlgebra.valid_op_right (ResourceAlgebra.valid_op_left _ _ hv)
  cases t₁ with
  | nil =>
    simp only [List.nil_append] at hth1 hth2
    rw [hth1] at ht
    simp only [threadPoolWp] at ht
    rw [iSep_holds_iff] at ht
    rcases ht with ⟨r_e, r_t2, rfl, he, ht2⟩
    obtain ⟨w₂, r_s2, r_e2, r_efs, r_w2, hw₂, hws₂, hv₂, hs₂, he₂, hefs⟩ :=
      adequacy_primStep hws hv hs he hprim
    have ht2' : (bigSepL (fun ef => wp Set.univ ef (fun _ => iTrue)) t₂).holds (k + 1) w₂ r_t2 := by
      have h1 := (bigSepL (fun ef => wp Set.univ ef (fun _ => iTrue)) t₂).mono_step
        (Nat.le_succ (k + 1)) ht2
      rw [World.restrict_succ] at h1
      exact (bigSepL _ t₂).mono_world hw₂ h1
    have hval_comb : ResourceAlgebra.valid (ResourceAlgebra.op r_t2 r_efs) :=
      ResourceAlgebra.valid_op_left (ResourceAlgebra.op r_t2 r_efs)
        (ResourceAlgebra.op r_s2 (ResourceAlgebra.op r_e2
          (ResourceAlgebra.op (HeapLangRes.ofMask (.ok Set.univ)) r_w2)))
        (by convert hv₂ using 1; ac_rfl)
    have hbig_app :
        (bigSepL (fun ef => wp Set.univ ef (fun _ => iTrue)) (t₂ ++ efs)).holds (k + 1) w₂
          (ResourceAlgebra.op r_t2 r_efs) :=
      (bigSepL_append_equiv _ t₂ efs).mpr.apply hval_comb
        (iSep_holds_iff.mpr ⟨r_t2, r_efs, rfl, ht2', hefs⟩)
    refine ⟨w₂, r_s2, ResourceAlgebra.op r_e2 (ResourceAlgebra.op r_t2 r_efs), r_w2, hws₂,
      by convert hv₂ using 1; ac_rfl, hs₂, ?_⟩
    rw [hth2]
    simp only [threadPoolWp]
    exact iSep_holds_iff.mpr ⟨r_e2, ResourceAlgebra.op r_t2 r_efs, rfl, he₂, hbig_app⟩
  | cons e₀ t₁' =>
    simp only [List.cons_append] at hth1 hth2
    rw [hth1] at ht
    simp only [threadPoolWp] at ht
    rw [iSep_holds_iff] at ht
    rcases ht with ⟨r_0, r_rest, rfl, he₀, hrest⟩
    have hv_rest : ResourceAlgebra.valid r_rest := ResourceAlgebra.valid_op_right hv_rt
    have hsplit := (bigSepL_append_equiv _ t₁' (e₁ :: t₂)).mp.apply hv_rest hrest
    rw [iSep_holds_iff] at hsplit
    rcases hsplit with ⟨r_1, r_12, rfl, ht₁', h12⟩
    rw [bigSepL_cons, iSep_holds_iff] at h12
    rcases h12 with ⟨r_e, r_2, rfl, he, ht₂⟩
    have hv' : ResourceAlgebra.valid
        (ResourceAlgebra.op
          (ResourceAlgebra.op r_s (ResourceAlgebra.op r_e
            (ResourceAlgebra.op r_0 (ResourceAlgebra.op r_1 r_2))))
          (ResourceAlgebra.op (HeapLangRes.ofMask (.ok Set.univ)) r_w)) := by
      convert hv using 1; ac_rfl
    obtain ⟨w₂, r_s2, r_e2, r_efs, r_w2, hw₂, hws₂, hv₂, hs₂, he₂, hefs⟩ :=
      adequacy_primStep hws hv' hs he hprim
    have hmono : ∀ (P : IProp) (r : HeapLangRes),
        P.holds (k + 2) w r → P.holds (k + 1) w₂ r := fun P r h => by
      have h1 := P.mono_step (Nat.le_succ (k + 1)) h
      rw [World.restrict_succ] at h1
      exact P.mono_world hw₂ h1
    have hval_t2_efs : ResourceAlgebra.valid (ResourceAlgebra.op r_2 r_efs) :=
      ResourceAlgebra.valid_op_left (ResourceAlgebra.op r_2 r_efs)
        (ResourceAlgebra.op r_s2 (ResourceAlgebra.op r_e2
          (ResourceAlgebra.op r_0 (ResourceAlgebra.op r_1
            (ResourceAlgebra.op (HeapLangRes.ofMask (.ok Set.univ)) r_w2)))))
        (by convert hv₂ using 1; ac_rfl)
    have hbig_t2_efs :
        (bigSepL (fun ef => wp Set.univ ef (fun _ => iTrue)) (t₂ ++ efs)).holds (k + 1) w₂
          (ResourceAlgebra.op r_2 r_efs) :=
      (bigSepL_append_equiv _ t₂ efs).mpr.apply hval_t2_efs
        (iSep_holds_iff.mpr ⟨r_2, r_efs, rfl, hmono _ r_2 ht₂, hefs⟩)
    have hval_mid : ResourceAlgebra.valid
        (ResourceAlgebra.op r_1 (ResourceAlgebra.op r_e2 (ResourceAlgebra.op r_2 r_efs))) :=
      ResourceAlgebra.valid_op_left
        (ResourceAlgebra.op r_1 (ResourceAlgebra.op r_e2 (ResourceAlgebra.op r_2 r_efs)))
        (ResourceAlgebra.op r_s2 (ResourceAlgebra.op r_0
          (ResourceAlgebra.op (HeapLangRes.ofMask (.ok Set.univ)) r_w2)))
        (by convert hv₂ using 1; ac_rfl)
    have hbig_all :
        (bigSepL (fun ef => wp Set.univ ef (fun _ => iTrue)) (t₁' ++ e₂ :: (t₂ ++ efs))).holds
          (k + 1) w₂
          (ResourceAlgebra.op r_1 (ResourceAlgebra.op r_e2 (ResourceAlgebra.op r_2 r_efs))) :=
      (bigSepL_append_equiv _ t₁' (e₂ :: (t₂ ++ efs))).mpr.apply hval_mid
        (iSep_holds_iff.mpr ⟨r_1, ResourceAlgebra.op r_e2 (ResourceAlgebra.op r_2 r_efs), rfl,
          hmono _ r_1 ht₁',
          by rw [bigSepL_cons, iSep_holds_iff]; exact ⟨r_e2, ResourceAlgebra.op r_2 r_efs, rfl,
            he₂, hbig_t2_efs⟩⟩)
    refine ⟨w₂, r_s2,
      ResourceAlgebra.op r_0
        (ResourceAlgebra.op r_1 (ResourceAlgebra.op r_e2 (ResourceAlgebra.op r_2 r_efs))),
      r_w2, hws₂, by convert hv₂ using 1; ac_rfl, hs₂, ?_⟩
    rw [hth2, List.append_assoc]
    simp only [threadPoolWp]
    exact iSep_holds_iff.mpr ⟨r_0,
      ResourceAlgebra.op r_1 (ResourceAlgebra.op r_e2 (ResourceAlgebra.op r_2 r_efs)), rfl,
      hmono _ r_0 he₀, hbig_all⟩

/-- Multi-step preservation of `AdequateInv` across `m` steps. -/
private theorem adequateInv_stepsN {Φ : Val → IProp} {m k : ℕ} {ρ₁ ρ₂ : Cfg}
    (hsteps : TpStepsN m ρ₁ ρ₂) (hinv : AdequateInv Φ (k + m) ρ₁) : AdequateInv Φ k ρ₂ := by
  induction hsteps with
  | refl => exact hinv
  | @step n ρa ρb ρc hstep _ ih =>
    rcases hstep with ⟨κ, htp⟩
    have hinv' : AdequateInv Φ ((k + n) + 1) ρa := by
      convert hinv using 2
    exact ih (adequateInv_step hinv' htp)

/-- Extracting reducibility of any non-value thread from `wp Set.univ e Ψ` at step index `1`. -/
private theorem reducible_of_wp_step1 {w : World 1} {r_s r_e r_f r_w : HeapLangRes}
    {e : Expr} {σ : State} {Ψ : Val → IProp}
    (hval : toVal e = none)
    (hws : WorldSat 0 w r_w)
    (hv : ResourceAlgebra.valid
      (ResourceAlgebra.op (ResourceAlgebra.op r_s (ResourceAlgebra.op r_e r_f))
        (ResourceAlgebra.op (HeapLangRes.ofMask (.ok Set.univ)) r_w)))
    (hs : (stateInterp σ).holds 1 w r_s)
    (he : (wp Set.univ e Ψ).holds 1 w r_e) : Reducible e σ := by
  rw [wp_not_val_eq Set.univ hval Ψ] at he
  have hwand := iWand_holds_iff.mp (iForall_holds_iff.mp he σ)
  have hrefl : WorldMap.Extends (World.restrict (le_refl 1) w) w := by
    rw [World.restrict_refl]; exact WorldMap.Extends.refl w
  have hv_es : ResourceAlgebra.valid (ResourceAlgebra.op r_e r_s) :=
    ResourceAlgebra.valid_op_left (ResourceAlgebra.op r_e r_s)
      (ResourceAlgebra.op r_f (ResourceAlgebra.op (HeapLangRes.ofMask (.ok Set.univ)) r_w))
      (by convert hv using 1; ac_rfl)
  have hfupd := fupd_holds_iff.mp (hwand 1 (le_refl 1) w r_s hrefl hv_es hs)
  have hv1 : ResourceAlgebra.valid
      (ResourceAlgebra.op (ResourceAlgebra.op (ResourceAlgebra.op r_e r_s)
        (HeapLangRes.ofMask (.ok Set.univ))) (ResourceAlgebra.op r_f r_w)) := by
    convert hv using 1; ac_rfl
  obtain ⟨_, _, _, _, _, _, hmid⟩ := hfupd 0 (le_refl 1) w r_f r_w hrefl hws hv1
  rw [iSep_holds_iff] at hmid
  rcases hmid with ⟨_, _, _, hred, _⟩
  exact iPure_holds_iff.mp hred

/-- Extracting safety of every thread from `AdequateInv Φ 0 ρ`. -/
private theorem adequateInv_safe {Φ : Val → IProp} {ρ : Cfg} (hinv : AdequateInv Φ 0 ρ) :
    SafeCfg ρ := by
  rcases hinv with ⟨w, r_s, r_t, r_w, hws, hv, hs, ht⟩
  intro e he_mem
  cases hval : toVal e with
  | some v => exact Or.inl (by simp [hval])
  | none =>
    right
    obtain ⟨t₁, t₂, hth⟩ := List.append_of_mem he_mem
    have hv_rt : ResourceAlgebra.valid r_t :=
      ResourceAlgebra.valid_op_right (ResourceAlgebra.valid_op_left _ _ hv)
    cases t₁ with
    | nil =>
      simp only [List.nil_append] at hth
      rw [hth] at ht
      simp only [threadPoolWp] at ht
      rw [iSep_holds_iff] at ht
      rcases ht with ⟨r_e, r_rest, rfl, he_wp, _⟩
      exact reducible_of_wp_step1 hval hws hv hs he_wp
    | cons e₀ t₁' =>
      simp only [List.cons_append] at hth
      rw [hth] at ht
      simp only [threadPoolWp] at ht
      rw [iSep_holds_iff] at ht
      rcases ht with ⟨r_0, r_rest, rfl, _, hrest⟩
      have hsplit := (bigSepL_append_equiv _ t₁' (e :: t₂)).mp.apply
        (ResourceAlgebra.valid_op_right hv_rt) hrest
      rw [iSep_holds_iff] at hsplit
      rcases hsplit with ⟨r_1, r_12, rfl, _, h12⟩
      rw [bigSepL_cons, iSep_holds_iff] at h12
      rcases h12 with ⟨r_e, r_2, rfl, he_wp, _⟩
      exact reducible_of_wp_step1 (r_f := ResourceAlgebra.op r_0 (ResourceAlgebra.op r_1 r_2))
        hval hws (by convert hv using 1; ac_rfl) hs he_wp

/-- Extracting the pure postcondition `φ v` when the main thread evaluates to `Val v`. -/
private theorem adequateInv_post {φ : Val → Prop} {ρ : Cfg} {v : Val} {rest : List Expr}
    (hinv : AdequateInv (fun w => iPure (φ w)) 0 ρ) (hth : ρ.threads = .val v :: rest) :
    φ v := by
  rcases hinv with ⟨w, r_s, r_t, r_w, hws, hv, _, ht⟩
  rw [hth] at ht
  simp only [threadPoolWp] at ht
  rw [iSep_holds_iff] at ht
  rcases ht with ⟨r_e, r_rest, rfl, he_wp, _⟩
  rw [wp_val_eq] at he_wp
  have hfupd := fupd_holds_iff.mp he_wp
  have hrefl : WorldMap.Extends (World.restrict (le_refl 1) w) w := by
    rw [World.restrict_refl]; exact WorldMap.Extends.refl w
  have hv1 : ResourceAlgebra.valid
      (ResourceAlgebra.op (ResourceAlgebra.op r_e (HeapLangRes.ofMask (.ok Set.univ)))
        (ResourceAlgebra.op (ResourceAlgebra.op r_s r_rest) r_w)) := by
    convert hv using 1; ac_rfl
  obtain ⟨_, _, _, _, _, _, hφ⟩ :=
    hfupd 0 (le_refl 1) w (ResourceAlgebra.op r_s r_rest) r_w hrefl hws hv1
  exact iPure_holds_iff.mp hφ

/-! ### Main Adequacy and End-to-End Total Correctness Theorems -/

/-- Iris-style adequacy adapted for call permissions (Section 2 & Section 3 of `arXiv:2212.14126`):
if `ownCPFrag cps ⊢ wp Set.univ e (fun v => iPure (φ v))`, then every configuration reachable from
`⟨[e], State.withCallPerms cps⟩` is safe (`SafeCfg`) and satisfies `φ v` whenever the main thread
has evaluated to `Val v`. -/
public theorem wp_adequacy {cps : Multiset CP} {e : Expr} {φ : Val → Prop}
    (hwp : Entails (ownCPFrag cps) (wp Set.univ e fun v => iPure (φ v)))
    {ρ' : Cfg} (hsteps : TpSteps ⟨[e], State.withCallPerms cps⟩ ρ') :
    SafeCfg ρ' ∧ ∀ v rest, ρ'.threads = .val v :: rest → φ v := by
  obtain ⟨n, hn⟩ := tpSteps_iff_exists_tpStepsN.mp hsteps
  have hinv := adequateInv_stepsN hn (adequateInv_init hwp (0 + n))
  exact ⟨adequateInv_safe hinv, fun v rest hth => adequateInv_post hinv hth⟩

/-- `TpStep` preserves non-emptiness of the thread pool. -/
private theorem tpStep_threads_nonempty {ρ₁ ρ₂ : Cfg} {κ : List Observation}
    (h : TpStep ρ₁ κ ρ₂) : ρ₂.threads ≠ [] := by
  rcases tpStep_iff.mp h with ⟨t₁, t₂, e₁, e₂, efs, _, hth2, _⟩
  rw [hth2]
  cases t₁ <;> simp

/-- `TpSteps` preserves non-emptiness of the thread pool. -/
private theorem tpSteps_threads_nonempty {ρ₁ ρ₂ : Cfg}
    (h : TpSteps ρ₁ ρ₂) (hne : ρ₁.threads ≠ []) : ρ₂.threads ≠ [] := by
  induction h with
  | refl => exact hne
  | tail _ hstep _ =>
    rcases hstep with ⟨κ, htp⟩
    exact tpStep_threads_nonempty htp

/-- Well-founded induction showing that any safe configuration satisfying `enoughBurnsCfg`
terminates in a finite number of steps at an all-values `TerminalCfg`. -/
private theorem exists_terminal_of_enoughBurns_and_safe :
    ∀ ρ : Cfg, enoughBurnsCfg ρ → (∀ ρ', TpSteps ρ ρ' → SafeCfg ρ') →
      ∃ ρ_fin : Cfg, TpSteps ρ ρ_fin ∧ TerminalCfg ρ_fin := by
  intro ρ
  induction ρ using (InvImage.wf cfgSize wellFounded_sizeLT).induction with
  | h ρ ih =>
    intro hburn hsafe
    classical
    by_cases hterm : TerminalCfg ρ
    · exact ⟨ρ, .refl, hterm⟩
    · simp only [TerminalCfg, not_forall] at hterm
      rcases hterm with ⟨e, he_mem, hnotval⟩
      have hsafe_e := hsafe ρ .refl e he_mem
      have hred : Reducible e ρ.state := hsafe_e.resolve_left hnotval
      rcases reducible_iff.mp hred with ⟨κ, e₂, σ₂, efs, hprim⟩
      obtain ⟨t₁, t₂, hth⟩ := List.append_of_mem he_mem
      let ρ₁ : Cfg := ⟨t₁ ++ e₂ :: t₂ ++ efs, σ₂⟩
      have htp : TpStep ρ κ ρ₁ :=
        tpStep_iff.mpr ⟨t₁, t₂, e, e₂, efs, hth, rfl, hprim⟩
      obtain ⟨hlt, hburn₁⟩ := tpStep_sizeLT_and_enoughBurns hburn htp
      have hsafe₁ : ∀ ρ', TpSteps ρ₁ ρ' → SafeCfg ρ' :=
        fun ρ' h' => hsafe ρ' (.head ⟨κ, htp⟩ h')
      obtain ⟨ρ_fin, hsteps₁, hterm₁⟩ := ih ρ₁ hlt hburn₁ hsafe₁
      exact ⟨ρ_fin, .head ⟨κ, htp⟩ hsteps₁, hterm₁⟩

/-- End-to-end total correctness for HeapLang^< (combining Theorem 1 `no_infinite_executions`
with `wp_adequacy`): if `e` passes the syntactic burn check `enoughBurnsExpr e = true` and
satisfies `ownCPFrag cps ⊢ wp Set.univ e (fun v => iPure (φ v))`, then starting from
`ρ₀ = ⟨[e], State.withCallPerms cps⟩`:
1. `ρ₀` does not diverge (`¬ Diverges ρ₀`),
2. every reachable configuration is safe and satisfies `φ` on the main thread's return value, and
3. there exists a finite execution reaching a terminal all-values configuration whose main thread
   evaluates to some `v` with `φ v`. -/
public theorem safe_termination_of_wp_and_enoughBurns {cps : Multiset CP} {e : Expr}
    {φ : Val → Prop} (he : enoughBurnsExpr e = true)
    (hwp : Entails (ownCPFrag cps) (wp Set.univ e fun v => iPure (φ v))) :
    let ρ₀ : Cfg := ⟨[e], State.withCallPerms cps⟩
    (¬ Diverges ρ₀) ∧
    (∀ ρ', TpSteps ρ₀ ρ' → SafeCfg ρ' ∧ ∀ v rest, ρ'.threads = .val v :: rest → φ v) ∧
    (∃ ρ_fin v rest, TpSteps ρ₀ ρ_fin ∧ TerminalCfg ρ_fin ∧
      ρ_fin.threads = .val v :: rest ∧ φ v) := by
  intro ρ₀
  have hburn₀ : enoughBurnsCfg ρ₀ := by
    refine enoughBurnsCfg_iff.mpr ⟨fun e' he' => ?_, fun l v hl => ?_⟩
    · simp only [ρ₀, List.mem_singleton] at he'
      exact he' ▸ he
    · simp [ρ₀, State.withCallPerms_heap] at hl
  have hnodiv : ¬ Diverges ρ₀ := no_infinite_executions ρ₀ hburn₀
  have hall : ∀ ρ', TpSteps ρ₀ ρ' → SafeCfg ρ' ∧ ∀ v rest, ρ'.threads = .val v :: rest → φ v :=
    fun ρ' hsteps => wp_adequacy hwp hsteps
  obtain ⟨ρ_fin, hsteps_fin, hterm_fin⟩ :=
    exists_terminal_of_enoughBurns_and_safe ρ₀ hburn₀ (fun ρ' h => (hall ρ' h).1)
  have hne : ρ_fin.threads ≠ [] := tpSteps_threads_nonempty hsteps_fin (by simp [ρ₀])
  cases hth : ρ_fin.threads with
  | nil => exact absurd hth hne
  | cons e₀ rest =>
    have his : (toVal e₀).isSome := hterm_fin e₀ (by rw [hth]; exact List.mem_cons_self ..)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp his
    have he₀ : e₀ = .val v := toVal_eq_some_iff.mp hv
    subst he₀
    exact ⟨hnodiv, hall,
      ⟨ρ_fin, v, rest, hsteps_fin, hterm_fin, hth, (hall ρ_fin hsteps_fin).2 v rest hth⟩⟩

end Papers.arxiv_2212_14126
