module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Soares, Mário Pereira, "A Framework
   for the Automated Verification of Algebraic Effects and Handlers (extended version)",
   arXiv:2302.01265, https://arxiv.org/abs/2302.01265. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01265.KodaRuskey

/-!
# Exact Gray-Code Enumeration Theorem for the Koda-Ruskey Algorithm

This module extends `Papers.arxiv_2302_01265.KodaRuskey` with the full operational
enumeration theory of the effectful Koda-Ruskey implementation (`fig:koda-ruskey`, Section 5):

## Main definitions

- `collectWith`, `collectYields`: `Cslib.FreeM.foldFreeM`-based trace collectors interpreting
  `YieldEff` computations into `(result, finalBits, yieldedTrace)`.
- `DifferAtOneOn`, `IsGrayChainOn`: 1-bit Gray-code adjacency predicates on yielded traces.
- `sampleBranchingForest`: concrete 3-node branching forest `N 0 (N 1 E (N 2 E E)) E` with
  `5` valid colorings and nontrivial `finalForest` (`BBW`).

## Main results

- `collectWith_handleDeep_yieldHandler`, `collectWith_enumEff_ok`: exact trace-splicing and
  unconditional one-shot safety of `enumEff`.
- `collectWith_of_clientWP`, `collectYields_all_yield_pre`: soundness bridge transporting
  `ClientWP` proofs onto operational traces.
- `kodaRuskey_enumerates_gray_code`: proves that for every valid forest `f` starting from
  `whiteForest f bits₀`, `kodaRuskey f` succeeds without one-shot error, ends in `finalForest f`,
  preserves indices outside `f`, emits exactly `coloringCount f` valid colorings with no
  duplicates (`List.Nodup`), and transitions by flipping exactly one bit at each step
  (`IsGrayChainOn`).
- `kodaRuskey_nonvacuity_witness`: unconditional joint non-vacuity witness on
  `sampleBranchingForest` explicitly computing the 5-coloring Gray code
  `[WWW, BWW, BWB, BBB, BBW]`.
-/

public section

namespace Papers.arxiv_2302_01265

/-! ### `foldFreeM`-Based Trace Collector for `YieldEff` -/

/-- Generalized trace interpreter executing `EffComp Bits YieldEff α` from initial state `b`
via `Cslib.FreeM.foldFreeM`, delegating each `Yield` effect to a pure state-and-trace
transformer `onYield`. -/
def collectWith {α : Type} (onYield : Bits → Bits × List Bits)
    (c : EffComp Bits YieldEff α) : Bits → α × Bits × List Bits :=
  Cslib.FreeM.foldFreeM
    (fun a b => (a, b, []))
    (fun {ι} (op : StateEff Bits YieldEff ι) (k : ι → Bits → α × Bits × List Bits) =>
      match op with
      | .state sop =>
          match sop, k with
          | .get, k => fun b => k b b
          | .set b', k => fun _ => k .unit b'
      | .eff e =>
          match e, k with
          | .yield, k => fun b =>
              let p₁ := onYield b
              let p₂ := k .unit p₁.1
              (p₂.1, p₂.2.1, p₁.2 ++ p₂.2.2))
    c

/-- Standard `Yield` trace collector recording every yielded `Bits` snapshot without mutating
`bits` (`onYield b := (b, [b])`). -/
def collectYields {α : Type} (c : EffComp Bits YieldEff α) (b : Bits) :
    α × Bits × List Bits :=
  collectWith (fun s => (s, [s])) c b

theorem collectYields_eq_collectWith {α : Type} (c : EffComp Bits YieldEff α) (b : Bits) :
    collectYields c b = collectWith (fun s => (s, [s])) c b := by rfl

@[simp]
theorem collectWith_pure {α : Type} (onYield : Bits → Bits × List Bits) (a : α) (b : Bits) :
    collectWith onYield (pure a : EffComp Bits YieldEff α) b = (a, b, []) := by rfl

@[simp]
theorem collectWith_getState (onYield : Bits → Bits × List Bits) (b : Bits) :
    collectWith onYield (getState (E := YieldEff)) b = (b, b, []) := by
  unfold collectWith
  rw [foldFreeM_getState]

@[simp]
theorem collectWith_setState (onYield : Bits → Bits × List Bits) (b' b : Bits) :
    collectWith onYield (setState (E := YieldEff) b') b = (.unit, b', []) := by
  unfold collectWith
  rw [foldFreeM_setState]

@[simp]
theorem collectWith_modifyState (onYield : Bits → Bits × List Bits) (f : Bits → Bits) (b : Bits) :
    collectWith onYield (modifyState (E := YieldEff) f) b = (.unit, f b, []) := by
  unfold collectWith
  rw [foldFreeM_modifyState]

@[simp]
theorem collectWith_perform (onYield : Bits → Bits × List Bits) (b : Bits) :
    collectWith onYield (perform (σ := Bits) YieldEff.yield) b =
      (.unit, (onYield b).1, (onYield b).2) := by
  unfold collectWith
  rw [foldFreeM_perform]
  simp

theorem collectWith_bind {α β : Type} (onYield : Bits → Bits × List Bits)
    (c : EffComp Bits YieldEff α) (f : α → EffComp Bits YieldEff β) (b : Bits) :
    collectWith onYield (c >>= f) b =
      let (a, b₁, tr₁) := collectWith onYield c b
      let (res, b₂, tr₂) := collectWith onYield (f a) b₁
      (res, b₂, tr₁ ++ tr₂) := by
  induction c generalizing b with
  | pure a => rfl
  | liftBind op k ih =>
    cases op with
    | state sop =>
      cases sop with
      | get => exact ih b b
      | set b' => exact ih .unit b'
    | eff e =>
      cases e with
      | yield =>
        change (let p₁ := onYield b
          let p₂ := collectWith onYield (k .unit >>= f) p₁.1
          (p₂.1, p₂.2.1, p₁.2 ++ p₂.2.2)) = _
        cases hp : onYield b with
        | mk b₁ tr₁ =>
          dsimp only
          rw [ih .unit b₁]
          have hstep :
              collectWith onYield (.liftBind (.eff .yield) k) b =
                (let p₂ := collectWith onYield (k .unit) b₁
                 (p₂.1, p₂.2.1, tr₁ ++ p₂.2.2)) := by
            change (let p₁ := onYield b
              let p₂ := collectWith onYield (k .unit) p₁.1
              (p₂.1, p₂.2.1, p₁.2 ++ p₂.2.2)) = _
            rw [hp]
          rw [hstep]
          simp [List.append_assoc]

@[simp]
theorem collectWith_map {α β : Type} (onYield : Bits → Bits × List Bits)
    (f : α → β) (c : EffComp Bits YieldEff α) (b : Bits) :
    collectWith onYield (f <$> c) b =
      let p := collectWith onYield c b
      (f p.1, p.2.1, p.2.2) := by
  change collectWith onYield (c.map f) b = _
  rw [← Cslib.FreeM.bind_pure_comp, Cslib.FreeM.bind_eq_bind, collectWith_bind]
  simp

/-- `handleDeep (yieldHandler m) c` under `collectWith onYield` executes `c` using `m` as its
per-yield transformer whenever `m` succeeds unconditionally (never raising a `HandlerError`). -/
theorem collectWith_handleDeep_yieldHandler
    (onYield : Bits → Bits × List Bits)
    (m : EffComp Bits YieldEff (Except HandlerError PUnit))
    (hmOk : ∀ b, (collectWith onYield m b).1 = .ok .unit)
    (c : EffComp Bits YieldEff (Except HandlerError PUnit)) (b : Bits) :
    collectWith onYield (handleDeep (yieldHandler m) c) b =
      let p := collectWith (fun s => let q := collectWith onYield m s; (q.2.1, q.2.2)) c b
      (.ok p.1, p.2.1, p.2.2) := by
  induction c generalizing b with
  | pure a =>
    rw [Cslib.FreeM.pure_eq_pure, handleDeep_pure, yieldHandler_onValue, collectWith_map,
      collectWith_pure]
    rfl
  | liftBind op k ih =>
    cases op with
    | state sop =>
      cases sop with
      | get =>
        rw [handleDeep_liftBind_state]
        exact ih b b
      | set b'' =>
        rw [handleDeep_liftBind_state]
        exact ih .unit b''
    | eff e =>
      cases e with
      | yield =>
        rw [handleDeep_liftBind_eff, yieldHandler_onEffect, runBranch_embedInBranch_bind,
          collectWith_bind]
        have hm := hmOk b
        cases hmb : collectWith onYield m b with
        | mk resM restM =>
          rw [hmb] at hm
          dsimp only at hm
          subst hm
          rcases restM with ⟨b₁, tr₁⟩
          dsimp only
          rw [runBranch_continueK_true, collectWith_bind, ih .unit b₁]
          dsimp only
          rw [collectWith_pure]
          change (Except.ok _, _, tr₁ ++ (_ ++ [])) = _
          simp only [List.append_nil]
          change (Except.ok _, _, _) =
            (let p₁ := (collectWith onYield m b).2
             let p₂ := collectWith (fun s => let q := collectWith onYield m s; (q.2.1, q.2.2))
               (k .unit) p₁.1
             (Except.ok p₂.1, p₂.2.1, p₁.2 ++ p₂.2.2))
          rw [hmb]

/-- `enumEff f` never raises `HandlerError.continuationAlreadyResumed` for any forest `f`,
any `onYield`, and any initial array `b`. -/
theorem collectWith_enumEff_ok (f : Forest) (onYield : Bits → Bits × List Bits) (b : Bits) :
    (collectWith onYield (enumEff f) b).1 = .ok .unit := by
  induction f generalizing onYield b with
  | empty =>
    rw [enumEff_empty, collectWith_bind, collectWith_perform]
    dsimp only
    rw [collectWith_pure]
  | node i l r ihl ihr =>
    rw [enumEff_node, collectWith_bind, collectWith_getState]
    dsimp only
    by_cases hw : bitAt b i = .white
    · simp only [hw, ↓reduceIte]
      rw [collectWith_bind]
      have hr := ihr onYield b
      cases hrb : collectWith onYield (enumEff r) b with
      | mk resR restR =>
        rw [hrb] at hr; dsimp only at hr; subst hr
        dsimp only
        rw [collectWith_bind, collectWith_modifyState]
        dsimp only
        rw [collectWith_bind, collectWith_handleDeep_yieldHandler onYield (enumEff r) (ihr onYield)]
        dsimp only
        rw [collectWith_pure]
        exact ihl _ _
    · simp only [hw, ↓reduceIte]
      rw [collectWith_bind, collectWith_bind,
        collectWith_handleDeep_yieldHandler onYield (enumEff r) (ihr onYield)]
      dsimp only
      rw [collectWith_pure]
      dsimp only
      have hl := ihl (fun s => let p := collectWith onYield (enumEff r) s; (p.2.1, p.2.2)) b
      cases hlb : collectWith
          (fun s => let p := collectWith onYield (enumEff r) s; (p.2.1, p.2.2)) (enumEff l) b with
      | mk resL restL =>
        rw [hlb] at hl; dsimp only at hl; subst hl
        dsimp only
        rw [collectWith_bind, collectWith_modifyState]
        exact ihr onYield _

/-! ### Bridge Between `ClientWP` and `collectWith` / `collectYields` -/

/-- Soundness bridge between `ClientWP` and `collectWith`: if `onYield` respects the protocol
postcondition whenever `P.pre .yield b` holds, then `collectWith onYield c b` satisfies `Post`. -/
theorem collectWith_of_clientWP {α : Type}
    (P : Protocol Bits YieldEff) (Post : Bits → α → Prop)
    (onYield : Bits → Bits × List Bits)
    (hon : ∀ b, P.pre .yield b → P.post .yield b (onYield b).1 .unit)
    {c : EffComp Bits YieldEff α} {b : Bits}
    (hc : ClientWP P Post c b) :
    Post (collectWith onYield c b).2.1 (collectWith onYield c b).1 := by
  induction c generalizing b with
  | pure a =>
    rw [Cslib.FreeM.pure_eq_pure, clientWP_pure] at hc
    exact hc
  | liftBind op k ih =>
    cases op with
    | state sop =>
      cases sop with
      | get =>
        rw [clientWP_liftBind_get] at hc
        exact ih b hc
      | set b' =>
        rw [clientWP_liftBind_set] at hc
        exact ih .unit hc
    | eff e =>
      cases e with
      | yield =>
        rw [clientWP_liftBind_eff_iff] at hc
        exact ih .unit (hc.2 (onYield b).1 .unit (hon b hc.1))

/-- Every snapshot emitted by `collectYields` (`onYield b = (b, [b])`) satisfies `P.pre .yield`
when `c` verifies under `P` and `P.post .yield b b .unit` holds on valid yield states. -/
theorem collectYields_all_yield_pre {α : Type}
    (P : Protocol Bits YieldEff) (Post : Bits → α → Prop)
    (hrefl : ∀ b, P.pre .yield b → P.post .yield b b .unit)
    {c : EffComp Bits YieldEff α} {b : Bits}
    (hc : ClientWP P Post c b) :
    ∀ x ∈ (collectYields c b).2.2, P.pre .yield x := by
  induction c generalizing b with
  | pure a =>
    intro x hx
    cases hx
  | liftBind op k ih =>
    cases op with
    | state sop =>
      cases sop with
      | get =>
        rw [clientWP_liftBind_get] at hc
        exact ih b hc
      | set b' =>
        rw [clientWP_liftBind_set] at hc
        exact ih .unit hc
    | eff e =>
      cases e with
      | yield =>
        rw [clientWP_liftBind_eff_iff] at hc
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hc.1
        · exact ih .unit (hc.2 b .unit (hrefl b hc.1)) x hx'

/-! ### 1-Bit Gray-Code Adjacency & Exact Enumeration Theorem -/

/-- Two bit arrays differ at **exactly one** index `j` satisfying `Region j` (the 1-bit
Gray-code adjacency condition of Koda–Ruskey 1993). -/
def DifferAtOneOn (Region : ℕ → Prop) (b₁ b₂ : Bits) : Prop :=
  ∃ j, Region j ∧ bitAt b₁ j ≠ bitAt b₂ j ∧
    ∀ k, k ≠ j → bitAt b₁ k = bitAt b₂ k

/-- Adjacent elements in a trace differ at exactly one index inside `Region`. -/
def IsGrayChainOn (Region : ℕ → Prop) : List Bits → Prop
  | [] => True
  | [_] => True
  | b₁ :: b₂ :: rest => DifferAtOneOn Region b₁ b₂ ∧ IsGrayChainOn Region (b₂ :: rest)

private theorem isGrayChainOn_mono {R₁ R₂ : ℕ → Prop} (hsub : ∀ i, R₁ i → R₂ i)
    {tr : List Bits} (h : IsGrayChainOn R₁ tr) : IsGrayChainOn R₂ tr := by
  induction tr with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys =>
      rcases h with ⟨⟨j, hj, hne, hrest⟩, htail⟩
      exact ⟨⟨j, hsub j hj, hne, hrest⟩, ih htail⟩

private theorem isGrayChainOn_append {R : ℕ → Prop} {l₁ l₂ : List Bits}
    (h₁ : IsGrayChainOn R l₁) (h₂ : IsGrayChainOn R l₂)
    (hlink : ∀ a b, l₁.getLast? = some a → l₂.head? = some b → DifferAtOneOn R a b) :
    IsGrayChainOn R (l₁ ++ l₂) := by
  induction l₁ with
  | nil => exact h₂
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases l₂ with
      | nil => trivial
      | cons y ys => exact ⟨hlink x y rfl rfl, h₂⟩
    | cons x₂ xs' =>
      exact ⟨h₁.1, ih h₁.2 fun a b ha hb => hlink a b (by simpa using ha) hb⟩

private theorem head?_append_of_some {α : Type*} {l₁ l₂ : List α} {a : α}
    (h : l₁.head? = some a) : (l₁ ++ l₂).head? = some a := by
  cases l₁ with
  | nil => cases h
  | cons x xs => exact h

private theorem getLast?_append_of_some {α : Type*} {l₁ l₂ : List α} {b : α}
    (h : l₂.getLast? = some b) : (l₁ ++ l₂).getLast? = some b := by
  cases l₂ with
  | nil => cases h
  | cons y ys =>
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y ys)]
    exact h

/-- Inductive contract on a per-yield trace transformer `onYield` over ghost stack `baton`. -/
private structure YieldTransformerSpec (n K : ℕ) (baton : List Forest)
    (OuterOK : Bits → Prop) (onYield : Bits → Bits × List Bits) : Prop where
  pos : 0 < K
  preservesOK : ∀ b, b.size = n → OuterOK b → OuterOK (onYield b).1
  sizeOut : ∀ b, b.size = n → OuterOK b → (onYield b).1.size = n
  frameOut : ∀ b, b.size = n → OuterOK b →
    ∀ j, ¬ memStack j baton → bitAt (onYield b).1 j = bitAt b j
  invOut : ∀ b, b.size = n → OuterOK b → inverse baton b (onYield b).1
  len : ∀ b, b.size = n → OuterOK b → (onYield b).2.length = K
  head : ∀ b, b.size = n → OuterOK b → (onYield b).2.head? = some b
  last : ∀ b, b.size = n → OuterOK b → (onYield b).2.getLast? = some (onYield b).1
  memSize : ∀ b, b.size = n → OuterOK b → ∀ x ∈ (onYield b).2, x.size = n
  memFrame : ∀ b, b.size = n → OuterOK b →
    ∀ x ∈ (onYield b).2, ∀ j, ¬ memStack j baton → bitAt x j = bitAt b j
  nodup : ∀ b, b.size = n → OuterOK b → (onYield b).2.Nodup
  gray : ∀ b, b.size = n → OuterOK b → IsGrayChainOn (fun j => memStack j baton) (onYield b).2
  okCongr : ∀ b₁ b₂, (∀ j, memStack j baton → bitAt b₂ j = bitAt b₁ j) →
    (OuterOK b₁ ↔ OuterOK b₂)
  okOfInverse : ∀ b₁ b₂, OuterOK b₁ → inverse baton b₁ b₂ → OuterOK b₂

private theorem collectWith_enumEff_post (f : Forest) (baton : List Forest) (n K : ℕ)
    (OuterOK : Bits → Prop) (onYield : Bits → Bits × List Bits)
    (hvalid : validNumsForest f n) (hdisj : disjointStack f baton)
    (hspec : YieldTransformerSpec n K baton OuterOK onYield)
    {b₀ : Bits} (hb₀ : b₀.size = n) (hany : anyForest f b₀) (hok : OuterOK b₀) :
    enumPost f baton n b₀ (collectWith onYield (enumEff f) b₀).2.1
      (collectWith onYield (enumEff f) b₀).1 := by
  have hwp := enumEff_verifies f baton n b₀ hvalid hdisj hany hb₀
  refine collectWith_of_clientWP (yieldProtocol f baton n b₀) (enumPost f baton n b₀) onYield
    ?_ hwp
  intro b hpre
  rw [yieldProtocol_pre_iff] at hpre
  rcases hpre with ⟨hbSize, _, _, hbBaton⟩
  have hokB : OuterOK b := by
    rcases hbBaton with hu | hinv
    · exact (hspec.okCongr b₀ b ((unchanged_iff ..).mp hu)).mp hok
    · exact hspec.okOfInverse b₀ b hok hinv
  rw [yieldProtocol_post_iff]
  exact ⟨hspec.sizeOut b hbSize hokB, hspec.frameOut b hbSize hokB, hspec.invOut b hbSize hokB⟩

private theorem collectWith_enumEff_gray_spec (f : Forest) (baton : List Forest) (n K : ℕ)
    (OuterOK : Bits → Prop) (onYield : Bits → Bits × List Bits)
    (hvalid : validNumsForest f n) (hdisj : disjointStack f baton)
    (hspec : YieldTransformerSpec n K baton OuterOK onYield) :
    ∀ b₀ : Bits, b₀.size = n → anyForest f b₀ → OuterOK b₀ →
      let p := collectWith onYield (enumEff f) b₀
      let bFin := p.2.1
      let tr := p.2.2
      enumPost f baton n b₀ bFin p.1 ∧
      OuterOK bFin ∧
      tr.length = coloringCount f * K ∧
      tr.head? = some b₀ ∧
      tr.getLast? = some bFin ∧
      (∀ x ∈ tr, x.size = n ∧
        ∀ j, ¬ memForest j f → ¬ memStack j baton → bitAt x j = bitAt b₀ j) ∧
      tr.Nodup ∧
      IsGrayChainOn (fun j => memForest j f ∨ memStack j baton) tr := by
  induction f generalizing baton K OuterOK onYield with
  | empty =>
    intro b₀ hb₀ _ hok
    have htr : collectWith onYield (enumEff .empty) b₀ =
        (.ok .unit, (onYield b₀).1, (onYield b₀).2) := by
      rw [enumEff_empty, collectWith_bind, collectWith_perform]
      dsimp only
      rw [collectWith_pure]
      simp
    have hpost := collectWith_enumEff_post .empty baton n K OuterOK onYield hvalid hdisj hspec
      hb₀ ((anyForest_empty b₀).mpr trivial) hok
    rw [htr] at hpost ⊢
    refine ⟨hpost, hspec.preservesOK b₀ hb₀ hok, by simp [hspec.len b₀ hb₀ hok],
      hspec.head b₀ hb₀ hok, hspec.last b₀ hb₀ hok,
      fun x hx => ⟨hspec.memSize b₀ hb₀ hok x hx,
        fun j _ hjB => hspec.memFrame b₀ hb₀ hok x hx j hjB⟩,
      hspec.nodup b₀ hb₀ hok,
      isGrayChainOn_mono (fun _ h => Or.inr h) (hspec.gray b₀ hb₀ hok)⟩
  | node i l r ihl ihr =>
    intro b₀ hb₀ hany hok
    have hvalidNode := hvalid
    rw [validNumsForest_node_iff] at hvalid
    rcases hvalid with ⟨hiLt, hiL, hiR, hdisjLR, hvL, hvR⟩
    have hdisjR : disjointStack r baton := (disjointStack_iff ..).mpr fun g hg =>
      (disjointForest_iff ..).mpr fun j hj =>
        (disjointForest_iff ..).mp ((disjointStack_iff ..).mp hdisj g hg) j
          ((memForest_node_iff ..).mpr (Or.inr (Or.inr hj)))
    have hdisjL : disjointStack l (r :: baton) := (disjointStack_cons_iff ..).mpr
      ⟨hdisjLR, (disjointStack_iff ..).mpr fun g hg =>
        (disjointForest_iff ..).mpr fun j hj =>
          (disjointForest_iff ..).mp ((disjointStack_iff ..).mp hdisj g hg) j
            ((memForest_node_iff ..).mpr (Or.inr (Or.inl hj)))⟩
    have hiNotBaton : ¬ memStack i baton :=
      disjointStack_symm_mem hdisj ((memForest_node_iff ..).mpr (Or.inl rfl))
    let onYieldR : Bits → Bits × List Bits :=
      fun s => let p := collectWith onYield (enumEff r) s; (p.2.1, p.2.2)
    let OuterOKR : Bits → Prop := fun b => anyForest r b ∧ OuterOK b
    have hspecR : YieldTransformerSpec n (coloringCount r * K) (r :: baton) OuterOKR onYieldR :=
      { pos := Nat.mul_pos (coloringCount_pos r) hspec.pos
        preservesOK := fun b hb ⟨hanyR, hokB⟩ => by
          have h := ihr baton K OuterOK onYield hvR hdisjR hspec b hb hanyR hokB
          have hpost := (enumPost_iff ..).mp h.1
          exact ⟨(anyForest_iff ..).mpr (((inverse_cons_iff r baton b _).mp hpost.2.2.2).1.elim
            (fun x => Or.inr x.2) (fun x => Or.inl x.2)), h.2.1⟩
        sizeOut := fun b hb ⟨hanyR, hokB⟩ =>
          ((enumPost_iff ..).mp
            (ihr baton K OuterOK onYield hvR hdisjR hspec b hb hanyR hokB).1).2.1
        frameOut := fun b hb ⟨hanyR, hokB⟩ j hj => by
          rw [memStack_cons_iff] at hj
          exact ((enumPost_iff ..).mp
            (ihr baton K OuterOK onYield hvR hdisjR hspec b hb hanyR hokB).1).2.2.1 j
            (fun h => hj (Or.inl h)) (fun h => hj (Or.inr h))
        invOut := fun b hb ⟨hanyR, hokB⟩ =>
          ((enumPost_iff ..).mp
            (ihr baton K OuterOK onYield hvR hdisjR hspec b hb hanyR hokB).1).2.2.2
        len := fun b hb ⟨hanyR, hokB⟩ =>
          (ihr baton K OuterOK onYield hvR hdisjR hspec b hb hanyR hokB).2.2.1
        head := fun b hb ⟨hanyR, hokB⟩ =>
          (ihr baton K OuterOK onYield hvR hdisjR hspec b hb hanyR hokB).2.2.2.1
        last := fun b hb ⟨hanyR, hokB⟩ =>
          (ihr baton K OuterOK onYield hvR hdisjR hspec b hb hanyR hokB).2.2.2.2.1
        memSize := fun b hb ⟨hanyR, hokB⟩ x hx =>
          ((ihr baton K OuterOK onYield hvR hdisjR hspec b hb hanyR hokB).2.2.2.2.2.1 x hx).1
        memFrame := fun b hb ⟨hanyR, hokB⟩ x hx j hj => by
          rw [memStack_cons_iff] at hj
          exact ((ihr baton K OuterOK onYield hvR hdisjR hspec b hb hanyR hokB).2.2.2.2.2.1
            x hx).2 j (fun h => hj (Or.inl h)) (fun h => hj (Or.inr h))
        nodup := fun b hb ⟨hanyR, hokB⟩ =>
          (ihr baton K OuterOK onYield hvR hdisjR hspec b hb hanyR hokB).2.2.2.2.2.2.1
        gray := fun b hb ⟨hanyR, hokB⟩ =>
          isGrayChainOn_mono (fun j hj => (memStack_cons_iff j r baton).mpr hj)
            (ihr baton K OuterOK onYield hvR hdisjR hspec b hb hanyR hokB).2.2.2.2.2.2.2
        okCongr := fun b₁ b₂ heq => by
          have hrW : whiteForest r b₁ ↔ whiteForest r b₂ :=
            whiteForest_congr fun j hj => heq j ((memStack_cons_iff j r baton).mpr (Or.inl hj))
          have hrF : finalForest r b₁ ↔ finalForest r b₂ :=
            finalForest_congr fun j hj => heq j ((memStack_cons_iff j r baton).mpr (Or.inl hj))
          have ho : OuterOK b₁ ↔ OuterOK b₂ :=
            hspec.okCongr b₁ b₂ fun j hj => heq j ((memStack_cons_iff j r baton).mpr (Or.inr hj))
          dsimp only [OuterOKR]
          rw [anyForest_iff, anyForest_iff, hrW, hrF, ho]
        okOfInverse := fun b₁ b₂ ⟨_, hok₁⟩ hinv => by
          rw [inverse_cons_iff] at hinv
          refine ⟨(anyForest_iff ..).mpr (hinv.1.elim (fun x => Or.inr x.2) (fun x => Or.inl x.2)),
            ?_⟩
          cases he : evenForest r
          · simp only [he, Bool.false_eq_true, ↓reduceIte] at hinv
            exact hspec.okOfInverse b₁ b₂ hok₁ hinv.2
          · simp only [he, ↓reduceIte] at hinv
            exact (hspec.okCongr b₁ b₂ ((unchanged_iff ..).mp hinv.2)).mp hok₁ }
    have hPostAll := collectWith_enumEff_post (.node i l r) baton n K OuterOK onYield
      hvalidNode hdisj hspec hb₀ hany hok
    have hOkAll : OuterOK (collectWith onYield (enumEff (.node i l r)) b₀).2.1 := by
      have hinv := ((enumPost_iff ..).mp hPostAll).2.2.2
      rw [inverse_cons_iff] at hinv
      cases he : evenForest (.node i l r)
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at hinv
        exact hspec.okOfInverse b₀ _ hok hinv.2
      · simp only [he, ↓reduceIte] at hinv
        exact (hspec.okCongr b₀ _ ((unchanged_iff ..).mp hinv.2)).mp hok
    refine ⟨hPostAll, hOkAll, ?_⟩
    by_cases hwhite : bitAt b₀ i = .white
    · have hw₀ : whiteForest (.node i l r) b₀ := by
        rcases (anyForest_iff ..).mp hany with hw | hf
        · exact hw
        · rw [finalForest_node_iff] at hf
          have : Color.white = Color.black := hwhite.symm.trans hf.1
          cases this
      rw [whiteForest_node_iff] at hw₀
      rcases hw₀ with ⟨_, hwL₀, hwR₀⟩
      have hR := ihr baton K OuterOK onYield hvR hdisjR hspec b₀ hb₀
        ((anyForest_iff ..).mpr (Or.inl hwR₀)) hok
      have hRpost := (enumPost_iff ..).mp hR.1
      set pR := collectWith onYield (enumEff r) b₀ with hpR_def
      have hpR_ok : pR.1 = .ok .unit := hRpost.1
      set b₁ := pR.2.1
      set tr₁ := pR.2.2
      set b₂ := setBit b₁ i .black
      have hb₁Size : b₁.size = n := hRpost.2.1
      have hiLt₁ : i < b₁.size := hb₁Size ▸ hiLt
      have hb₂Size : b₂.size = n := by simp [b₂, hb₁Size]
      have hbitI₁ : bitAt b₁ i = .white := by rw [hRpost.2.2.1 i hiR hiNotBaton, hwhite]
      have hbitI₂ : bitAt b₂ i = .black := bitAt_setBit_self hiLt₁ .black
      have hwL₂ : whiteForest l b₂ := by
        refine (whiteForest_congr ?_).mp hwL₀
        intro j hjL
        rw [bitAt_setBit_ne b₁ (i := i) (j := j) (fun h => hiL (h ▸ hjL)) .black,
          hRpost.2.2.1 j (fun hjR => (disjointForest_iff ..).mp hdisjLR j hjL hjR)
            (disjointStack_symm_mem hdisj ((memForest_node_iff ..).mpr (Or.inr (Or.inl hjL))))]
      have hanyR₂ : anyForest r b₂ := by
        have hinvR := hRpost.2.2.2
        rw [inverse_cons_iff] at hinvR
        rcases hinvR.1 with ⟨_, hf⟩ | ⟨_, hw⟩
        · exact (anyForest_iff ..).mpr (Or.inr ((finalForest_congr fun j hj =>
            bitAt_setBit_ne b₁ (i := i) (j := j) (fun h => hiR (h ▸ hj)) .black).mp hf))
        · exact (anyForest_iff ..).mpr (Or.inl ((whiteForest_congr fun j hj =>
            bitAt_setBit_ne b₁ (i := i) (j := j) (fun h => hiR (h ▸ hj)) .black).mp hw))
      have hok₂ : OuterOK b₂ :=
        (hspec.okCongr b₁ b₂ fun j hj =>
          bitAt_setBit_ne b₁ (i := i) (j := j) (fun h => hiNotBaton (h ▸ hj)) .black).mp hR.2.1
      have hL := ihl (r :: baton) (coloringCount r * K) OuterOKR onYieldR hvL hdisjL hspecR
        b₂ hb₂Size ((anyForest_iff ..).mpr (Or.inl hwL₂)) ⟨hanyR₂, hok₂⟩
      have hLpost := (enumPost_iff ..).mp hL.1
      set pL := collectWith onYieldR (enumEff l) b₂ with hpL_def
      set b₃ := pL.2.1
      set tr₃ := pL.2.2
      have hEval :
          collectWith onYield (enumEff (.node i l r)) b₀ = (.ok .unit, b₃, tr₁ ++ tr₃) := by
        rw [enumEff_node, collectWith_bind, collectWith_getState]
        dsimp only
        simp only [hwhite, ↓reduceIte]
        rw [collectWith_bind, ← hpR_def]
        cases hpR : pR with
        | mk resR restR =>
          rw [hpR] at hpR_ok; dsimp only at hpR_ok; subst hpR_ok
          rcases restR with ⟨b₁', tr₁'⟩
          dsimp only
          rw [collectWith_bind, collectWith_modifyState]
          dsimp only
          rw [collectWith_bind, collectWith_handleDeep_yieldHandler onYield (enumEff r)
            (collectWith_enumEff_ok r onYield)]
          dsimp only
          rw [collectWith_pure]
          dsimp only
          have hb₁eq : b₁' = b₁ := by simp [b₁, hpR]
          have htr₁eq : tr₁' = tr₁ := by simp [tr₁, hpR]
          subst hb₁eq htr₁eq
          change (pL.1, b₃, [] ++ (tr₁ ++ ([] ++ (tr₃ ++ [])))) = (.ok .unit, b₃, tr₁ ++ tr₃)
          rw [hLpost.1]
          simp
      rw [hEval]
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.length_append, hR.2.2.1, hL.2.2.1, coloringCount_node,
          Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_assoc]
      · exact head?_append_of_some hR.2.2.2.1
      · exact getLast?_append_of_some hL.2.2.2.2.1
      · intro x hx
        rcases List.mem_append.mp hx with hx₁ | hx₃
        · obtain ⟨hxSize, hxFrame⟩ := hR.2.2.2.2.2.1 x hx₁
          exact ⟨hxSize, fun j hjF hjB =>
            hxFrame j (fun hr => hjF ((memForest_node_iff ..).mpr (Or.inr (Or.inr hr)))) hjB⟩
        · obtain ⟨hxSize, hxFrame⟩ := hL.2.2.2.2.2.1 x hx₃
          refine ⟨hxSize, fun j hjF hjB => ?_⟩
          have hjL : ¬ memForest j l :=
            fun h => hjF ((memForest_node_iff ..).mpr (Or.inr (Or.inl h)))
          have hjRB : ¬ memStack j (r :: baton) := by
            rw [memStack_cons_iff]
            exact fun h =>
              h.elim (fun hr => hjF ((memForest_node_iff ..).mpr (Or.inr (Or.inr hr)))) hjB
          have hne : j ≠ i := fun h => hjF ((memForest_node_iff ..).mpr (Or.inl h))
          rw [hxFrame j hjL hjRB, bitAt_setBit_ne b₁ hne .black,
            hRpost.2.2.1 j (fun hr => hjF ((memForest_node_iff ..).mpr (Or.inr (Or.inr hr)))) hjB]
      · rw [List.nodup_append]
        refine ⟨hR.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.1, fun x hx₁ y hy₃ heq => ?_⟩
        subst heq
        have hxW : bitAt x i = .white := by
          rw [(hR.2.2.2.2.2.1 x hx₁).2 i hiR hiNotBaton, hwhite]
        have hxB : bitAt x i = .black := by
          have hiRB : ¬ memStack i (r :: baton) := by
            rw [memStack_cons_iff]
            exact fun h => h.elim hiR hiNotBaton
          rw [(hL.2.2.2.2.2.1 x hy₃).2 i hiL hiRB, hbitI₂]
        have : Color.white = Color.black := hxW.symm.trans hxB
        cases this
      · refine isGrayChainOn_append
          (isGrayChainOn_mono
            (fun j hj => hj.elim
              (fun hr => Or.inl ((memForest_node_iff ..).mpr (Or.inr (Or.inr hr)))) Or.inr)
            hR.2.2.2.2.2.2.2)
          (isGrayChainOn_mono (fun j hj => by
            rcases hj with hl | hrb
            · exact Or.inl ((memForest_node_iff ..).mpr (Or.inr (Or.inl hl)))
            · rw [memStack_cons_iff] at hrb
              exact hrb.elim
                (fun hr => Or.inl ((memForest_node_iff ..).mpr (Or.inr (Or.inr hr)))) Or.inr)
            hL.2.2.2.2.2.2.2) ?_
        intro a b ha hb
        rw [hR.2.2.2.2.1] at ha
        rw [hL.2.2.2.1] at hb
        cases ha; cases hb
        refine ⟨i, Or.inl ((memForest_node_iff ..).mpr (Or.inl rfl)), ?_,
          fun k hk => (bitAt_setBit_ne b₁ hk .black).symm⟩
        rw [hbitI₁, hbitI₂]
        decide
    · have hf₀ : finalForest (.node i l r) b₀ := by
        rcases (anyForest_iff ..).mp hany with hw | hf
        · rw [whiteForest_node_iff] at hw
          exact False.elim (hwhite hw.1)
        · exact hf
      rw [finalForest_node_iff] at hf₀
      rcases hf₀ with ⟨hbitI₀, hfL₀, hR₀⟩
      have hanyR₀ : anyForest r b₀ := by
        cases heL : evenForest l
        · simp only [heL, Bool.false_eq_true, ↓reduceIte] at hR₀
          exact (anyForest_iff ..).mpr (Or.inl hR₀)
        · simp only [heL, ↓reduceIte] at hR₀
          exact (anyForest_iff ..).mpr (Or.inr hR₀)
      have hL := ihl (r :: baton) (coloringCount r * K) OuterOKR onYieldR hvL hdisjL hspecR
        b₀ hb₀ ((anyForest_iff ..).mpr (Or.inr hfL₀)) ⟨hanyR₀, hok⟩
      have hLpost := (enumPost_iff ..).mp hL.1
      set pL := collectWith onYieldR (enumEff l) b₀ with hpL_def
      have hpL_ok : pL.1 = .ok .unit := hLpost.1
      set b₁ := pL.2.1
      set tr₁ := pL.2.2
      set b₂ := setBit b₁ i .white
      have hb₁Size : b₁.size = n := hLpost.2.1
      have hiLt₁ : i < b₁.size := hb₁Size ▸ hiLt
      have hb₂Size : b₂.size = n := by simp [b₂, hb₁Size]
      have hiRB : ¬ memStack i (r :: baton) := by
        rw [memStack_cons_iff]
        exact fun h => h.elim hiR hiNotBaton
      have hbitI₁ : bitAt b₁ i = .black := by rw [hLpost.2.2.1 i hiL hiRB, hbitI₀]
      have hbitI₂ : bitAt b₂ i = .white := bitAt_setBit_self hiLt₁ .white
      have hanyR₂ : anyForest r b₂ := by
        rcases (anyForest_iff ..).mp hL.2.1.1 with hw | hf
        · exact (anyForest_iff ..).mpr (Or.inl ((whiteForest_congr fun j hj =>
            bitAt_setBit_ne b₁ (i := i) (j := j) (fun h => hiR (h ▸ hj)) .white).mp hw))
        · exact (anyForest_iff ..).mpr (Or.inr ((finalForest_congr fun j hj =>
            bitAt_setBit_ne b₁ (i := i) (j := j) (fun h => hiR (h ▸ hj)) .white).mp hf))
      have hok₂ : OuterOK b₂ :=
        (hspec.okCongr b₁ b₂ fun j hj =>
          bitAt_setBit_ne b₁ (i := i) (j := j) (fun h => hiNotBaton (h ▸ hj)) .white).mp hL.2.1.2
      have hR := ihr baton K OuterOK onYield hvR hdisjR hspec b₂ hb₂Size hanyR₂ hok₂
      have hRpost := (enumPost_iff ..).mp hR.1
      set pR := collectWith onYield (enumEff r) b₂ with hpR_def
      set b₃ := pR.2.1
      set tr₃ := pR.2.2
      have hEval :
          collectWith onYield (enumEff (.node i l r)) b₀ = (.ok .unit, b₃, tr₁ ++ tr₃) := by
        rw [enumEff_node, collectWith_bind, collectWith_getState]
        dsimp only
        simp only [hwhite, ↓reduceIte]
        rw [collectWith_bind, collectWith_bind,
          collectWith_handleDeep_yieldHandler onYield (enumEff r)
            (collectWith_enumEff_ok r onYield)]
        dsimp only
        rw [collectWith_pure]
        dsimp only
        rw [← hpL_def]
        cases hpL : pL with
        | mk resL restL =>
          rw [hpL] at hpL_ok; dsimp only at hpL_ok; subst hpL_ok
          rcases restL with ⟨b₁', tr₁'⟩
          dsimp only
          rw [collectWith_bind, collectWith_modifyState]
          dsimp only
          have hb₁eq : b₁' = b₁ := by simp [b₁, hpL]
          have htr₁eq : tr₁' = tr₁ := by simp [tr₁, hpL]
          subst hb₁eq htr₁eq
          change (pR.1, b₃, [] ++ ((tr₁ ++ []) ++ ([] ++ tr₃))) = (.ok .unit, b₃, tr₁ ++ tr₃)
          rw [hRpost.1]
          simp
      rw [hEval]
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.length_append, hL.2.2.1, hR.2.2.1, coloringCount_node,
          Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_assoc, Nat.add_comm]
      · exact head?_append_of_some hL.2.2.2.1
      · exact getLast?_append_of_some hR.2.2.2.2.1
      · intro x hx
        rcases List.mem_append.mp hx with hx₁ | hx₃
        · obtain ⟨hxSize, hxFrame⟩ := hL.2.2.2.2.2.1 x hx₁
          refine ⟨hxSize, fun j hjF hjB => ?_⟩
          have hjL : ¬ memForest j l :=
            fun h => hjF ((memForest_node_iff ..).mpr (Or.inr (Or.inl h)))
          have hjRB : ¬ memStack j (r :: baton) := by
            rw [memStack_cons_iff]
            exact fun h =>
              h.elim (fun hr => hjF ((memForest_node_iff ..).mpr (Or.inr (Or.inr hr)))) hjB
          exact hxFrame j hjL hjRB
        · obtain ⟨hxSize, hxFrame⟩ := hR.2.2.2.2.2.1 x hx₃
          refine ⟨hxSize, fun j hjF hjB => ?_⟩
          have hjL : ¬ memForest j l :=
            fun h => hjF ((memForest_node_iff ..).mpr (Or.inr (Or.inl h)))
          have hjRB : ¬ memStack j (r :: baton) := by
            rw [memStack_cons_iff]
            exact fun h =>
              h.elim (fun hr => hjF ((memForest_node_iff ..).mpr (Or.inr (Or.inr hr)))) hjB
          have hne : j ≠ i := fun h => hjF ((memForest_node_iff ..).mpr (Or.inl h))
          rw [hxFrame j (fun hr => hjF ((memForest_node_iff ..).mpr (Or.inr (Or.inr hr)))) hjB,
            bitAt_setBit_ne b₁ hne .white, hLpost.2.2.1 j hjL hjRB]
      · rw [List.nodup_append]
        refine ⟨hL.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.1, fun x hx₁ y hy₃ heq => ?_⟩
        subst heq
        have hxB : bitAt x i = .black := by
          rw [(hL.2.2.2.2.2.1 x hx₁).2 i hiL hiRB, hbitI₀]
        have hxW : bitAt x i = .white := by
          rw [(hR.2.2.2.2.2.1 x hy₃).2 i hiR hiNotBaton, hbitI₂]
        have : Color.black = Color.white := hxB.symm.trans hxW
        cases this
      · refine isGrayChainOn_append
          (isGrayChainOn_mono (fun j hj => by
            rcases hj with hl | hrb
            · exact Or.inl ((memForest_node_iff ..).mpr (Or.inr (Or.inl hl)))
            · rw [memStack_cons_iff] at hrb
              exact hrb.elim
                (fun hr => Or.inl ((memForest_node_iff ..).mpr (Or.inr (Or.inr hr)))) Or.inr)
            hL.2.2.2.2.2.2.2)
          (isGrayChainOn_mono
            (fun j hj => hj.elim
              (fun hr => Or.inl ((memForest_node_iff ..).mpr (Or.inr (Or.inr hr)))) Or.inr)
            hR.2.2.2.2.2.2.2) ?_
        intro a b ha hb
        rw [hL.2.2.2.2.1] at ha
        rw [hR.2.2.2.1] at hb
        cases ha; cases hb
        refine ⟨i, Or.inl ((memForest_node_iff ..).mpr (Or.inl rfl)), ?_,
          fun k hk => (bitAt_setBit_ne b₁ hk .white).symm⟩
        rw [hbitI₁, hbitI₂]
        decide

/-- **Exact Gray-Code Enumeration Theorem for `koda_ruskey` (Section 5, Fig. 2)**:
starting from any valid forest `f` and all-white array `bits₀`,
`collectYields (kodaRuskey f) bits₀`:
1. succeeds without one-shot error (`.ok .unit`),
2. ends in `finalForest f` preserving array length and all indices outside `f`,
3. yields **exact cardinality** `coloringCount f` snapshots,
4. begins at `bits₀` and ends at `bFin`,
5. yields only valid colorings (`validColoring f x`),
6. yields **no duplicates** (`tr.Nodup`), and
7. forms a **1-bit Gray code** (`IsGrayChainOn (fun j => memForest j f) tr`). -/
theorem kodaRuskey_enumerates_gray_code (f : Forest) (bits₀ : Bits)
    (hvalid : validNumsForest f bits₀.size) (hwhite : whiteForest f bits₀) :
    let p := collectYields (kodaRuskey f) bits₀
    let bFin := p.2.1
    let tr := p.2.2
    p.1 = .ok .unit ∧
    bFin.size = bits₀.size ∧
    finalForest f bFin ∧
    (∀ j, ¬ memForest j f → bitAt bFin j = bitAt bits₀ j) ∧
    tr.length = coloringCount f ∧
    tr.head? = some bits₀ ∧
    tr.getLast? = some bFin ∧
    (∀ x ∈ tr, x.size = bits₀.size ∧ validColoring f x ∧
      ∀ j, ¬ memForest j f → bitAt x j = bitAt bits₀ j) ∧
    tr.Nodup ∧
    IsGrayChainOn (fun j => memForest j f) tr := by
  have hbase : YieldTransformerSpec bits₀.size 1 [] (fun _ => True) (fun s => (s, [s])) :=
    { pos := Nat.one_pos
      preservesOK := fun _ _ _ => trivial
      sizeOut := fun _ hb _ => hb
      frameOut := fun _ _ _ _ _ => rfl
      invOut := fun _ _ _ => (inverse_nil _ _).mpr trivial
      len := fun _ _ _ => rfl
      head := fun _ _ _ => rfl
      last := fun _ _ _ => rfl
      memSize := fun _ hb _ x hx => by
        rcases List.mem_singleton.mp hx with rfl
        exact hb
      memFrame := fun _ _ _ x hx _ _ => by
        rcases List.mem_singleton.mp hx with rfl
        rfl
      nodup := fun _ _ _ => List.nodup_singleton _
      gray := fun _ _ _ => trivial
      okCongr := fun _ _ _ => Iff.rfl
      okOfInverse := fun _ _ _ _ => trivial }
  have h := collectWith_enumEff_gray_spec f [] bits₀.size 1 (fun _ => True) (fun s => (s, [s]))
    hvalid (disjointStack_nil f) hbase bits₀ rfl ((anyForest_iff ..).mpr (Or.inl hwhite)) trivial
  have hpost := (enumPost_iff ..).mp h.1
  have hvalAll := collectYields_all_yield_pre
    (yieldProtocol f [] bits₀.size bits₀) (enumPost f [] bits₀.size bits₀)
    (fun b hb => by
      rw [yieldProtocol_pre_iff] at hb
      rw [yieldProtocol_post_iff]
      exact ⟨hb.1, fun _ _ => rfl, (inverse_nil _ _).mpr trivial⟩)
    (kodaRuskey_verifies f bits₀ hvalid hwhite)
  have hfinal : finalForest f (collectYields (kodaRuskey f) bits₀).2.1 := by
    rw [collectYields_eq_collectWith, kodaRuskey_eq]
    have hinv := hpost.2.2.2
    rw [inverse_cons_iff] at hinv
    rcases hinv.1 with ⟨_, hf⟩ | ⟨hf₀, _⟩
    · exact hf
    · cases f with
      | empty => exact (finalForest_empty _).mpr trivial
      | node i l r =>
        rw [whiteForest_node_iff] at hwhite
        rw [finalForest_node_iff] at hf₀
        have : Color.white = Color.black := hwhite.1.symm.trans hf₀.1
        cases this
  have hlen : (collectYields (kodaRuskey f) bits₀).2.2.length = coloringCount f := by
    rw [collectYields_eq_collectWith, kodaRuskey_eq]
    simpa using h.2.2.1
  have hhead : (collectYields (kodaRuskey f) bits₀).2.2.head? = some bits₀ := by
    rw [collectYields_eq_collectWith, kodaRuskey_eq]
    exact h.2.2.2.1
  have hlast : (collectYields (kodaRuskey f) bits₀).2.2.getLast? =
      some (collectYields (kodaRuskey f) bits₀).2.1 := by
    rw [collectYields_eq_collectWith, kodaRuskey_eq]
    exact h.2.2.2.2.1
  have hnodup : (collectYields (kodaRuskey f) bits₀).2.2.Nodup := by
    rw [collectYields_eq_collectWith, kodaRuskey_eq]
    exact h.2.2.2.2.2.2.1
  have hgray : IsGrayChainOn (fun j => memForest j f) (collectYields (kodaRuskey f) bits₀).2.2 := by
    rw [collectYields_eq_collectWith, kodaRuskey_eq]
    exact isGrayChainOn_mono
      (fun j hj => hj.elim id (fun hm => False.elim ((memStack_nil j).mp hm)))
      h.2.2.2.2.2.2.2
  refine ⟨?_, ?_, hfinal, ?_, hlen, hhead, hlast, ?_, hnodup, hgray⟩
  · rw [collectYields_eq_collectWith, kodaRuskey_eq]; exact hpost.1
  · rw [collectYields_eq_collectWith, kodaRuskey_eq]; exact hpost.2.1
  · intro j hj
    rw [collectYields_eq_collectWith, kodaRuskey_eq]
    exact hpost.2.2.1 j hj (by simp)
  · intro x hx
    have hpre := (yieldProtocol_pre_iff ..).mp (hvalAll x hx)
    rw [collectYields_eq_collectWith, kodaRuskey_eq] at hx
    exact ⟨(h.2.2.2.2.2.1 x hx).1, hpre.2.1, fun j hj => (h.2.2.2.2.2.1 x hx).2 j hj (by simp)⟩

/-! ### Non-Degenerate 3-Node Branching Forest Witness -/

/-- Non-degenerate 3-node branching forest `N 0 (N 1 E (N 2 E E)) E` (root `0` with two
sibling children `1` and `2`, having `5` valid colorings and nontrivial `finalForest` `BBW`). -/
def sampleBranchingForest : Forest :=
  .node 0 (.node 1 .empty (.node 2 .empty .empty)) .empty

/-- Helper computing `collectWith onYield (enumEff (.node i .empty .empty)) b` directly. -/
private theorem collectWith_enumEff_leaf (onYield : Bits → Bits × List Bits) (i : ℕ) (b : Bits) :
    collectWith onYield (enumEff (.node i .empty .empty)) b =
      if bitAt b i = .white then
        let p₁ := onYield b
        let b₂ := setBit p₁.1 i .black
        let p₂ := onYield b₂
        (.ok .unit, p₂.1, p₁.2 ++ p₂.2)
      else
        let p₁ := onYield b
        let b₂ := setBit p₁.1 i .white
        let p₂ := onYield b₂
        (.ok .unit, p₂.1, p₁.2 ++ p₂.2) := by
  have hyield : ∀ (f : Bits → Bits × List Bits) (s : Bits),
      collectWith f
        (perform YieldEff.yield >>= fun _ => pure (Except.ok (ε := HandlerError) PUnit.unit)) s =
        (Except.ok PUnit.unit, (f s).1, (f s).2) := by
    intro f s
    rw [collectWith_bind, collectWith_perform]
    dsimp only
    rw [collectWith_pure]
    simp
  have hmOk : ∀ s,
      (collectWith onYield
        (perform YieldEff.yield >>= fun _ =>
          pure (Except.ok (ε := HandlerError) PUnit.unit)) s).1 = Except.ok PUnit.unit :=
    fun s => by rw [hyield]
  rw [enumEff_node, collectWith_bind, collectWith_getState]
  dsimp only
  by_cases hw : bitAt b i = .white
  · simp only [hw, ↓reduceIte]
    rw [enumEff_empty, collectWith_bind, hyield]
    dsimp only
    rw [collectWith_bind, collectWith_modifyState]
    dsimp only
    rw [collectWith_bind, collectWith_handleDeep_yieldHandler onYield _ hmOk]
    dsimp only
    rw [collectWith_pure]
    dsimp only
    rw [hyield]
    dsimp only
    rw [hyield]
    simp
  · simp only [hw, ↓reduceIte]
    rw [enumEff_empty, collectWith_bind, collectWith_bind,
      collectWith_handleDeep_yieldHandler onYield _ hmOk]
    dsimp only
    rw [collectWith_pure]
    dsimp only
    rw [hyield]
    dsimp only
    rw [hyield]
    dsimp only
    rw [collectWith_bind, collectWith_modifyState]
    dsimp only
    rw [hyield]
    simp

/-- **Unconditional Joint Non-Vacuity Witness for Koda-Ruskey**:
verifies all hypotheses of `kodaRuskey_verifies` and `kodaRuskey_enumerates_gray_code` on
`sampleBranchingForest` (`#[.white, .white, .white]`), confirming the exact 5-element Gray-code
sequence `[WWW, BWW, BWB, BBB, BBW]` ending at `finalForest` `BBW`. -/
theorem kodaRuskey_nonvacuity_witness :
    let bits₀ : Bits := #[.white, .white, .white]
    validNumsForest sampleBranchingForest bits₀.size ∧
      whiteForest sampleBranchingForest bits₀ ∧
      coloringCount sampleBranchingForest = 5 ∧
      (collectYields (kodaRuskey sampleBranchingForest) bits₀).1 = .ok .unit ∧
      (collectYields (kodaRuskey sampleBranchingForest) bits₀).2.1 =
        #[.black, .black, .white] ∧
      (collectYields (kodaRuskey sampleBranchingForest) bits₀).2.2 =
        [ #[.white, .white, .white],
          #[.black, .white, .white],
          #[.black, .white, .black],
          #[.black, .black, .black],
          #[.black, .black, .white] ] ∧
      finalForest sampleBranchingForest #[.black, .black, .white] := by
  intro bits₀
  have hvalid : validNumsForest sampleBranchingForest bits₀.size := by
    unfold sampleBranchingForest
    simp only [validNumsForest_node_iff, validNumsForest_empty, memForest_node_iff,
      memForest_empty, disjointForest_empty_left, disjointForest_empty_right, and_true, true_and]
    refine ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hwhite : whiteForest sampleBranchingForest bits₀ := by
    unfold sampleBranchingForest
    simp only [whiteForest_node_iff, whiteForest_empty, bitAt_eq_getD, and_true, bits₀]
    decide
  have hcount : coloringCount sampleBranchingForest = 5 := by
    unfold sampleBranchingForest
    simp
  have heval :
      collectYields (kodaRuskey sampleBranchingForest) bits₀ =
        (.ok .unit, #[.black, .black, .white],
          [ #[.white, .white, .white],
            #[.black, .white, .white],
            #[.black, .white, .black],
            #[.black, .black, .black],
            #[.black, .black, .white] ]) := by
    rw [collectYields_eq_collectWith, kodaRuskey_eq]
    unfold sampleBranchingForest
    rw [enumEff_node, collectWith_bind, collectWith_getState]
    dsimp only
    have h0 : bitAt bits₀ 0 = .white := by rw [bitAt_eq_getD]; decide
    simp only [h0, ↓reduceIte]
    rw [enumEff_empty, collectWith_bind, collectWith_bind, collectWith_perform]
    dsimp only
    rw [collectWith_pure]
    dsimp only
    rw [collectWith_bind, collectWith_modifyState]
    dsimp only
    have hmOk : ∀ s,
        (collectWith (fun t => (t, [t]))
          (perform YieldEff.yield >>= fun _ => pure (Except.ok (ε := HandlerError) PUnit.unit))
          s).1 = Except.ok PUnit.unit := by
      intro s
      rw [collectWith_bind, collectWith_perform]
      dsimp only
      rw [collectWith_pure]
    rw [collectWith_bind, collectWith_handleDeep_yieldHandler _ _ hmOk]
    dsimp only
    rw [collectWith_pure]
    dsimp only
    have hon :
        (fun s =>
          let q := collectWith (fun t => (t, [t]))
            (perform YieldEff.yield >>= fun _ =>
              pure (Except.ok (ε := HandlerError) PUnit.unit)) s
          (q.2.1, q.2.2)) =
        (fun s => (s, [s])) := by
      funext s
      rw [collectWith_bind, collectWith_perform]
      dsimp only
      rw [collectWith_pure]
      simp
    rw [hon]
    have hb₁ : setBit bits₀ 0 .black = #[.black, .white, .white] := by
      rw [setBit_eq_setIfInBounds]; decide
    rw [hb₁, enumEff_node, collectWith_bind, collectWith_getState]
    dsimp only
    have h1 : bitAt #[.black, .white, .white] 1 = .white := by rw [bitAt_eq_getD]; decide
    simp only [h1, ↓reduceIte]
    rw [collectWith_bind, collectWith_enumEff_leaf _ 2 _]
    dsimp only
    have h2 : bitAt #[.black, .white, .white] 2 = .white := by rw [bitAt_eq_getD]; decide
    simp only [h2, ↓reduceIte]
    have hb₂ : setBit #[.black, .white, .white] 2 .black = #[.black, .white, .black] := by
      rw [setBit_eq_setIfInBounds]; decide
    rw [hb₂]
    rw [collectWith_bind, collectWith_modifyState]
    dsimp only
    have hb₃ : setBit #[.black, .white, .black] 1 .black = #[.black, .black, .black] := by
      rw [setBit_eq_setIfInBounds]; decide
    rw [hb₃, collectWith_bind,
      collectWith_handleDeep_yieldHandler _ (enumEff (.node 2 .empty .empty))
        (collectWith_enumEff_ok (.node 2 .empty .empty) _)]
    dsimp only
    rw [collectWith_pure]
    dsimp only
    rw [enumEff_empty, collectWith_bind, collectWith_perform]
    dsimp only
    rw [collectWith_pure]
    dsimp only
    rw [collectWith_enumEff_leaf _ 2 _]
    dsimp only
    have h3 : bitAt #[.black, .black, .black] 2 = .black := by rw [bitAt_eq_getD]; decide
    have h3ne : ¬ (bitAt #[.black, .black, .black] 2 = .white) := by rw [h3]; decide
    simp only [h3ne, ↓reduceIte]
    have hb₄ : setBit #[.black, .black, .black] 2 .white = #[.black, .black, .white] := by
      rw [setBit_eq_setIfInBounds]; decide
    rw [hb₄]
    simp [bits₀]
  refine ⟨hvalid, hwhite, hcount, ?_, ?_, ?_, ?_⟩
  · rw [heval]
  · rw [heval]
  · rw [heval]
  · unfold sampleBranchingForest
    simp only [finalForest_node_iff, finalForest_empty, evenForest_node, evenForest_empty,
      Bool.not_false, Bool.true_or, ↓reduceIte, whiteForest_node_iff,
      whiteForest_empty, bitAt_eq_getD, and_true, true_and]
    decide

end Papers.arxiv_2302_01265
