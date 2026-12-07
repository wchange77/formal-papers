module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Bouyer, B Srivathsan, Vaishnavi
   Vishwanath, "Model-checking real-time systems: revisiting the alternating automaton route",
   arXiv:2501.17576, https://arxiv.org/abs/2501.17576. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17576.TwoCyc
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Entailment Decision Algorithm: Lemma 5.2 (`lem:entalgo`)

This module formalizes Lemma 5.2 (`lem:entalgo`, `main.tex:916-923, 1646-1674`) of Patricia Bouyer,
B Srivathsan, and Vaishnavi Vishwanath, *"Model-checking real-time systems: revisiting the
alternating automaton route"* (`arXiv:2501.17576`):

## Main results

* `entalgo_val_iff`: exact equivalence for valuation-level entailment `ValNodeEntails`.
* `nodeEntails_iff_valNodeEntails_of_separated` & `entalgo_set_iff_of_separated`: exact equivalence
  for literal set-based `NodeEntails` on non-empty zones that separate same-location variables.
* `entalgo_literal_counterexample`: concrete counterexample demonstrating that both directions of
  literal set-based Lemma 5.2 fail on unseparated zones with colliding same-location variables.
-/

public section

namespace Papers.arxiv_2501_17576

/-! ### Lemma 5.2 (`lem:entalgo`, `main.tex:916-923, 1646-1674`) -/

/-- Location-preserving injective mappings `r : Var(Z) ↪ Var(Z')` (`R_{loc}` in
`main.tex:897-898, 920-922`). -/
abbrev LocPresInj {Q : Type*} (N N' : ZoneNode Q) : Type _ :=
  {r : {x // x ∈ N.zone.vars} ↪ {y // y ∈ N'.zone.vars} // ∀ x, (r x).1.1 = x.1.1}

/-- Valuation-level zone-node entailment: `IA ⊆ IA'` and every valuation `v'` of `Z'` admits a
location-preserving injection `r ∈ R_{loc}` and a valuation `v` of `Z` with `v ≃_M (v' ∘ r)`. -/
@[expose] def ValNodeEntails {Q : Type*} (M : ℕ) (N N' : ZoneNode Q) : Prop :=
  N.inactive ⊆ N'.inactive ∧
  ∀ v' : {y // y ∈ N'.zone.vars} → ℝ, N'.zone.SatVal v' →
    ∃ (r : LocPresInj N N') (v : {x // x ∈ N.zone.vars} → ℝ),
      N.zone.SatVal v ∧ ValRegionEquiv M v (fun x ↦ v' (r.1 x))

/-- Characterization of valuation-level zone-node entailment `ValNodeEntails`. -/
theorem valNodeEntails_iff {Q : Type*} (M : ℕ) (N N' : ZoneNode Q) :
    ValNodeEntails M N N' ↔
      N.inactive ⊆ N'.inactive ∧
      ∀ v' : {y // y ∈ N'.zone.vars} → ℝ, N'.zone.SatVal v' →
        ∃ (r : LocPresInj N N') (v : {x // x ∈ N.zone.vars} → ℝ),
          N.zone.SatVal v ∧ ValRegionEquiv M v (fun x ↦ v' (r.1 x)) :=
  Iff.rfl

/-- The non-entailed valuation set `N'_r ⊆ ⟦Z'⟧` for a fixed injection `r ∈ R_{loc}`
(`main.tex:913-914`). -/
@[expose] def NonEntailedForInj {Q : Type*} (M : ℕ) (N N' : ZoneNode Q) (r : LocPresInj N N') :
    Set ({y // y ∈ N'.zone.vars} → ℝ) :=
  {v' | N'.zone.SatVal v' ∧
    ∀ v : {x // x ∈ N.zone.vars} → ℝ, N.zone.SatVal v → ¬ ValRegionEquiv M v (fun x ↦ v' (r.1 x))}

/-- **Lemma 5.2 (`lem:entalgo`, exact valuation-level characterization)**:
`¬ ValNodeEntails M N N'` iff `¬ (N.inactive ⊆ N'.inactive)` or there is a valuation `v'` of `Z'`
lying in `N'_r` for every `r ∈ R_{loc}`. -/
theorem entalgo_val_iff {Q : Type*} (M : ℕ) (N N' : ZoneNode Q) :
    ¬ ValNodeEntails M N N' ↔
      ¬ (N.inactive ⊆ N'.inactive) ∨
      ({v' | N'.zone.SatVal v'} ∩ ⋂ r : LocPresInj N N', NonEntailedForInj M N N' r).Nonempty := by
  unfold ValNodeEntails NonEntailedForInj
  simp only [Set.Nonempty, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
  constructor
  · intro h
    by_cases hIA : N.inactive ⊆ N'.inactive
    · right
      have h' : ¬ ∀ v', N'.zone.SatVal v' → ∃ (r : LocPresInj N N') (v : _), N.zone.SatVal v ∧
          ValRegionEquiv M v (fun x ↦ v' (r.1 x)) := fun hall ↦ h ⟨hIA, hall⟩
      push Not at h'
      rcases h' with ⟨v', hv', hno⟩
      exact ⟨v', hv', fun r ↦ ⟨hv', fun v hv ↦ hno r v hv⟩⟩
    · exact Or.inl hIA
  · rintro (hIA | ⟨v', hv', hall⟩) ⟨hIA', hval⟩
    · exact hIA hIA'
    · obtain ⟨r, v, hv, hreq⟩ := hval v' hv'
      exact (hall r).2 v hv hreq

/-- A zone `Z` separates same-location variables if distinct variables with the same location
never take equal clock values in any valuation of `Z`. -/
@[expose] def Zone.SeparatesSameLoc {Q : Type*} (Z : Zone Q) : Prop :=
  ∀ v, Z.SatVal v → ∀ x₁ x₂ : {x // x ∈ Z.vars}, x₁.1.1 = x₂.1.1 → v x₁ = v x₂ → x₁ = x₂

/-- For non-empty zones separating same-location variables, literal set-based `NodeEntails` and
valuation-level `ValNodeEntails` coincide identically. -/
theorem nodeEntails_iff_valNodeEntails_of_separated {Q : Type*} (M : ℕ) {N N' : ZoneNode Q}
    (hne' : N'.zone.IsNonempty)
    (hsep : N.zone.SeparatesSameLoc) (hsep' : N'.zone.SeparatesSameLoc) :
    NodeEntails M N N' ↔ ValNodeEntails M N N' := by
  classical
  constructor
  · intro hent
    -- First deduce `N.inactive ⊆ N'.inactive` using any `v' ∈ ⟦Z'⟧`.
    have hIA : N.inactive ⊆ N'.inactive := by
      rcases hne' with ⟨v', hv'⟩
      have hv'nn := ((Zone.satVal_iff N'.zone v').1 hv').1
      let hAct' : {y // y ∈ N'.zone.vars} → NNReal := fun y ↦ ⟨v' y, hv'nn y⟩
      obtain ⟨γ, hγ, γ'', hsub, e, hloc, hreg, _⟩ :=
        hent (N'.configOf hAct') (ZoneNode.configOf_mem_semantics hv')
      rw [ZoneNode.mem_semantics_iff, ZoneNode.satConfig_iff] at hγ
      rcases hγ with ⟨_, _, hmemγ⟩
      intro q hq
      have hqin : (q, ClockVal.inactive) ∈ γ := (hmemγ _).2 (Or.inr ⟨q, hq, rfl⟩)
      have himg_in : (e ⟨(q, .inactive), hqin⟩).1 ∈ N'.configOf hAct' :=
        hsub (e ⟨(q, .inactive), hqin⟩).2
      have himg_loc : (e ⟨(q, .inactive), hqin⟩).1.1 = q := hloc ⟨(q, .inactive), hqin⟩
      have himg_val : (e ⟨(q, .inactive), hqin⟩).1.2 = .inactive :=
        (hreg ⟨(q, .inactive), hqin⟩).1.1 rfl
      rcases (ZoneNode.mem_configOf_iff N' hAct' _).1 himg_in with ⟨y, hy⟩ | ⟨q', hq', hqEq⟩
      · have := (congrArg Prod.snd hy).symm.trans himg_val; cases this
      · have hqeq : q = q' := himg_loc.symm.trans (congrArg Prod.fst hqEq)
        rwa [hqeq]
    refine ⟨hIA, fun v' hv' ↦ ?_⟩
    have hv'nn := ((Zone.satVal_iff N'.zone v').1 hv').1
    let hAct' : {y // y ∈ N'.zone.vars} → NNReal := fun y ↦ ⟨v' y, hv'nn y⟩
    obtain ⟨γ, hγ, γ'', hsub, e, hloc, hreg, hord⟩ :=
      hent (N'.configOf hAct') (ZoneNode.configOf_mem_semantics hv')
    rw [ZoneNode.mem_semantics_iff, ZoneNode.satConfig_iff] at hγ
    rcases hγ with ⟨hAct, hsat, hmemγ⟩
    -- Map each `x ∈ Var(Z)` to the unique `y ∈ Var(Z')` representing `e (x.1, v x)`.
    have hfind : ∀ x : {x // x ∈ N.zone.vars},
        ∃ y : {y // y ∈ N'.zone.vars},
          y.1.1 = x.1.1 ∧
          (e ⟨(x.1.1, .active (hAct x)), (hmemγ _).2 (Or.inl ⟨x, rfl⟩)⟩).1 =
            (y.1.1, .active (hAct' y)) := by
      intro x
      let s : {s // s ∈ γ} := ⟨(x.1.1, .active (hAct x)), (hmemγ _).2 (Or.inl ⟨x, rfl⟩)⟩
      have himg_in : (e s).1 ∈ N'.configOf hAct' := hsub (e s).2
      have himg_loc : (e s).1.1 = x.1.1 := hloc s
      have himg_ne : (e s).1.2 ≠ .inactive := fun h2 ↦ by
        have := (hreg s).1.2 h2; cases this
      rcases (ZoneNode.mem_configOf_iff N' hAct' _).1 himg_in with ⟨y, hy⟩ | ⟨q', _, hqEq⟩
      · refine ⟨y, (congrArg Prod.fst hy).symm.trans himg_loc, hy⟩
      · exact (himg_ne (congrArg Prod.snd hqEq)).elim
    let rFun : {x // x ∈ N.zone.vars} → {y // y ∈ N'.zone.vars} := fun x ↦ (hfind x).choose
    have hr_inj : Function.Injective rFun := by
      intro x₁ x₂ hEq
      have h1 := (hfind x₁).choose_spec.2
      have h2 := (hfind x₂).choose_spec.2
      change (e _).1 = ((rFun x₁).1.1, .active (hAct' (rFun x₁))) at h1
      change (e _).1 = ((rFun x₂).1.1, .active (hAct' (rFun x₂))) at h2
      rw [hEq] at h1
      have heEq : (e ⟨(x₁.1.1, .active (hAct x₁)), (hmemγ _).2 (Or.inl ⟨x₁, rfl⟩)⟩) =
          (e ⟨(x₂.1.1, .active (hAct x₂)), (hmemγ _).2 (Or.inl ⟨x₂, rfl⟩)⟩) :=
        Subtype.ext (h1.trans h2.symm)
      have hsEq := congrArg Subtype.val (e.injective heEq)
      rcases Prod.mk.inj hsEq with ⟨hlEq, hvEq⟩
      have hvR : (hAct x₁ : ℝ) = (hAct x₂ : ℝ) := by
        injection hvEq with hv'; exact congrArg NNReal.toReal hv'
      exact hsep (fun x ↦ (hAct x : ℝ)) hsat x₁ x₂ hlEq hvR
    let r : LocPresInj N N' := ⟨⟨rFun, hr_inj⟩, fun x ↦ (hfind x).choose_spec.1⟩
    refine ⟨r, fun x ↦ (hAct x : ℝ), hsat, ?_⟩
    refine ⟨fun x ↦ ⟨(hAct x).coe_nonneg, hv'nn (r.1 x)⟩, fun x ↦ ?_, fun x hx ↦ ?_,
      fun x₁ x₂ hx₁ hx₂ ↦ ?_⟩
    · have hr0 := (hreg ⟨(x.1.1, .active (hAct x)), (hmemγ _).2 (Or.inl ⟨x, rfl⟩)⟩).2.1
      have h2 : (e ⟨(x.1.1, .active (hAct x)), (hmemγ _).2 (Or.inl ⟨x, rfl⟩)⟩).1.2 =
          .active (hAct' (r.1 x)) := congrArg Prod.snd (hfind x).choose_spec.2
      rw [h2, ClockVal.isBounded_active, ClockVal.isBounded_active] at hr0
      exact hr0
    · have hr0 := hreg ⟨(x.1.1, .active (hAct x)), (hmemγ _).2 (Or.inl ⟨x, rfl⟩)⟩
      have h2 : (e ⟨(x.1.1, .active (hAct x)), (hmemγ _).2 (Or.inl ⟨x, rfl⟩)⟩).1.2 =
          .active (hAct' (r.1 x)) := congrArg Prod.snd (hfind x).choose_spec.2
      exact hr0.2.2 (hAct x) (hAct' (r.1 x)) rfl h2 hx
    · have ho0 := hord
        ⟨(x₁.1.1, .active (hAct x₁)), (hmemγ _).2 (Or.inl ⟨x₁, rfl⟩)⟩
        ⟨(x₂.1.1, .active (hAct x₂)), (hmemγ _).2 (Or.inl ⟨x₂, rfl⟩)⟩
      have h21 : (e ⟨(x₁.1.1, .active (hAct x₁)), (hmemγ _).2 (Or.inl ⟨x₁, rfl⟩)⟩).1.2 =
          .active (hAct' (r.1 x₁)) := congrArg Prod.snd (hfind x₁).choose_spec.2
      have h22 : (e ⟨(x₂.1.1, .active (hAct x₂)), (hmemγ _).2 (Or.inl ⟨x₂, rfl⟩)⟩).1.2 =
          .active (hAct' (r.1 x₂)) := congrArg Prod.snd (hfind x₂).choose_spec.2
      exact ho0 (hAct x₁) (hAct x₂) (hAct' (r.1 x₁)) (hAct' (r.1 x₂))
        rfl rfl h21 h22 hx₁ hx₂
  · rintro ⟨hIA, hval⟩ γ' hγ'
    rw [ZoneNode.mem_semantics_iff, ZoneNode.satConfig_iff] at hγ'
    rcases hγ' with ⟨hAct', hsat', hmemγ'⟩
    obtain ⟨r, v, hsat, hreq⟩ := hval (fun y ↦ (hAct' y : ℝ)) hsat'
    have hvnn : ∀ x, 0 ≤ v x := ((Zone.satVal_iff N.zone v).1 hsat).1
    let hAct : {x // x ∈ N.zone.vars} → NNReal := fun x ↦ ⟨v x, hvnn x⟩
    let γ : Config Q := N.configOf hAct
    let γ'' : Config Q :=
      (N.zone.vars.attach.image fun x ↦ ((r.1 x).1.1, .active (hAct' (r.1 x)))) ∪
      (N.inactive.image fun q ↦ (q, .inactive))
    have hsub : γ'' ⊆ γ' := by
      intro s hs
      rw [hmemγ']
      simp only [γ'', Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and] at hs
      rcases hs with ⟨x, rfl⟩ | ⟨q, hq, rfl⟩
      · exact Or.inl ⟨r.1 x, rfl⟩
      · exact Or.inr ⟨q, hIA hq, rfl⟩
    -- Establish bijections `Var(Z) ⊕ IA ≃ γ` and `Var(Z) ⊕ IA ≃ γ''` via `hsep` & `hsep'`.
    let fromDom₁ : ({x // x ∈ N.zone.vars} ⊕ {q // q ∈ N.inactive}) → {s // s ∈ γ}
      | .inl x =>
          ⟨(x.1.1, .active (hAct x)), (ZoneNode.mem_configOf_iff N hAct _).2 (Or.inl ⟨x, rfl⟩)⟩
      | .inr q =>
          ⟨(q.1, .inactive), (ZoneNode.mem_configOf_iff N hAct _).2 (Or.inr ⟨q.1, q.2, rfl⟩)⟩
    have hbij₁ : Function.Bijective fromDom₁ := by
      constructor
      · intro a b hEq
        have hvEq := congrArg Subtype.val hEq
        cases a with
        | inl x₁ =>
          cases b with
          | inl x₂ =>
            rcases Prod.mk.inj hvEq with ⟨hl, hc⟩
            have hvr : v x₁ = v x₂ := by
              injection hc with hc'; exact congrArg NNReal.toReal hc'
            exact congrArg Sum.inl (hsep v hsat x₁ x₂ hl hvr)
          | inr q₂ => cases congrArg Prod.snd hvEq
        | inr q₁ =>
          cases b with
          | inl x₂ => cases congrArg Prod.snd hvEq
          | inr q₂ => exact congrArg Sum.inr (Subtype.ext (congrArg Prod.fst hvEq))
      · rintro ⟨s, hs⟩
        rcases (ZoneNode.mem_configOf_iff N hAct s).1 hs with ⟨x, rfl⟩ | ⟨q, hq, rfl⟩
        · exact ⟨.inl x, rfl⟩
        · exact ⟨.inr ⟨q, hq⟩, rfl⟩
    let fromDom₂ : ({x // x ∈ N.zone.vars} ⊕ {q // q ∈ N.inactive}) → {s // s ∈ γ''}
      | .inl x =>
          ⟨((r.1 x).1.1, .active (hAct' (r.1 x))),
            Finset.mem_union_left _ (Finset.mem_image.2 ⟨x, Finset.mem_attach _ x, rfl⟩)⟩
      | .inr q =>
          ⟨(q.1, .inactive),
            Finset.mem_union_right _ (Finset.mem_image.2 ⟨q.1, q.2, rfl⟩)⟩
    have hbij₂ : Function.Bijective fromDom₂ := by
      constructor
      · intro a b hEq
        have hvEq := congrArg Subtype.val hEq
        cases a with
        | inl x₁ =>
          cases b with
          | inl x₂ =>
            rcases Prod.mk.inj hvEq with ⟨hl, hc⟩
            have hvr : (hAct' (r.1 x₁) : ℝ) = (hAct' (r.1 x₂) : ℝ) := by
              injection hc with hc'; exact congrArg NNReal.toReal hc'
            exact congrArg Sum.inl (r.1.injective (hsep' _ hsat' (r.1 x₁) (r.1 x₂) hl hvr))
          | inr q₂ => cases congrArg Prod.snd hvEq
        | inr q₁ =>
          cases b with
          | inl x₂ => cases congrArg Prod.snd hvEq
          | inr q₂ => exact congrArg Sum.inr (Subtype.ext (congrArg Prod.fst hvEq))
      · rintro ⟨s, hs⟩
        simp only [γ'', Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and] at hs
        rcases hs with ⟨x, rfl⟩ | ⟨q, hq, rfl⟩
        · exact ⟨.inl x, rfl⟩
        · exact ⟨.inr ⟨q, hq⟩, rfl⟩
    let e₁ := Equiv.ofBijective fromDom₁ hbij₁
    let e₂ := Equiv.ofBijective fromDom₂ hbij₂
    let e : {s // s ∈ γ} ≃ {s // s ∈ γ''} := e₁.symm.trans e₂
    refine ⟨γ, ZoneNode.configOf_mem_semantics hsat, γ'', hsub, e, fun s ↦ ?_, fun s ↦ ?_,
      fun s₁ s₂ ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := e₁.surjective s
      have he : e (e₁ a) = e₂ a := by simp [e]
      rw [he]
      cases a with
      | inl x => exact r.2 x
      | inr q => rfl
    · obtain ⟨a, rfl⟩ := e₁.surjective s
      have he : e (e₁ a) = e₂ a := by simp [e]
      rw [he]
      cases a with
      | inl x =>
        refine ⟨by simp [e₁, e₂, fromDom₁, fromDom₂], ?_, fun x₁ x₂ h1 h2 hx₁ ↦ ?_⟩
        · change (ClockVal.active (hAct x)).isBounded M ↔
            (ClockVal.active (hAct' (r.1 x))).isBounded M
          rw [ClockVal.isBounded_active, ClockVal.isBounded_active]
          exact hreq.2.1 x
        · injection h1 with hx1; injection h2 with hx2
          subst hx1; subst hx2
          exact hreq.2.2.1 x hx₁
      | inr q => exact ClockRegionEquiv.refl M .inactive
    · obtain ⟨a₁, rfl⟩ := e₁.surjective s₁
      obtain ⟨a₂, rfl⟩ := e₁.surjective s₂
      have he₁ : e (e₁ a₁) = e₂ a₁ := by simp [e]
      have he₂ : e (e₁ a₂) = e₂ a₂ := by simp [e]
      rw [he₁, he₂]
      intro x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂ hb₁ hb₂
      cases a₁ with
      | inr q₁ => cases hx₁
      | inl z₁ =>
        cases a₂ with
        | inr q₂ => cases hx₂
        | inl z₂ =>
          injection hx₁ with h1; injection hx₂ with h2
          injection hy₁ with h3; injection hy₂ with h4
          subst h1; subst h2; subst h3; subst h4
          exact hreq.2.2.2 z₁ z₂ hb₁ hb₂

/-- **Sharp Repaired Lemma 5.2 (`lem:entalgo`) for set-based `NodeEntails`**:
On non-empty zones that separate same-location variables, literal `¬ NodeEntails M N N'` holds iff
`¬ (N.inactive ⊆ N'.inactive)` or the intersection of `N'_r` over `R_{loc}` is non-empty. -/
theorem entalgo_set_iff_of_separated {Q : Type*} (M : ℕ) {N N' : ZoneNode Q}
    (hne' : N'.zone.IsNonempty)
    (hsep : N.zone.SeparatesSameLoc) (hsep' : N'.zone.SeparatesSameLoc) :
    ¬ NodeEntails M N N' ↔
      ¬ (N.inactive ⊆ N'.inactive) ∨
      ({v' | N'.zone.SatVal v'} ∩ ⋂ r : LocPresInj N N', NonEntailedForInj M N N' r).Nonempty := by
  rw [nodeEntails_iff_valNodeEntails_of_separated M hne' hsep hsep']
  exact entalgo_val_iff M N N'

/-! ### Counterexample to Literal Set-Based Lemma 5.2 (`lem:entalgo`) -/

/-- **Counterexample to literal set-based Lemma 5.2 (`lem:entalgo`, `main.tex:916-923`)**:
Both directions fail on unseparated zones with colliding same-location variables:
1. `N = ({x_{q,1}=0, x_{q,2}=0}, ∅)` and `N' = ({x_{q,1}=0}, ∅)` satisfy `NodeEntails 1 N N'`
   (both have semantics `{ {(q, 0)} }`), yet `R_{loc}` is empty and
   `{v' | N'.zone.SatVal v'} ∩ ⋂_{r ∈ R_{loc}} N'_r ≠ ∅`;
2. `N₂ = ({x_{q,1}=2, x_{q,2}=3}, ∅)` and `N'₂ = ({x_{q,1}=2, x_{q,2}=2}, ∅)` satisfy
   `¬ NodeEntails 1 N₂ N'₂` (configurations of `N₂` have size 2 while those of `N'₂` have size 1),
   yet `N₂.inactive ⊆ N'₂.inactive` and `⋂_{r ∈ R_{loc}} N'_r = ∅` (witnessed by `id` since
   `2, 3 > 1`). -/
theorem entalgo_literal_counterexample :
    (∃ N₁ N'₁ : ZoneNode Unit,
      NodeEntails 1 N₁ N'₁ ∧
      ({v' | N'₁.zone.SatVal v'} ∩
        ⋂ r : LocPresInj N₁ N'₁, NonEntailedForInj 1 N₁ N'₁ r).Nonempty) ∧
    (∃ N₂ N'₂ : ZoneNode Unit,
      ¬ NodeEntails 1 N₂ N'₂ ∧
      N₂.inactive ⊆ N'₂.inactive ∧
      ({v' | N'₂.zone.SatVal v'} ∩
        ⋂ r : LocPresInj N₂ N'₂, NonEntailedForInj 1 N₂ N'₂ r) = ∅) := by
  classical
  constructor
  · -- Direction 1: `N₁ = ({x_1 = 0, x_2 = 0}, ∅)`, `N'₁ = ({x_1 = 0}, ∅)`.
    let N₁ : ZoneNode Unit :=
      { zone := { vars := {((), 1), ((), 2)}, graph := ⟨fun _ _ ↦ 0⟩ }, inactive := ∅ }
    let N'₁ : ZoneNode Unit := ZoneNode.init ()
    have hsat₁0 : N₁.zone.SatVal (fun _ ↦ 0) := by
      rw [Zone.satVal_iff]
      refine ⟨fun _ ↦ le_rfl, (DistGraph.sat_iff _ _).2 fun a b ↦ ?_⟩
      cases a <;> cases b <;> simp [N₁, DistGraph.evalVal_none, DistGraph.evalVal_some]
    refine ⟨N₁, N'₁, ?_, ?_⟩
    · intro γ' hγ'
      have hγ'Eq : γ' = Config.init () := (ZoneNode.mem_init_semantics_iff () γ').1 hγ'
      subst hγ'Eq
      have hmem₁ : Config.init () ∈ N₁.semantics := by
        rw [ZoneNode.mem_semantics_iff, ZoneNode.satConfig_iff]
        refine ⟨fun _ ↦ 0, hsat₁0, fun s ↦ ?_⟩
        rw [Config.mem_init_iff]
        constructor
        · rintro rfl; exact Or.inl ⟨⟨((), 1), by simp [N₁]⟩, rfl⟩
        · rintro (⟨x, rfl⟩ | ⟨_, hq, _⟩)
          · rfl
          · exact (Finset.notMem_empty _ hq).elim
      exact ⟨Config.init (), hmem₁, ConfigEntails.of_subset 1 Finset.Subset.rfl⟩
    · refine ⟨fun _ ↦ 0, ZoneNode.init_satVal_zero (), Set.mem_iInter.2 fun r ↦ ?_⟩
      -- `r.1` cannot be injective from a 2-element Finset to a 1-element Finset!
      exfalso
      have hcard := Fintype.card_le_of_injective r.1 r.1.injective
      have hc1 : Fintype.card {x // x ∈ N₁.zone.vars} = 2 := by
        rw [Fintype.card_coe]; simp [N₁]
      have hc2 : Fintype.card {y // y ∈ N'₁.zone.vars} = 1 := by
        rw [Fintype.card_coe]; simp [N'₁]
      omega
  · -- Direction 2: `N₂ = ({x_1 = 2, x_2 = 3}, ∅)`, `N'₂ = ({x_1 = 2, x_2 = 2}, ∅)`, `M = 1`.
    let pinGraph (c₁ c₂ : ℤ) :
        DistGraph {x : ZoneVar Unit // x ∈ ({((), 1), ((), 2)} : Finset _)} :=
      ⟨fun a b ↦ match a, b with
        | none, some x => .finite .le (if x.1.2 = 1 then c₁ else c₂)
        | some x, none => .finite .le (if x.1.2 = 1 then -c₁ else -c₂)
        | _, _ => .infty⟩
    let N₂ : ZoneNode Unit :=
      { zone := { vars := {((), 1), ((), 2)}, graph := pinGraph 2 3 }, inactive := ∅ }
    let N'₂ : ZoneNode Unit :=
      { zone := { vars := {((), 1), ((), 2)}, graph := pinGraph 2 2 }, inactive := ∅ }
    have hpin : ∀ (c₁ c₂ : ℤ) (v : {x : ZoneVar Unit // x ∈ ({((), 1), ((), 2)} : Finset _)} → ℝ),
        (pinGraph c₁ c₂).Sat v ↔ ∀ x, v x = if x.1.2 = 1 then (c₁ : ℝ) else (c₂ : ℝ) := by
      intro c₁ c₂ v
      rw [DistGraph.sat_iff]
      constructor
      · intro h x
        have h1 := h none (some x)
        have h2 := h (some x) none
        simp only [pinGraph, DistGraph.evalVal_none, DistGraph.evalVal_some, sub_zero, zero_sub,
          Bound.sat_finite_le] at h1 h2
        split_ifs at h1 h2 ⊢ <;> push_cast at h1 h2 <;> linarith
      · intro h a b
        cases a with
        | none =>
          cases b with
          | none => exact Bound.sat_infty _
          | some x =>
            simp only [pinGraph, DistGraph.evalVal_none, DistGraph.evalVal_some, sub_zero,
              Bound.sat_finite_le, h x]
            split_ifs <;> linarith
        | some x =>
          cases b with
          | none =>
            simp only [pinGraph, DistGraph.evalVal_none, DistGraph.evalVal_some, zero_sub,
              Bound.sat_finite_le, h x]
            split_ifs <;> push_cast <;> linarith
          | some _ => exact Bound.sat_infty _
    refine ⟨N₂, N'₂, ?_, Finset.Subset.rfl, ?_⟩
    · intro hent
      let hAct' : {y // y ∈ N'₂.zone.vars} → NNReal := fun _ ↦ 2
      have hsat' : N'₂.zone.SatVal (fun y ↦ (hAct' y : ℝ)) := by
        rw [Zone.satVal_iff]
        refine ⟨fun _ ↦ by norm_num [hAct'], (hpin 2 2 _).2 fun y ↦ ?_⟩
        split_ifs <;> norm_num [hAct']
      let γ' : Config Unit := N'₂.configOf hAct'
      obtain ⟨γ, hγ, γ'', hsub, e, _, _, _⟩ := hent γ' (ZoneNode.configOf_mem_semantics hsat')
      rw [ZoneNode.mem_semantics_iff, ZoneNode.satConfig_iff] at hγ
      rcases hγ with ⟨hAct, hsat, hmemγ⟩
      have hv23 := (hpin 2 3 _).1 ((Zone.satVal_iff N₂.zone _).1 hsat).2
      have h1 : (((), ClockVal.active 2) : State Unit) ∈ γ := by
        refine (hmemγ _).2 (Or.inl ⟨⟨((), 1), by simp [N₂]⟩,
          Prod.ext rfl (congrArg ClockVal.active ?_)⟩)
        apply NNReal.eq; simpa using (hv23 ⟨((), 1), by simp⟩).symm
      have h2 : (((), ClockVal.active 3) : State Unit) ∈ γ := by
        refine (hmemγ _).2 (Or.inl ⟨⟨((), 2), by simp [N₂]⟩,
          Prod.ext rfl (congrArg ClockVal.active ?_)⟩)
        apply NNReal.eq; simpa using (hv23 ⟨((), 2), by simp⟩).symm
      have hsubγ : {(((), ClockVal.active 2) : State Unit), ((), ClockVal.active 3)} ⊆ γ := by
        intro s hs; rcases Finset.mem_insert.1 hs with rfl | hs
        · exact h1
        · rw [Finset.mem_singleton.1 hs]; exact h2
      have hne23 : (((), ClockVal.active 2) : State Unit) ≠ ((), ClockVal.active 3) := by
        intro hEq; have : (2 : NNReal) = 3 := by injection (congrArg Prod.snd hEq)
        norm_num at this
      have hcardγ : 2 ≤ γ.card := by
        have := Finset.card_le_card hsubγ; rwa [Finset.card_pair hne23] at this
      have hsubγ' : γ' ⊆ {(((), ClockVal.active 2) : State Unit)} := by
        intro s hs
        rcases (ZoneNode.mem_configOf_iff N'₂ hAct' s).1 hs with ⟨y, rfl⟩ | ⟨_, hq, _⟩
        · simp [hAct']
        · exact (Finset.notMem_empty _ hq).elim
      have hcardγ'' : γ''.card ≤ 1 :=
        le_trans (Finset.card_le_card (hsub.trans hsubγ')) (by simp)
      have hcardEq : γ.card = γ''.card := by
        simpa [Fintype.card_coe] using Fintype.card_congr e
      omega
    · apply Set.eq_empty_iff_forall_notMem.2
      rintro v' ⟨hv', hall⟩
      let rId : LocPresInj N₂ N'₂ := ⟨Function.Embedding.refl _, fun _ ↦ rfl⟩
      have hmem := (Set.mem_iInter.1 hall rId).2
      let v : {x // x ∈ N₂.zone.vars} → ℝ := fun x ↦ if x.1.2 = 1 then 2 else 3
      have hsatv : N₂.zone.SatVal v := by
        rw [Zone.satVal_iff]
        refine ⟨fun x ↦ by dsimp [v]; split_ifs <;> norm_num, (hpin 2 3 v).2 fun x ↦ ?_⟩
        dsimp [v]; split_ifs <;> norm_num
      have hv'eq := (hpin 2 2 v').1 ((Zone.satVal_iff N'₂.zone v').1 hv').2
      refine hmem v hsatv ⟨fun x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_, fun x _ hx _ ↦ ?_⟩
      · have h1 := hv'eq x
        simp only [v, rId, Function.Embedding.refl_apply]
        split_ifs at h1 ⊢ <;> push_cast at h1 <;> constructor <;> linarith
      · have h1 := hv'eq x
        simp only [v, rId, Function.Embedding.refl_apply]
        split_ifs at h1 ⊢ <;> simp [h1]
      · dsimp [v] at hx; split_ifs at hx <;> norm_num at hx
      · dsimp [v] at hx; split_ifs at hx <;> norm_num at hx

end Papers.arxiv_2501_17576
