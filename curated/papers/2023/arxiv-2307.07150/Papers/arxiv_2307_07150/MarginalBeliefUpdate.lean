module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Sudhakara, Ashutosh Nayyar, "Optimal
   Symmetric Strategies in Multi-Agent Systems with Decentralized Information",
   arXiv:2307.07150 (v1), https://arxiv.org/abs/2307.07150. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07150.BeliefFactorization

/-!
# Coordinator Marginal Belief Updates and Factored Dynamic Programming

This module formalizes under standard Lean axioms the explicit strategy-independent Bayesian
marginal belief update transformations for `infoP1a`, `infoP1b`, and `infoP1c`, their compatibility
with `beliefUpdate`, almost-sure evolution of `coordMarginal₁` and `coordMarginal₂`, and the
resulting factored coordinator dynamic-programming value and action-value recursions.

## Main declarations

- `Papers.arxiv_2307_07150.etaP1a₁`, `Papers.arxiv_2307_07150.etaP1a₂`,
  `Papers.arxiv_2307_07150.etaP1b₁`, `Papers.arxiv_2307_07150.etaP1b₂`,
  `Papers.arxiv_2307_07150.etaP1c₁`, `Papers.arxiv_2307_07150.etaP1c₂`: strategy-independent
  one-step marginal belief update transformations.
- `Papers.arxiv_2307_07150.beliefUpdate_infoP1a_factored`,
  `Papers.arxiv_2307_07150.beliefUpdate_infoP1b_factored`,
  `Papers.arxiv_2307_07150.beliefUpdate_infoP1c_factored`,
  `Papers.arxiv_2307_07150.coordMarginal₁_infoP1a_succ`,
  `Papers.arxiv_2307_07150.coordMarginal₁_infoP1b_succ`,
  `Papers.arxiv_2307_07150.coordMarginal₁_infoP1c_succ`: factored Bayesian updates and
  almost-sure marginal belief evolution.

## Source correspondence

Source files: `main.tex` and `Appendix_lemma4.tex`
(`arXiv:2307.07150v1`):

- Section III, Lemma 3, Equation (14) (`\label{lem:lemma3}`, `\eqref{eq:lemma3_eq2}`,
  `main.tex:533-538`, `Appendix_lemma4.tex:94-176`): `etaP1a₁`, `etaP1a₂`, `etaP1b₁`, `etaP1b₂`,
  `etaP1c₁`, `etaP1c₂`, `stepIncrPMF_infoP1a_factored_apply`,
  `stepIncrPMF_infoP1c_factored_apply`, `beliefUpdate_infoP1a_factored`,
  `beliefUpdate_infoP1b_factored`, `beliefUpdate_infoP1c_factored`,
  `coordMarginal₁_infoP1a_succ`, `coordMarginal₂_infoP1a_succ`, `coordMarginal₁_infoP1b_succ`,
  `coordMarginal₂_infoP1b_succ`, `coordMarginal₁_infoP1c_succ`, `coordMarginal₂_infoP1c_succ`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2307_07150

universe u

/-! ### Private Factored-Transition Helpers -/

private lemma pmf_map_injective_apply {α β : Type*} (p : PMF α) {f : α → β}
    (hf : Function.Injective f) (a : α) : (p.map f) (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro a' ha'; simp [hf.eq_iff, ha'.symm]

private lemma pmf_map_eq_zero_of_forall_ne {α β : Type*} (p : PMF α) {f : α → β} {b : β}
    (hb : ∀ a, b ≠ f a) : (p.map f) b = 0 := by
  classical
  rw [PMF.map_apply]
  exact tsum_eq_zero_iff.mpr fun a ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hb a)

private noncomputable def factoredBeliefAux {X₀ X P : Type*} (loc : P → X) (x₀ : X₀)
    (π₁ π₂ : PMF P) : PMF ((X₀ × X × X) × (P × P)) :=
  π₁.bind fun p₁ ↦ π₂.map fun p₂ ↦ ((x₀, loc p₁, loc p₂), (p₁, p₂))

private lemma factoredBeliefAux_apply {X₀ X P : Type*} (loc : P → X) (x₀ : X₀)
    (π₁ π₂ : PMF P) (xp : (X₀ × X × X) × (P × P)) :
    factoredBeliefAux loc x₀ π₁ π₂ xp =
      @ite ℝ≥0∞ (xp.1 = (x₀, loc xp.2.1, loc xp.2.2)) (Classical.propDecidable _)
        (π₁ xp.2.1 * π₂ xp.2.2) 0 := by
  classical
  rcases xp with ⟨x, p₁, p₂⟩; rw [factoredBeliefAux, PMF.bind_apply]
  by_cases hx : x = (x₀, loc p₁, loc p₂)
  · subst hx; rw [ite_eq_left (hc := rfl), tsum_eq_single p₁]
    · congr 1; exact pmf_map_injective_apply π₂ (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2) p₂
    · intro q₁ hq₁
      rw [pmf_map_eq_zero_of_forall_ne _ fun _ h ↦
        hq₁ (Prod.mk.inj (Prod.mk.inj h).2).1.symm, mul_zero]
  · rw [ite_eq_right (hnc := hx)]
    refine tsum_eq_zero_iff.mpr fun _ ↦ ?_
    rw [pmf_map_eq_zero_of_forall_ne _ fun _ h ↦ by
      rcases Prod.mk.inj h with ⟨rfl, hp⟩; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      exact hx rfl, mul_zero]

private lemma distPMF_stepTransition_apply {X₀ Q : Type u} {X U W₀ W : Type*} {Priv : ℕ → Type*}
    (M : DecentralizedTeam X₀ X U W₀ W) (I : InfoStructure X₀ X U W₀ W Priv X₀ (fun _ ↦ X₀ × Q))
    (t : ℕ) (loc : Priv t → X) (loc' : Priv (t + 1) → X) (x₀ : X₀) (p₁ p₂ : Priv t) (u : U × U)
    (ξ₁ : W → Priv (t + 1)) (ξ₂ : W → Priv (t + 1)) (r₀ : Q)
    (hξ₁ : ∀ w : W₀ × W × W, I.stepPriv₁ t (x₀, loc p₁, loc p₂) (p₁, p₂) u w = ξ₁ w.2.1)
    (hξ₂ : ∀ w : W₀ × W × W, I.stepPriv₂ t (x₀, loc p₁, loc p₂) (p₁, p₂) u w = ξ₂ w.2.2)
    (hl₁ : ∀ w₁ : W, loc' (ξ₁ w₁) = M.stepLocal t (loc p₁) x₀ u w₁)
    (hl₂ : ∀ w₂ : W, loc' (ξ₂ w₂) = M.stepLocal t (loc p₂) x₀ u w₂)
    (hinc : ∀ w : W₀ × W × W,
      I.stepIncr t (x₀, loc p₁, loc p₂) (p₁, p₂) u w = (M.stepShared t x₀ u w.1, r₀))
    (x' : X₀ × X × X) (p₁' p₂' : Priv (t + 1)) (x₀' : X₀) (q : Q) :
    (M.distPMF.map (stepTransitionTuple M I t (x₀, loc p₁, loc p₂) (p₁, p₂) u))
        ((x', (p₁', p₂')), (x₀', q)) =
      @ite ℝ≥0∞ (x' = (x₀', loc' p₁', loc' p₂') ∧ q = r₀) (Classical.propDecidable _)
        ((M.distShared.map (M.stepShared t x₀ u)) x₀' *
          (M.distLocal.map ξ₁) p₁' * (M.distLocal.map ξ₂) p₂') 0 := by
  classical
  have hfn : stepTransitionTuple M I t (x₀, loc p₁, loc p₂) (p₁, p₂) u =
      fun w ↦ (((M.stepShared t x₀ u w.1, loc' (ξ₁ w.2.1), loc' (ξ₂ w.2.2)),
        (ξ₁ w.2.1, ξ₂ w.2.2)), (M.stepShared t x₀ u w.1, r₀)) := by
    ext w <;> simp [stepTransitionTuple_def, DecentralizedTeam.nextJointState_def,
      hξ₁, hξ₂, hl₁, hl₂, hinc]
  have hbind : M.distPMF.map (stepTransitionTuple M I t (x₀, loc p₁, loc p₂) (p₁, p₂) u) =
      (M.distShared.map (M.stepShared t x₀ u)).bind fun y₀ ↦
        (M.distLocal.map ξ₁).bind fun q₁' ↦ (M.distLocal.map ξ₂).map fun q₂' ↦
          (((y₀, loc' q₁', loc' q₂'), (q₁', q₂')), (y₀, r₀)) := by
    rw [hfn, DecentralizedTeam.distPMF_def]
    simp [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  rw [hbind]
  by_cases hcond : x' = (x₀', loc' p₁', loc' p₂') ∧ q = r₀
  · rcases hcond with ⟨rfl, rfl⟩
    rw [ite_eq_left (hc := ⟨rfl, rfl⟩), PMF.bind_apply, tsum_eq_single x₀']
    · rw [PMF.bind_apply, tsum_eq_single p₁']
      · rw [pmf_map_injective_apply _
          (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).2).2) p₂', mul_assoc]
      · intro q₁' hq₁'
        rw [pmf_map_eq_zero_of_forall_ne _ fun _ h ↦
          hq₁' (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).2).1.symm, mul_zero]
    · intro y₀ hy₀
      have h0 : ∀ q₁', ((M.distLocal.map ξ₂).map fun q₂' ↦
          (((y₀, loc' q₁', loc' q₂'), (q₁', q₂')), (y₀, q)))
          (((x₀', loc' p₁', loc' p₂'), (p₁', p₂')), (x₀', q)) = 0 := fun _ ↦
        pmf_map_eq_zero_of_forall_ne _ fun _ h ↦ hy₀ (Prod.mk.inj (Prod.mk.inj h).2).1.symm
      simp [PMF.bind_apply, h0]
  · rw [ite_eq_right (hnc := hcond)]
    have h0 : ∀ y₀ q₁', ((M.distLocal.map ξ₂).map fun q₂' ↦
        (((y₀, loc' q₁', loc' q₂'), (q₁', q₂')), (y₀, r₀)))
        ((x', (p₁', p₂')), (x₀', q)) = 0 := fun _ _ ↦
      pmf_map_eq_zero_of_forall_ne _ fun _ h ↦ by
        rcases h with ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩; exact hcond ⟨rfl, rfl⟩
    simp [PMF.bind_apply, h0]

private lemma stepNextPMF_factored_bind {X₀ X U W₀ W : Type*} {Priv : ℕ → Type*}
    {InitComm : Type u} {Incr : ℕ → Type u}
    (M : DecentralizedTeam X₀ X U W₀ W) (I : InfoStructure X₀ X U W₀ W Priv InitComm Incr)
    (t : ℕ) (loc : Priv t → X) (x₀ : X₀) (π₁ π₂ : PMF (Priv t)) (γ : Prescription Priv U t) :
    stepNextPMF M I t (factoredBeliefAux loc x₀ π₁ π₂) γ =
      π₁.bind fun p₁ ↦ π₂.bind fun p₂ ↦ (γ p₁).bind fun u₁ ↦ (γ p₂).bind fun u₂ ↦
        M.distPMF.map (stepTransitionTuple M I t (x₀, loc p₁, loc p₂) (p₁, p₂) (u₁, u₂)) := by
  rw [stepNextPMF_def, factoredBeliefAux, PMF.bind_bind]
  exact congrArg _ (funext fun _ ↦ by rw [PMF.bind_map]; rfl)

private lemma stepIncrPMF_eq_of_stepNext {X₀ X U W₀ W : Type*}
    {Priv : ℕ → Type*} {InitComm : Type u} {Incr : ℕ → Type u}
    (M : DecentralizedTeam X₀ X U W₀ W) (I : InfoStructure X₀ X U W₀ W Priv InitComm Incr)
    (t : ℕ) (loc' : Priv (t + 1) → X) (π : CoordBelief X₀ X Priv t)
    (γ : Prescription Priv U t) (z : Incr t) (z₀ : X₀)
    {κ : ℝ≥0∞} {w₁ w₂ : Priv (t + 1) → ℝ≥0∞}
    (hnext : ∀ (x' : X₀ × X × X) (p₁' p₂' : Priv (t + 1)),
      stepNextPMF M I t π γ ((x', (p₁', p₂')), z) =
        (@ite ℝ≥0∞ (x' = (z₀, loc' p₁', loc' p₂')) (Classical.propDecidable _) 1 0) *
          κ * w₁ p₁' * w₂ p₂') :
    stepIncrPMF M I t π γ z = κ * (∑' p₁, w₁ p₁) * (∑' p₂, w₂ p₂) := by
  classical
  rw [stepIncrPMF_apply, tsum_prod']
  have hslice : ∀ x' : X₀ × X × X,
      (∑' p' : Priv (t + 1) × Priv (t + 1), stepNextPMF M I t π γ ((x', p'), z)) =
        ∑' p' : Priv (t + 1) × Priv (t + 1),
          (@ite ℝ≥0∞ (x' = (z₀, loc' p'.1, loc' p'.2)) (Classical.propDecidable _) 1 0) *
            κ * w₁ p'.1 * w₂ p'.2 := fun x' ↦ tsum_congr fun ⟨p₁', p₂'⟩ ↦ hnext x' p₁' p₂'
  simp_rw [hslice]; rw [tsum_comm]
  have hinner : ∀ p' : Priv (t + 1) × Priv (t + 1),
      (∑' x' : X₀ × X × X, (@ite ℝ≥0∞ (x' = (z₀, loc' p'.1, loc' p'.2))
        (Classical.propDecidable _) 1 0) * κ * w₁ p'.1 * w₂ p'.2) =
        κ * w₁ p'.1 * w₂ p'.2 := fun p' ↦ by
    rw [tsum_eq_single (z₀, loc' p'.1, loc' p'.2)]
    · rw [ite_eq_left (hc := rfl), one_mul]
    · intro x' hx'; rw [ite_eq_right (hnc := hx'), zero_mul, zero_mul, zero_mul]
  simp_rw [hinner]
  rw [tsum_prod' (f := fun p' : Priv (t + 1) × Priv (t + 1) ↦ κ * w₁ p'.1 * w₂ p'.2)]
  simp_rw [ENNReal.tsum_mul_left]; rw [ENNReal.tsum_mul_right]
  congr 1; rw [ENNReal.tsum_mul_left]

private lemma beliefUpdate_eq_factoredBeliefAux_of_stepNext {X₀ X U W₀ W : Type*}
    {Priv : ℕ → Type*} {InitComm : Type u} {Incr : ℕ → Type u}
    (M : DecentralizedTeam X₀ X U W₀ W) (I : InfoStructure X₀ X U W₀ W Priv InitComm Incr)
    (t : ℕ) (loc' : Priv (t + 1) → X) (π : CoordBelief X₀ X Priv t)
    (γ : Prescription Priv U t) (z : Incr t) (z₀ : X₀)
    {κ : ℝ≥0∞} {w₁ w₂ : Priv (t + 1) → ℝ≥0∞}
    (hκtop : κ ≠ ∞) (hw₁top : (∑' p₁, w₁ p₁) ≠ ∞) (hw₂top : (∑' p₂, w₂ p₂) ≠ ∞)
    (hnext : ∀ (x' : X₀ × X × X) (p₁' p₂' : Priv (t + 1)),
      stepNextPMF M I t π γ ((x', (p₁', p₂')), z) =
        (@ite ℝ≥0∞ (x' = (z₀, loc' p₁', loc' p₂')) (Classical.propDecidable _) 1 0) *
          κ * w₁ p₁' * w₂ p₂')
    (hz : z ∈ (stepIncrPMF M I t π γ).support) :
    ∃ (hw₁0 : (∑' p₁, w₁ p₁) ≠ 0) (hw₂0 : (∑' p₂, w₂ p₂) ≠ 0),
      beliefUpdate M I t π γ z =
        factoredBeliefAux loc' z₀
          (PMF.normalize w₁ hw₁0 hw₁top) (PMF.normalize w₂ hw₂0 hw₂top) := by
  classical
  have hz_ne : stepIncrPMF M I t π γ z ≠ 0 := (PMF.mem_support_iff _ _).mp hz
  have hincr := stepIncrPMF_eq_of_stepNext M I t loc' π γ z z₀ hnext
  have hκw₁0 : κ * (∑' p₁, w₁ p₁) ≠ 0 := left_ne_zero_of_mul (hincr ▸ hz_ne)
  have hw₂0 : (∑' p₂, w₂ p₂) ≠ 0 := right_ne_zero_of_mul (hincr ▸ hz_ne)
  have hκ0 : κ ≠ 0 := left_ne_zero_of_mul hκw₁0
  have hw₁0 : (∑' p₁, w₁ p₁) ≠ 0 := right_ne_zero_of_mul hκw₁0
  have hκw₁top : κ * (∑' p₁, w₁ p₁) ≠ ∞ := ENNReal.mul_ne_top hκtop hw₁top
  refine ⟨hw₁0, hw₂0, ?_⟩; ext ⟨x', p₁', p₂'⟩
  rw [beliefUpdate_apply_of_ne_zero M I t π γ hz_ne, hnext, factoredBeliefAux_apply]
  by_cases hx' : x' = (z₀, loc' p₁', loc' p₂')
  · subst hx'
    rw [ite_eq_left (hc := rfl), ite_eq_left (hc := rfl), one_mul, hincr,
      PMF.normalize_apply, PMF.normalize_apply,
      ENNReal.mul_inv (Or.inl hκw₁0) (Or.inl hκw₁top),
      ENNReal.mul_inv (Or.inl hκ0) (Or.inl hκtop)]
    calc (κ * w₁ p₁' * w₂ p₂') * ((κ⁻¹ * (∑' q₁, w₁ q₁)⁻¹) * (∑' q₂, w₂ q₂)⁻¹)
        = (κ * κ⁻¹) * ((w₁ p₁' * (∑' q₁, w₁ q₁)⁻¹) * (w₂ p₂' * (∑' q₂, w₂ q₂)⁻¹)) := by ac_rfl
      _ = (w₁ p₁' * (∑' q₁, w₁ q₁)⁻¹) * (w₂ p₂' * (∑' q₂, w₂ q₂)⁻¹) := by
          rw [ENNReal.mul_inv_cancel hκ0 hκtop, one_mul]
  · rw [ite_eq_right (hnc := hx'), ite_eq_right (hnc := hx')]; simp

/-! ### Strategy-Independent Marginal Belief Updates (`etaP1a`, `etaP1b`, `etaP1c`) -/

section EtaP1a

variable {X₀ X U : Type u} {W₀ W : Type*} (M : DecentralizedTeam X₀ X U W₀ W)

/-- Strategy-independent one-step marginal belief update $\eta^1_t$ for agent $1$ under `infoP1a`.
-/
noncomputable def etaP1a₁ (t : ℕ) (x₀ : X₀) (_π₁ : PMF X)
    (_γ : Prescription (fun _ ↦ X) U t) (z : X₀ × (U × U) × (X × X)) : PMF X :=
  M.distLocal.map (M.stepLocal t z.2.2.1 x₀ z.2.1)
lemma etaP1a₁_def (t : ℕ) (x₀ : X₀) (π₁ : PMF X)
    (γ : Prescription (fun _ ↦ X) U t) (z : X₀ × (U × U) × (X × X)) :
    etaP1a₁ M t x₀ π₁ γ z = M.distLocal.map (M.stepLocal t z.2.2.1 x₀ z.2.1) := rfl
@[simp, grind =]
lemma etaP1a₁_apply (t : ℕ) (x₀ : X₀) (π₁ : PMF X)
    (γ : Prescription (fun _ ↦ X) U t) (z : X₀ × (U × U) × (X × X)) (x₁' : X) :
    etaP1a₁ M t x₀ π₁ γ z x₁' = (M.distLocal.map (M.stepLocal t z.2.2.1 x₀ z.2.1)) x₁' := rfl

/-- Strategy-independent one-step marginal belief update $\eta^2_t$ for agent $2$ under `infoP1a`.
-/
noncomputable def etaP1a₂ (t : ℕ) (x₀ : X₀) (_π₂ : PMF X)
    (_γ : Prescription (fun _ ↦ X) U t) (z : X₀ × (U × U) × (X × X)) : PMF X :=
  M.distLocal.map (M.stepLocal t z.2.2.2 x₀ z.2.1)
lemma etaP1a₂_def (t : ℕ) (x₀ : X₀) (π₂ : PMF X)
    (γ : Prescription (fun _ ↦ X) U t) (z : X₀ × (U × U) × (X × X)) :
    etaP1a₂ M t x₀ π₂ γ z = M.distLocal.map (M.stepLocal t z.2.2.2 x₀ z.2.1) := rfl
@[simp, grind =]
lemma etaP1a₂_apply (t : ℕ) (x₀ : X₀) (π₂ : PMF X)
    (γ : Prescription (fun _ ↦ X) U t) (z : X₀ × (U × U) × (X × X)) (x₂' : X) :
    etaP1a₂ M t x₀ π₂ γ z x₂' = (M.distLocal.map (M.stepLocal t z.2.2.2 x₀ z.2.1)) x₂' := rfl

private lemma stepNextPMF_infoP1a_factored_apply (t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF X)
    (γ : Prescription (fun _ ↦ X) U t) (z : X₀ × (U × U) × (X × X))
    (x' : X₀ × X × X) (p₁' p₂' : X) :
    stepNextPMF M (infoP1a M) t (factoredBeliefLocal x₀ π₁ π₂) γ ((x', (p₁', p₂')), z) =
      (@ite ℝ≥0∞ (x' = (z.1, id p₁', id p₂')) (Classical.propDecidable _) 1 0) *
        (π₁ z.2.2.1 * π₂ z.2.2.2 * γ z.2.2.1 z.2.1.1 * γ z.2.2.2 z.2.1.2 *
          (M.distShared.map (M.stepShared t x₀ z.2.1)) z.1) *
        etaP1a₁ M t x₀ π₁ γ z p₁' * etaP1a₂ M t x₀ π₂ γ z p₂' := by
  classical
  rcases z with ⟨x₀', ⟨u₁₀, u₂₀⟩, x₁_t, x₂_t⟩
  change stepNextPMF M (infoP1a M) t (factoredBeliefAux id x₀ π₁ π₂) γ
      ((x', (p₁', p₂')), (x₀', ((u₁₀, u₂₀), (x₁_t, x₂_t)))) = _
  rw [stepNextPMF_factored_bind]
  have hterm : ∀ p₁ p₂ u₁ u₂,
      (M.distPMF.map (stepTransitionTuple M (infoP1a M) t (x₀, p₁, p₂) (p₁, p₂) (u₁, u₂)))
        ((x', (p₁', p₂')), (x₀', ((u₁₀, u₂₀), (x₁_t, x₂_t)))) =
      if x' = (x₀', p₁', p₂') ∧ ((u₁₀, u₂₀), (x₁_t, x₂_t)) = ((u₁, u₂), (p₁, p₂)) then
        (M.distShared.map (M.stepShared t x₀ (u₁, u₂))) x₀' *
          (M.distLocal.map (M.stepLocal t p₁ x₀ (u₁, u₂))) p₁' *
          (M.distLocal.map (M.stepLocal t p₂ x₀ (u₁, u₂))) p₂'
      else 0 := fun p₁ p₂ u₁ u₂ ↦ by
    convert distPMF_stepTransition_apply M (infoP1a M) t id id x₀ p₁ p₂ (u₁, u₂)
      (M.stepLocal t p₁ x₀ (u₁, u₂)) (M.stepLocal t p₂ x₀ (u₁, u₂)) ((u₁, u₂), (p₁, p₂))
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      x' p₁' p₂' x₀' ((u₁₀, u₂₀), (x₁_t, x₂_t)) <;> rfl
  rw [PMF.bind_apply, tsum_eq_single x₁_t]
  · rw [PMF.bind_apply, tsum_eq_single x₂_t]
    · rw [PMF.bind_apply, tsum_eq_single u₁₀]
      · rw [PMF.bind_apply, tsum_eq_single u₂₀]
        · simp only [id_eq, hterm]
          by_cases hx' : x' = (x₀', p₁', p₂')
          · simp only [hx', and_true, ↓reduceIte, one_mul, etaP1a₁_apply, etaP1a₂_apply]; ac_rfl
          · simp [hx']
        · intro u₂ hu₂; simp only [id_eq, hterm]; simp [hu₂.symm]
      · intro u₁ hu₁; simp only [PMF.bind_apply, id_eq, hterm]; simp [hu₁.symm]
    · intro p₂ hp₂; simp only [PMF.bind_apply, id_eq, hterm]; simp [hp₂.symm]
  · intro p₁ hp₁; simp only [PMF.bind_apply, id_eq, hterm]; simp [hp₁.symm]

/-- Explicit step-increment probability formula for `factoredBeliefLocal` under `infoP1a`. -/
theorem stepIncrPMF_infoP1a_factored_apply (t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF X)
    (γ : Prescription (fun _ ↦ X) U t) (z : X₀ × (U × U) × (X × X)) :
    stepIncrPMF M (infoP1a M) t (factoredBeliefLocal x₀ π₁ π₂) γ z =
      π₁ z.2.2.1 * π₂ z.2.2.2 * γ z.2.2.1 z.2.1.1 * γ z.2.2.2 z.2.1.2 *
        (M.distShared.map (M.stepShared t x₀ z.2.1)) z.1 := by
  rw [stepIncrPMF_eq_of_stepNext M (infoP1a M) t id (factoredBeliefLocal x₀ π₁ π₂) γ z z.1
    (stepNextPMF_infoP1a_factored_apply M t x₀ π₁ π₂ γ z), PMF.tsum_coe, PMF.tsum_coe,
    mul_one, mul_one]

/-- One-step compatibility of `beliefUpdate` with `factoredBeliefLocal` under `infoP1a`. -/
theorem beliefUpdate_infoP1a_factored (t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF X)
    (γ : Prescription (fun _ ↦ X) U t) {z : X₀ × (U × U) × (X × X)}
    (hz : z ∈ (stepIncrPMF M (infoP1a M) t (factoredBeliefLocal x₀ π₁ π₂) γ).support) :
    beliefUpdate M (infoP1a M) t (factoredBeliefLocal x₀ π₁ π₂) γ z =
      factoredBeliefLocal z.1 (etaP1a₁ M t x₀ π₁ γ z) (etaP1a₂ M t x₀ π₂ γ z) := by
  have hκle : π₁ z.2.2.1 * π₂ z.2.2.2 * γ z.2.2.1 z.2.1.1 * γ z.2.2.2 z.2.1.2 *
      (M.distShared.map (M.stepShared t x₀ z.2.1)) z.1 ≤ 1 :=
    mul_le_one' (mul_le_one' (mul_le_one' (mul_le_one'
      (π₁.coe_le_one _) (π₂.coe_le_one _)) ((γ _).coe_le_one _)) ((γ _).coe_le_one _))
      (PMF.coe_le_one _ _)
  have hκtop := ne_of_lt (lt_of_le_of_lt hκle ENNReal.one_lt_top)
  have hw₁top : (∑' p₁, (etaP1a₁ M t x₀ π₁ γ z) p₁) ≠ ∞ := by
    rw [PMF.tsum_coe]; exact ENNReal.one_ne_top
  have hw₂top : (∑' p₂, (etaP1a₂ M t x₀ π₂ γ z) p₂) ≠ ∞ := by
    rw [PMF.tsum_coe]; exact ENNReal.one_ne_top
  obtain ⟨hw₁0, hw₂0, hupd⟩ := beliefUpdate_eq_factoredBeliefAux_of_stepNext
    M (infoP1a M) t id (factoredBeliefLocal x₀ π₁ π₂) γ z z.1 hκtop hw₁top hw₂top
    (stepNextPMF_infoP1a_factored_apply M t x₀ π₁ π₂ γ z) hz
  have hn₁ : PMF.normalize (⇑(etaP1a₁ M t x₀ π₁ γ z)) hw₁0 hw₁top = etaP1a₁ M t x₀ π₁ γ z := by
    ext x₁'; rw [PMF.normalize_apply, PMF.tsum_coe, inv_one, mul_one]
  have hn₂ : PMF.normalize (⇑(etaP1a₂ M t x₀ π₂ γ z)) hw₂0 hw₂top = etaP1a₂ M t x₀ π₂ γ z := by
    ext x₂'; rw [PMF.normalize_apply, PMF.tsum_coe, inv_one, mul_one]
  rw [hupd, hn₁, hn₂]; rfl

/-- Almost-sure coordinator marginal evolution for agent $1$ under `infoP1a`. -/
theorem coordMarginal₁_infoP1a_succ {T : ℕ}
    (d : CoordStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) U T) {t : ℕ} (ht : t + 1 ≤ T)
    {c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) t} {z : X₀ × (U × U) × (X × X)}
    {γs : PrescHistory (fun _ ↦ X) U t} {γ : Prescription (fun _ ↦ X) U t}
    (hsupp : ((c, z), (γs, γ)) ∈ (coordObsPMF M (infoP1a M) d (t + 1) ht).support) :
    coordMarginal₁ M (infoP1a M) d (t + 1) ht (c, z) (γs, γ) =
      etaP1a₁ M t (currentShared c)
        (coordMarginal₁ M (infoP1a M) d t (Nat.le_of_succ_le ht) c γs) γ z := by
  obtain ⟨-, hc, hz, hupd⟩ := coordBelief_succ_eq_beliefUpdate M (infoP1a M) d ht hsupp
  rw [coordBelief_infoP1a_eq_factored M d (Nat.le_of_succ_le ht) hc] at hz hupd
  rw [coordMarginal₁_def, hupd, beliefUpdate_infoP1a_factored M t _ _ _ γ hz,
    factoredBeliefLocal_map_priv₁]

/-- Almost-sure coordinator marginal evolution for agent $2$ under `infoP1a`. -/
theorem coordMarginal₂_infoP1a_succ {T : ℕ}
    (d : CoordStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) U T) {t : ℕ} (ht : t + 1 ≤ T)
    {c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) t} {z : X₀ × (U × U) × (X × X)}
    {γs : PrescHistory (fun _ ↦ X) U t} {γ : Prescription (fun _ ↦ X) U t}
    (hsupp : ((c, z), (γs, γ)) ∈ (coordObsPMF M (infoP1a M) d (t + 1) ht).support) :
    coordMarginal₂ M (infoP1a M) d (t + 1) ht (c, z) (γs, γ) =
      etaP1a₂ M t (currentShared c)
        (coordMarginal₂ M (infoP1a M) d t (Nat.le_of_succ_le ht) c γs) γ z := by
  obtain ⟨-, hc, hz, hupd⟩ := coordBelief_succ_eq_beliefUpdate M (infoP1a M) d ht hsupp
  rw [coordBelief_infoP1a_eq_factored M d (Nat.le_of_succ_le ht) hc] at hz hupd
  rw [coordMarginal₂_def, hupd, beliefUpdate_infoP1a_factored M t _ _ _ γ hz,
    factoredBeliefLocal_map_priv₂]

end EtaP1a

section EtaP1bP1c

variable {X₀ U : Type u} {X W₀ W : Type*} (M : DecentralizedTeam X₀ X U W₀ W)

/-- Unnormalized Bayesian weight for a single agent's local-history marginal update in `infoP1b`. -/
noncomputable def etaWeightP1b (t : ℕ) (x₀ : X₀) (π : PMF (LocalHistory X t))
    (γ : Prescription (LocalHistory X) U t) (u : U × U) (u_i : U)
    (p' : LocalHistory X (t + 1)) : ℝ≥0∞ :=
  π p'.1 * γ p'.1 u_i * (M.distLocal.map (M.stepLocal t (currentLocal p'.1) x₀ u)) p'.2
lemma etaWeightP1b_def (t : ℕ) (x₀ : X₀) (π : PMF (LocalHistory X t))
    (γ : Prescription (LocalHistory X) U t) (u : U × U) (u_i : U) (p' : LocalHistory X (t + 1)) :
    etaWeightP1b M t x₀ π γ u u_i p' =
      π p'.1 * γ p'.1 u_i * (M.distLocal.map (M.stepLocal t (currentLocal p'.1) x₀ u)) p'.2 := rfl

lemma tsum_etaWeightP1b_eq (t : ℕ) (x₀ : X₀) (π : PMF (LocalHistory X t))
    (γ : Prescription (LocalHistory X) U t) (u : U × U) (u_i : U) :
    (∑' p' : LocalHistory X (t + 1), etaWeightP1b M t x₀ π γ u u_i p') =
      ∑' p_t : LocalHistory X t, π p_t * γ p_t u_i := by
  rw [tsum_prod' (f := etaWeightP1b M t x₀ π γ u u_i)]
  simp_rw [etaWeightP1b_def, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

private lemma tsum_etaWeightP1b_ne_top (t : ℕ) (x₀ : X₀) (π : PMF (LocalHistory X t))
    (γ : Prescription (LocalHistory X) U t) (u : U × U) (u_i : U) :
    (∑' p' : LocalHistory X (t + 1), etaWeightP1b M t x₀ π γ u u_i p') ≠ ∞ := by
  have hle : (∑' p' : LocalHistory X (t + 1), etaWeightP1b M t x₀ π γ u u_i p') ≤ 1 := by
    rw [tsum_etaWeightP1b_eq]
    exact (tsum_le_tsum fun p_t ↦ mul_le_mul_right ((γ p_t).coe_le_one _) _).trans_eq (by simp)
  exact ne_of_lt (lt_of_le_of_lt hle ENNReal.one_lt_top)

/-- Strategy-independent one-step marginal belief update $\eta^1_t$ for agent $1$ under `infoP1b`.
-/
noncomputable def etaP1b₁ (t : ℕ) (x₀ : X₀) (π₁ : PMF (LocalHistory X t))
    (γ : Prescription (LocalHistory X) U t) (z : X₀ × (U × U)) : PMF (LocalHistory X (t + 1)) :=
  @dite _ ((∑' p', etaWeightP1b M t x₀ π₁ γ z.2 z.2.1 p') ≠ 0) (Classical.propDecidable _)
    (fun h0 ↦ PMF.normalize (etaWeightP1b M t x₀ π₁ γ z.2 z.2.1) h0
      (by exact tsum_etaWeightP1b_ne_top M t x₀ π₁ γ z.2 z.2.1))
    (fun _ ↦ π₁.bind fun p_t ↦
      (M.distLocal.map (M.stepLocal t (currentLocal p_t) x₀ z.2)).map fun x' ↦ (p_t, x'))

/-- Strategy-independent one-step marginal belief update $\eta^2_t$ for agent $2$ under `infoP1b`.
-/
noncomputable def etaP1b₂ (t : ℕ) (x₀ : X₀) (π₂ : PMF (LocalHistory X t))
    (γ : Prescription (LocalHistory X) U t) (z : X₀ × (U × U)) : PMF (LocalHistory X (t + 1)) :=
  @dite _ ((∑' p', etaWeightP1b M t x₀ π₂ γ z.2 z.2.2 p') ≠ 0) (Classical.propDecidable _)
    (fun h0 ↦ PMF.normalize (etaWeightP1b M t x₀ π₂ γ z.2 z.2.2) h0
      (by exact tsum_etaWeightP1b_ne_top M t x₀ π₂ γ z.2 z.2.2))
    (fun _ ↦ π₂.bind fun p_t ↦
      (M.distLocal.map (M.stepLocal t (currentLocal p_t) x₀ z.2)).map fun x' ↦ (p_t, x'))

lemma etaP1b₁_apply_of_ne_zero (t : ℕ) (x₀ : X₀) (π₁ : PMF (LocalHistory X t))
    (γ : Prescription (LocalHistory X) U t) (z : X₀ × (U × U))
    (h0 : (∑' p', etaWeightP1b M t x₀ π₁ γ z.2 z.2.1 p') ≠ 0) (p' : LocalHistory X (t + 1)) :
    etaP1b₁ M t x₀ π₁ γ z p' =
      etaWeightP1b M t x₀ π₁ γ z.2 z.2.1 p' * (∑' q', etaWeightP1b M t x₀ π₁ γ z.2 z.2.1 q')⁻¹ := by
  rw [etaP1b₁, dite_eq_left (hc := h0), PMF.normalize_apply]

lemma etaP1b₂_apply_of_ne_zero (t : ℕ) (x₀ : X₀) (π₂ : PMF (LocalHistory X t))
    (γ : Prescription (LocalHistory X) U t) (z : X₀ × (U × U))
    (h0 : (∑' p', etaWeightP1b M t x₀ π₂ γ z.2 z.2.2 p') ≠ 0) (p' : LocalHistory X (t + 1)) :
    etaP1b₂ M t x₀ π₂ γ z p' =
      etaWeightP1b M t x₀ π₂ γ z.2 z.2.2 p' * (∑' q', etaWeightP1b M t x₀ π₂ γ z.2 z.2.2 q')⁻¹ := by
  rw [etaP1b₂, dite_eq_left (hc := h0), PMF.normalize_apply]

private lemma map_pair_left_apply {α β : Type*} (μ : PMF W) (a : α) (f : W → β) (ab : α × β) :
    (μ.map fun w ↦ (a, f w)) ab =
      @ite ℝ≥0∞ (ab.1 = a) (Classical.propDecidable _) ((μ.map f) ab.2) 0 := by
  classical
  rcases ab with ⟨a', b⟩
  by_cases ha : a' = a
  · subst ha; rw [ite_eq_left (hc := rfl),
      show (fun w ↦ (a', f w)) = (fun b' ↦ (a', b')) ∘ f from rfl, ← PMF.map_comp]
    exact pmf_map_injective_apply (μ.map f) (fun _ _ h ↦ (Prod.mk.inj h).2) b
  · rw [ite_eq_right (hnc := ha)]
    exact pmf_map_eq_zero_of_forall_ne μ fun _ h ↦ ha (Prod.mk.inj h).1

private lemma stepNextPMF_infoP1b_factored_apply (t : ℕ) (x₀ : X₀)
    (π₁ π₂ : PMF (LocalHistory X t)) (γ : Prescription (LocalHistory X) U t)
    (z : X₀ × (U × U)) (x' : X₀ × X × X) (p₁' p₂' : LocalHistory X (t + 1)) :
    stepNextPMF M (infoP1b M) t (factoredBeliefHist x₀ π₁ π₂) γ ((x', (p₁', p₂')), z) =
      (@ite ℝ≥0∞ (x' = (z.1, currentLocal p₁', currentLocal p₂'))
        (Classical.propDecidable _) 1 0) * ((M.distShared.map (M.stepShared t x₀ z.2)) z.1) *
        etaWeightP1b M t x₀ π₁ γ z.2 z.2.1 p₁' * etaWeightP1b M t x₀ π₂ γ z.2 z.2.2 p₂' := by
  classical
  rcases p₁' with ⟨q₁, x₁'⟩; rcases p₂' with ⟨q₂, x₂'⟩; rcases z with ⟨x₀', u₁₀, u₂₀⟩
  change stepNextPMF M (infoP1b M) t (factoredBeliefAux currentLocal x₀ π₁ π₂) γ
      ((x', ((q₁, x₁'), (q₂, x₂'))), (x₀', (u₁₀, u₂₀))) = _
  rw [stepNextPMF_factored_bind]
  have hterm : ∀ p₁ p₂ u₁ u₂,
      (M.distPMF.map (stepTransitionTuple M (infoP1b M) t
        (x₀, currentLocal p₁, currentLocal p₂) (p₁, p₂) (u₁, u₂)))
        ((x', ((q₁, x₁'), (q₂, x₂'))), (x₀', (u₁₀, u₂₀))) =
      if x' = (x₀', x₁', x₂') ∧ (u₁₀, u₂₀) = (u₁, u₂) then
        (M.distShared.map (M.stepShared t x₀ (u₁, u₂))) x₀' *
          (if q₁ = p₁ then (M.distLocal.map (M.stepLocal t (currentLocal p₁) x₀ (u₁, u₂))) x₁'
            else 0) *
          (if q₂ = p₂ then (M.distLocal.map (M.stepLocal t (currentLocal p₂) x₀ (u₁, u₂))) x₂'
            else 0)
      else 0 := fun p₁ p₂ u₁ u₂ ↦ by
    rw [distPMF_stepTransition_apply M (infoP1b M) t currentLocal currentLocal x₀ p₁ p₂ (u₁, u₂)
      (fun w₁ ↦ (p₁, M.stepLocal t (currentLocal p₁) x₀ (u₁, u₂) w₁))
      (fun w₂ ↦ (p₂, M.stepLocal t (currentLocal p₂) x₀ (u₁, u₂) w₂)) (u₁, u₂)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl),
      map_pair_left_apply, map_pair_left_apply]
    congr!
  rw [PMF.bind_apply, tsum_eq_single q₁]
  · rw [PMF.bind_apply, tsum_eq_single q₂]
    · rw [PMF.bind_apply, tsum_eq_single u₁₀]
      · rw [PMF.bind_apply, tsum_eq_single u₂₀]
        · rw [hterm]
          by_cases hx' : x' = (x₀', x₁', x₂')
          · have hite : @ite ℝ≥0∞ (x' = (x₀', currentLocal (t := t + 1) (q₁, x₁'),
                currentLocal (t := t + 1) (q₂, x₂'))) (Classical.propDecidable _) 1 0 = 1 :=
              ite_eq_left (hc := hx')
            rw [hite]; simp only [hx', and_self, ↓reduceIte, one_mul, etaWeightP1b_def]; ac_rfl
          · have hite : @ite ℝ≥0∞ (x' = (x₀', currentLocal (t := t + 1) (q₁, x₁'),
                currentLocal (t := t + 1) (q₂, x₂'))) (Classical.propDecidable _) 1 0 = 0 :=
              ite_eq_right (hnc := hx')
            rw [hite]; simp [hx']
        · intro u₂ hu₂; simp only [hterm]; simp [hu₂.symm]
      · intro u₁ hu₁; simp only [PMF.bind_apply, hterm]; simp [hu₁.symm]
    · intro p₂ hp₂; simp only [PMF.bind_apply, hterm]; simp [hp₂.symm]
  · intro p₁ hp₁; simp only [PMF.bind_apply, hterm]; simp [hp₁.symm]

/-- One-step compatibility of `beliefUpdate` with `factoredBeliefHist` under `infoP1b`. -/
theorem beliefUpdate_infoP1b_factored (t : ℕ) (x₀ : X₀)
    (π₁ π₂ : PMF (LocalHistory X t)) (γ : Prescription (LocalHistory X) U t) {z : X₀ × (U × U)}
    (hz : z ∈ (stepIncrPMF M (infoP1b M) t (factoredBeliefHist x₀ π₁ π₂) γ).support) :
    beliefUpdate M (infoP1b M) t (factoredBeliefHist x₀ π₁ π₂) γ z =
      factoredBeliefHist z.1 (etaP1b₁ M t x₀ π₁ γ z) (etaP1b₂ M t x₀ π₂ γ z) := by
  obtain ⟨hw₁0, hw₂0, hupd⟩ := beliefUpdate_eq_factoredBeliefAux_of_stepNext
    M (infoP1b M) t currentLocal (factoredBeliefHist x₀ π₁ π₂) γ z z.1
    ((M.distShared.map (M.stepShared t x₀ z.2)).apply_ne_top z.1)
    (tsum_etaWeightP1b_ne_top M t x₀ π₁ γ z.2 z.2.1)
    (tsum_etaWeightP1b_ne_top M t x₀ π₂ γ z.2 z.2.2)
    (stepNextPMF_infoP1b_factored_apply M t x₀ π₁ π₂ γ z) hz
  rw [hupd, etaP1b₁, dite_eq_left (hc := hw₁0), etaP1b₂, dite_eq_left (hc := hw₂0)]; rfl

/-- Almost-sure coordinator marginal evolution for agent $1$ under `infoP1b`. -/
theorem coordMarginal₁_infoP1b_succ {T : ℕ}
    (d : CoordStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T) {t : ℕ} (ht : t + 1 ≤ T)
    {c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t} {z : X₀ × (U × U)}
    {γs : PrescHistory (LocalHistory X) U t} {γ : Prescription (LocalHistory X) U t}
    (hsupp : ((c, z), (γs, γ)) ∈ (coordObsPMF M (infoP1b M) d (t + 1) ht).support) :
    coordMarginal₁ M (infoP1b M) d (t + 1) ht (c, z) (γs, γ) =
      etaP1b₁ M t (currentShared c)
        (coordMarginal₁ M (infoP1b M) d t (Nat.le_of_succ_le ht) c γs) γ z := by
  obtain ⟨-, hc, hz, hupd⟩ := coordBelief_succ_eq_beliefUpdate M (infoP1b M) d ht hsupp
  rw [coordBelief_infoP1b_eq_factored M d (Nat.le_of_succ_le ht) hc] at hz hupd
  rw [coordMarginal₁_def, hupd, beliefUpdate_infoP1b_factored M t _ _ _ γ hz,
    factoredBeliefHist_map_priv₁]

/-- Almost-sure coordinator marginal evolution for agent $2$ under `infoP1b`. -/
theorem coordMarginal₂_infoP1b_succ {T : ℕ}
    (d : CoordStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T) {t : ℕ} (ht : t + 1 ≤ T)
    {c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t} {z : X₀ × (U × U)}
    {γs : PrescHistory (LocalHistory X) U t} {γ : Prescription (LocalHistory X) U t}
    (hsupp : ((c, z), (γs, γ)) ∈ (coordObsPMF M (infoP1b M) d (t + 1) ht).support) :
    coordMarginal₂ M (infoP1b M) d (t + 1) ht (c, z) (γs, γ) =
      etaP1b₂ M t (currentShared c)
        (coordMarginal₂ M (infoP1b M) d t (Nat.le_of_succ_le ht) c γs) γ z := by
  obtain ⟨-, hc, hz, hupd⟩ := coordBelief_succ_eq_beliefUpdate M (infoP1b M) d ht hsupp
  rw [coordBelief_infoP1b_eq_factored M d (Nat.le_of_succ_le ht) hc] at hz hupd
  rw [coordMarginal₂_def, hupd, beliefUpdate_infoP1b_factored M t _ _ _ γ hz,
    factoredBeliefHist_map_priv₂]

/-- Unnormalized Bayesian weight for a single agent's current-state marginal update in `infoP1c`. -/
noncomputable def etaWeightP1c (t : ℕ) (x₀ : X₀) (π : PMF X)
    (γ : Prescription (fun _ ↦ X) U t) (u : U × U) (u_i : U) (x' : X) : ℝ≥0∞ :=
  ∑' x_t : X, π x_t * γ x_t u_i * (M.distLocal.map (M.stepLocal t x_t x₀ u)) x'
lemma etaWeightP1c_def (t : ℕ) (x₀ : X₀) (π : PMF X)
    (γ : Prescription (fun _ ↦ X) U t) (u : U × U) (u_i : U) (x' : X) :
    etaWeightP1c M t x₀ π γ u u_i x' =
      ∑' x_t : X, π x_t * γ x_t u_i * (M.distLocal.map (M.stepLocal t x_t x₀ u)) x' := rfl

lemma tsum_etaWeightP1c_eq (t : ℕ) (x₀ : X₀) (π : PMF X)
    (γ : Prescription (fun _ ↦ X) U t) (u : U × U) (u_i : U) :
    (∑' x' : X, etaWeightP1c M t x₀ π γ u u_i x') = ∑' x_t : X, π x_t * γ x_t u_i := by
  simp_rw [etaWeightP1c_def]; rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

private lemma tsum_etaWeightP1c_ne_top (t : ℕ) (x₀ : X₀) (π : PMF X)
    (γ : Prescription (fun _ ↦ X) U t) (u : U × U) (u_i : U) :
    (∑' x' : X, etaWeightP1c M t x₀ π γ u u_i x') ≠ ∞ := by
  have hle : (∑' x' : X, etaWeightP1c M t x₀ π γ u u_i x') ≤ 1 := by
    rw [tsum_etaWeightP1c_eq]
    exact (tsum_le_tsum fun x_t ↦ mul_le_mul_right ((γ x_t).coe_le_one _) _).trans_eq (by simp)
  exact ne_of_lt (lt_of_le_of_lt hle ENNReal.one_lt_top)

/-- Strategy-independent one-step marginal belief update $\eta^1_t$ for agent $1$ under `infoP1c`.
-/
noncomputable def etaP1c₁ (t : ℕ) (x₀ : X₀) (π₁ : PMF X)
    (γ : Prescription (fun _ ↦ X) U t) (z : X₀ × (U × U)) : PMF X :=
  @dite _ ((∑' x', etaWeightP1c M t x₀ π₁ γ z.2 z.2.1 x') ≠ 0) (Classical.propDecidable _)
    (fun h0 ↦ PMF.normalize (etaWeightP1c M t x₀ π₁ γ z.2 z.2.1) h0
      (by exact tsum_etaWeightP1c_ne_top M t x₀ π₁ γ z.2 z.2.1))
    (fun _ ↦ π₁)

/-- Strategy-independent one-step marginal belief update $\eta^2_t$ for agent $2$ under `infoP1c`.
-/
noncomputable def etaP1c₂ (t : ℕ) (x₀ : X₀) (π₂ : PMF X)
    (γ : Prescription (fun _ ↦ X) U t) (z : X₀ × (U × U)) : PMF X :=
  @dite _ ((∑' x', etaWeightP1c M t x₀ π₂ γ z.2 z.2.2 x') ≠ 0) (Classical.propDecidable _)
    (fun h0 ↦ PMF.normalize (etaWeightP1c M t x₀ π₂ γ z.2 z.2.2) h0
      (by exact tsum_etaWeightP1c_ne_top M t x₀ π₂ γ z.2 z.2.2))
    (fun _ ↦ π₂)

lemma etaP1c₁_apply_of_ne_zero (t : ℕ) (x₀ : X₀) (π₁ : PMF X)
    (γ : Prescription (fun _ ↦ X) U t) (z : X₀ × (U × U))
    (h0 : (∑' x', etaWeightP1c M t x₀ π₁ γ z.2 z.2.1 x') ≠ 0) (x' : X) :
    etaP1c₁ M t x₀ π₁ γ z x' =
      etaWeightP1c M t x₀ π₁ γ z.2 z.2.1 x' * (∑' y', etaWeightP1c M t x₀ π₁ γ z.2 z.2.1 y')⁻¹ := by
  rw [etaP1c₁, dite_eq_left (hc := h0), PMF.normalize_apply]

lemma etaP1c₂_apply_of_ne_zero (t : ℕ) (x₀ : X₀) (π₂ : PMF X)
    (γ : Prescription (fun _ ↦ X) U t) (z : X₀ × (U × U))
    (h0 : (∑' x', etaWeightP1c M t x₀ π₂ γ z.2 z.2.2 x') ≠ 0) (x' : X) :
    etaP1c₂ M t x₀ π₂ γ z x' =
      etaWeightP1c M t x₀ π₂ γ z.2 z.2.2 x' * (∑' y', etaWeightP1c M t x₀ π₂ γ z.2 z.2.2 y')⁻¹ := by
  rw [etaP1c₂, dite_eq_left (hc := h0), PMF.normalize_apply]

private lemma tsum_double_factor (κ : ℝ≥0∞) (a b : X → ℝ≥0∞) :
    (∑' p₁ : X, ∑' p₂ : X, a p₁ * (κ * b p₂)) = κ * (∑' p₁ : X, a p₁) * (∑' p₂ : X, b p₂) := by
  simp_rw [ENNReal.tsum_mul_left]; rw [ENNReal.tsum_mul_right]; ac_rfl

private lemma stepNextPMF_infoP1c_factored_apply (t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF X)
    (γ : Prescription (fun _ ↦ X) U t) (z : X₀ × (U × U)) (x' : X₀ × X × X) (x₁' x₂' : X) :
    stepNextPMF M (infoP1c M) t (factoredBeliefLocal x₀ π₁ π₂) γ ((x', (x₁', x₂')), z) =
      (@ite ℝ≥0∞ (x' = (z.1, id x₁', id x₂')) (Classical.propDecidable _) 1 0) *
        ((M.distShared.map (M.stepShared t x₀ z.2)) z.1) *
        etaWeightP1c M t x₀ π₁ γ z.2 z.2.1 x₁' * etaWeightP1c M t x₀ π₂ γ z.2 z.2.2 x₂' := by
  classical
  rcases z with ⟨x₀', u₁₀, u₂₀⟩
  change stepNextPMF M (infoP1c M) t (factoredBeliefAux id x₀ π₁ π₂) γ
      ((x', (x₁', x₂')), (x₀', (u₁₀, u₂₀))) = _
  rw [stepNextPMF_factored_bind]
  have hterm : ∀ p₁ p₂ u₁ u₂,
      (M.distPMF.map (stepTransitionTuple M (infoP1c M) t (x₀, p₁, p₂) (p₁, p₂) (u₁, u₂)))
        ((x', (x₁', x₂')), (x₀', (u₁₀, u₂₀))) =
      if x' = (x₀', x₁', x₂') ∧ (u₁₀, u₂₀) = (u₁, u₂) then
        (M.distShared.map (M.stepShared t x₀ (u₁, u₂))) x₀' *
          (M.distLocal.map (M.stepLocal t p₁ x₀ (u₁, u₂))) x₁' *
          (M.distLocal.map (M.stepLocal t p₂ x₀ (u₁, u₂))) x₂'
      else 0 := fun p₁ p₂ u₁ u₂ ↦ by
    convert distPMF_stepTransition_apply M (infoP1c M) t id id x₀ p₁ p₂ (u₁, u₂)
      (M.stepLocal t p₁ x₀ (u₁, u₂)) (M.stepLocal t p₂ x₀ (u₁, u₂)) (u₁, u₂)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      x' x₁' x₂' x₀' (u₁₀, u₂₀) <;> rfl
  by_cases hx' : x' = (x₀', x₁', x₂')
  · subst hx'
    have hinner : ∀ p₁ p₂ : X,
        π₁ p₁ * (π₂ p₂ * (((γ p₁).bind fun u₁ ↦ (γ p₂).bind fun u₂ ↦
          M.distPMF.map (stepTransitionTuple M (infoP1c M) t
            (x₀, id p₁, id p₂) (p₁, p₂) (u₁, u₂)))
          (((x₀', x₁', x₂'), (x₁', x₂')), (x₀', (u₁₀, u₂₀))))) =
        (π₁ p₁ * γ p₁ u₁₀ * (M.distLocal.map (M.stepLocal t p₁ x₀ (u₁₀, u₂₀))) x₁') *
          ((M.distShared.map (M.stepShared t x₀ (u₁₀, u₂₀))) x₀' *
            (π₂ p₂ * γ p₂ u₂₀ * (M.distLocal.map (M.stepLocal t p₂ x₀ (u₁₀, u₂₀))) x₂')) :=
      fun p₁ p₂ ↦ by
        rw [PMF.bind_apply, tsum_eq_single u₁₀]
        · rw [PMF.bind_apply, tsum_eq_single u₂₀]
          · simp only [id_eq, hterm, and_self, ↓reduceIte]; ac_rfl
          · intro u₂ hu₂; simp only [id_eq, hterm]; simp [hu₂.symm]
        · intro u₁ hu₁; simp only [PMF.bind_apply, id_eq, hterm]; simp [hu₁.symm]
    have hinner2 : ∀ p₁ p₂ : X,
        π₁ p₁ * (π₂ p₂ * ∑' u₁ : U, γ p₁ u₁ * ∑' u₂ : U, γ p₂ u₂ *
          (M.distPMF.map (stepTransitionTuple M (infoP1c M) t
            (x₀, id p₁, id p₂) (p₁, p₂) (u₁, u₂)))
          (((x₀', x₁', x₂'), (x₁', x₂')), (x₀', (u₁₀, u₂₀)))) =
        (π₁ p₁ * γ p₁ u₁₀ * (M.distLocal.map (M.stepLocal t p₁ x₀ (u₁₀, u₂₀))) x₁') *
          ((M.distShared.map (M.stepShared t x₀ (u₁₀, u₂₀))) x₀' *
            (π₂ p₂ * γ p₂ u₂₀ * (M.distLocal.map (M.stepLocal t p₂ x₀ (u₁₀, u₂₀))) x₂')) :=
      fun p₁ p₂ ↦ by simpa only [PMF.bind_apply] using hinner p₁ p₂
    rw [PMF.bind_apply]
    simp_rw [PMF.bind_apply]
    have htsum : (∑' p₁ : X, π₁ p₁ * ∑' p₂ : X, π₂ p₂ *
        ∑' u₁ : U, γ p₁ u₁ * ∑' u₂ : U, γ p₂ u₂ *
          (M.distPMF.map (stepTransitionTuple M (infoP1c M) t
            (x₀, id p₁, id p₂) (p₁, p₂) (u₁, u₂)))
          (((x₀', x₁', x₂'), (x₁', x₂')), (x₀', (u₁₀, u₂₀)))) =
        ∑' p₁ : X, ∑' p₂ : X,
          (π₁ p₁ * γ p₁ u₁₀ * (M.distLocal.map (M.stepLocal t p₁ x₀ (u₁₀, u₂₀))) x₁') *
            ((M.distShared.map (M.stepShared t x₀ (u₁₀, u₂₀))) x₀' *
              (π₂ p₂ * γ p₂ u₂₀ * (M.distLocal.map (M.stepLocal t p₂ x₀ (u₁₀, u₂₀))) x₂')) :=
      tsum_congr fun p₁ ↦ ENNReal.tsum_mul_left.symm.trans (tsum_congr fun p₂ ↦ hinner2 p₁ p₂)
    have hite : @ite ℝ≥0∞ ((x₀', x₁', x₂') = (x₀', id x₁', id x₂'))
        (Classical.propDecidable _) 1 0 = 1 := ite_eq_left (hc := rfl)
    rw [htsum, hite, one_mul, tsum_double_factor]; rfl
  · have hite : @ite ℝ≥0∞ (x' = (x₀', id x₁', id x₂')) (Classical.propDecidable _) 1 0 = 0 :=
      ite_eq_right (hnc := hx')
    rw [hite]; simp only [PMF.bind_apply, id_eq, hterm]; simp [hx']

/-- Explicit step-increment probability formula for `factoredBeliefLocal` under `infoP1c`. -/
theorem stepIncrPMF_infoP1c_factored_apply (t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF X)
    (γ : Prescription (fun _ ↦ X) U t) (z : X₀ × (U × U)) :
    stepIncrPMF M (infoP1c M) t (factoredBeliefLocal x₀ π₁ π₂) γ z =
      (M.distShared.map (M.stepShared t x₀ z.2)) z.1 *
        (∑' x₁ : X, π₁ x₁ * γ x₁ z.2.1) * (∑' x₂ : X, π₂ x₂ * γ x₂ z.2.2) := by
  rw [stepIncrPMF_eq_of_stepNext M (infoP1c M) t id (factoredBeliefLocal x₀ π₁ π₂) γ z z.1
    (stepNextPMF_infoP1c_factored_apply M t x₀ π₁ π₂ γ z), tsum_etaWeightP1c_eq,
    tsum_etaWeightP1c_eq]

/-- One-step compatibility of `beliefUpdate` with `factoredBeliefLocal` under `infoP1c`. -/
theorem beliefUpdate_infoP1c_factored (t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF X)
    (γ : Prescription (fun _ ↦ X) U t) {z : X₀ × (U × U)}
    (hz : z ∈ (stepIncrPMF M (infoP1c M) t (factoredBeliefLocal x₀ π₁ π₂) γ).support) :
    beliefUpdate M (infoP1c M) t (factoredBeliefLocal x₀ π₁ π₂) γ z =
      factoredBeliefLocal z.1 (etaP1c₁ M t x₀ π₁ γ z) (etaP1c₂ M t x₀ π₂ γ z) := by
  obtain ⟨hw₁0, hw₂0, hupd⟩ := beliefUpdate_eq_factoredBeliefAux_of_stepNext
    M (infoP1c M) t id (factoredBeliefLocal x₀ π₁ π₂) γ z z.1
    ((M.distShared.map (M.stepShared t x₀ z.2)).apply_ne_top z.1)
    (tsum_etaWeightP1c_ne_top M t x₀ π₁ γ z.2 z.2.1)
    (tsum_etaWeightP1c_ne_top M t x₀ π₂ γ z.2 z.2.2)
    (stepNextPMF_infoP1c_factored_apply M t x₀ π₁ π₂ γ z) hz
  rw [hupd, etaP1c₁, dite_eq_left (hc := hw₁0), etaP1c₂, dite_eq_left (hc := hw₂0)]; rfl

/-- Almost-sure coordinator marginal evolution for agent $1$ under `infoP1c`. -/
theorem coordMarginal₁_infoP1c_succ {T : ℕ}
    (d : CoordStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) {t : ℕ} (ht : t + 1 ≤ T)
    {c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t} {z : X₀ × (U × U)}
    {γs : PrescHistory (fun _ ↦ X) U t} {γ : Prescription (fun _ ↦ X) U t}
    (hsupp : ((c, z), (γs, γ)) ∈ (coordObsPMF M (infoP1c M) d (t + 1) ht).support) :
    coordMarginal₁ M (infoP1c M) d (t + 1) ht (c, z) (γs, γ) =
      etaP1c₁ M t (currentShared c)
        (coordMarginal₁ M (infoP1c M) d t (Nat.le_of_succ_le ht) c γs) γ z := by
  obtain ⟨-, hc, hz, hupd⟩ := coordBelief_succ_eq_beliefUpdate M (infoP1c M) d ht hsupp
  rw [coordBelief_infoP1c_eq_factored M d (Nat.le_of_succ_le ht) hc] at hz hupd
  rw [coordMarginal₁_def, hupd, beliefUpdate_infoP1c_factored M t _ _ _ γ hz,
    factoredBeliefLocal_map_priv₁]

/-- Almost-sure coordinator marginal evolution for agent $2$ under `infoP1c`. -/
theorem coordMarginal₂_infoP1c_succ {T : ℕ}
    (d : CoordStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) {t : ℕ} (ht : t + 1 ≤ T)
    {c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t} {z : X₀ × (U × U)}
    {γs : PrescHistory (fun _ ↦ X) U t} {γ : Prescription (fun _ ↦ X) U t}
    (hsupp : ((c, z), (γs, γ)) ∈ (coordObsPMF M (infoP1c M) d (t + 1) ht).support) :
    coordMarginal₂ M (infoP1c M) d (t + 1) ht (c, z) (γs, γ) =
      etaP1c₂ M t (currentShared c)
        (coordMarginal₂ M (infoP1c M) d t (Nat.le_of_succ_le ht) c γs) γ z := by
  obtain ⟨-, hc, hz, hupd⟩ := coordBelief_succ_eq_beliefUpdate M (infoP1c M) d ht hsupp
  rw [coordBelief_infoP1c_eq_factored M d (Nat.le_of_succ_le ht) hc] at hz hupd
  rw [coordMarginal₂_def, hupd, beliefUpdate_infoP1c_factored M t _ _ _ γ hz,
    factoredBeliefLocal_map_priv₂]

end EtaP1bP1c

end Papers.arxiv_2307_07150
