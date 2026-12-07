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

public import Papers.arxiv_2307_07150.FactoredDP
public import Papers.arxiv_2307_07150.AsymmetricReduction

/-!
# Specialized Stage Costs and Private-Information Reduction

This module formalizes under standard Lean axioms the specialized nonnegative stage-cost model in
which a deterministic current-state action map achieves zero stage cost at every shared state,
proving dynamic-programming value vanishing, optimal prescription attainment, and symmetric
behavioral optimality in both `infoP1b` and `infoP1c` on finite and arbitrary discrete spaces.

## Main declarations

- `Papers.arxiv_2307_07150.prescOfMapP1b`, `Papers.arxiv_2307_07150.prescOfMapP1c`,
  `Papers.arxiv_2307_07150.symStrategyOfMapP1b`, `Papers.arxiv_2307_07150.symStrategyOfMapP1c`,
  `Papers.arxiv_2307_07150.prescOfStateMapP1b`, `Papers.arxiv_2307_07150.prescOfStateMapP1c`,
  `Papers.arxiv_2307_07150.symStrategyOfStateMapP1b`,
  `Papers.arxiv_2307_07150.symStrategyOfStateMapP1c`: deterministic current-state prescriptions
  and symmetric behavioral strategies in `infoP1b` and `infoP1c`.
- `Papers.arxiv_2307_07150.dpValueP1b_eq_zero`,
  `Papers.arxiv_2307_07150.dpQP1b_prescOfMapP1b_eq_zero`,
  `Papers.arxiv_2307_07150.dpValueP1c_eq_zero`,
  `Papers.arxiv_2307_07150.dpQP1c_prescOfMapP1c_eq_zero`,
  `Papers.arxiv_2307_07150.dpQP1b_stateMap_nonneg_and_zero`,
  `Papers.arxiv_2307_07150.dpQP1c_stateMap_nonneg_and_zero`: backward-induction DP optimality of
  deterministic current-state prescriptions.
- `Papers.arxiv_2307_07150.isOptimalSymmetric_symStrategyOfMapP1b`,
  `Papers.arxiv_2307_07150.isOptimalSymmetric_symStrategyOfMapP1c`,
  `Papers.arxiv_2307_07150.isOptimalSymmetric_symStrategyOfStateMapP1b`,
  `Papers.arxiv_2307_07150.isOptimalSymmetric_symStrategyOfStateMapP1c`,
  `Papers.arxiv_2307_07150.isENNRealOptimalSymmetric_symStrategyOfStateMapP1b`,
  `Papers.arxiv_2307_07150.isENNRealOptimalSymmetric_symStrategyOfStateMapP1c`,
  `Papers.arxiv_2307_07150.paperIntSpecialCost`, `Papers.arxiv_2307_07150.intSpecialCost`:
  finite-space and discrete-space symmetric optimality and integer specialized-cost benchmarks.

## Source correspondence

Source files: `main.tex` and `AppendixF.tex` (`arXiv:2307.07150v1`):

- Section IV-A-1, Lemma 4 (`\label{thm:dpcost}`, `\eqref{eq:qfun_cost}`, `main.tex:749-811`,
  `AppendixF.tex:32-107`): `prescOfMapP1b`, `prescOfMapP1c`, `symStrategyOfMapP1b`,
  `symStrategyOfMapP1c`, `prescOfStateMapP1b`, `prescOfStateMapP1c`, `symStrategyOfStateMapP1b`,
  `symStrategyOfStateMapP1c`, `liftStrategyP1cToP1b_symStrategyOfStateMapP1c`,
  `dpValueP1b_eq_zero`, `dpQP1b_nonneg`, `dpQP1b_prescOfMapP1b_eq_zero`, `dpValueP1c_eq_zero`,
  `dpQP1c_nonneg`, `dpQP1c_prescOfMapP1c_eq_zero`, `dpQP1b_stateMap_nonneg_and_zero`,
  `dpQP1c_stateMap_nonneg_and_zero`, `isOptimalSymmetric_symStrategyOfStateMapP1b`,
  `isOptimalSymmetric_symStrategyOfStateMapP1c`, `paperIntSpecialCost`,
  `isENNRealOptimalSymmetric_paperIntSpecialCost_P1b`,
  `isENNRealOptimalSymmetric_paperIntSpecialCost_P1c`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2307_07150

universe u

/-! ### Deterministic Current-State Prescriptions and Symmetric Strategies -/

/-- Deterministic prescription in `infoP1b` induced by a stage-and-shared-state action map $f$. -/
noncomputable def prescOfMapP1b {X₀ X U : Type*} (f : ℕ → X₀ → X → U) (t : ℕ) (x₀ : X₀) :
    Prescription (LocalHistory X) U t := fun p ↦ PMF.pure (f t x₀ (currentLocal p))
lemma prescOfMapP1b_def {X₀ X U : Type*} (f : ℕ → X₀ → X → U) (t : ℕ) (x₀ : X₀) :
    prescOfMapP1b f t x₀ = fun p ↦ PMF.pure (f t x₀ (currentLocal p)) := rfl
@[simp, grind =]
lemma prescOfMapP1b_apply {X₀ X U : Type*} (f : ℕ → X₀ → X → U) (t : ℕ) (x₀ : X₀)
    (p : LocalHistory X t) : prescOfMapP1b f t x₀ p = PMF.pure (f t x₀ (currentLocal p)) := rfl

/-- Deterministic prescription in `infoP1c` induced by a stage-and-shared-state action map $f$. -/
noncomputable def prescOfMapP1c {X₀ X U : Type*} (f : ℕ → X₀ → X → U) (t : ℕ) (x₀ : X₀) :
    Prescription (fun _ ↦ X) U t := fun x ↦ PMF.pure (f t x₀ x)
lemma prescOfMapP1c_def {X₀ X U : Type*} (f : ℕ → X₀ → X → U) (t : ℕ) (x₀ : X₀) :
    prescOfMapP1c f t x₀ = fun x ↦ PMF.pure (f t x₀ x) := rfl
@[simp, grind =]
lemma prescOfMapP1c_apply {X₀ X U : Type*} (f : ℕ → X₀ → X → U) (t : ℕ) (x₀ : X₀) (x : X) :
    prescOfMapP1c f t x₀ x = PMF.pure (f t x₀ x) := rfl

/-- Deterministic prescription in `infoP1b` induced by a state-only action map $m : X \to U$. -/
noncomputable def prescOfStateMapP1b {X U : Type*} (m : X → U) (t : ℕ) :
    Prescription (LocalHistory X) U t := fun p ↦ PMF.pure (m (currentLocal p))
@[simp, grind =]
lemma prescOfStateMapP1b_apply {X U : Type*} (m : X → U) (t : ℕ) (p : LocalHistory X t) :
    prescOfStateMapP1b m t p = PMF.pure (m (currentLocal p)) := rfl

/-- Deterministic prescription in `infoP1c` induced by a state-only action map $m : X \to U$. -/
noncomputable def prescOfStateMapP1c {X U : Type*} (m : X → U) (t : ℕ) :
    Prescription (fun _ ↦ X) U t := fun x ↦ PMF.pure (m x)
@[simp, grind =]
lemma prescOfStateMapP1c_apply {X U : Type*} (m : X → U) (t : ℕ) (x : X) :
    prescOfStateMapP1c m t x = PMF.pure (m x) := rfl

/-- Deterministic symmetric behavioral strategy in `infoP1b` choosing $f_t(X^0_t, X^i_t)$. -/
noncomputable def symStrategyOfMapP1b {X₀ U : Type u} {X : Type*} (f : ℕ → X₀ → X → U) {T : ℕ} :
    AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T :=
  fun t p c ↦ PMF.pure (f t.val (currentShared c) (currentLocal p))
lemma symStrategyOfMapP1b_def {X₀ U : Type u} {X : Type*} (f : ℕ → X₀ → X → U) {T : ℕ} :
    symStrategyOfMapP1b (T := T) f =
      fun t p c ↦ PMF.pure (f t.val (currentShared c) (currentLocal p)) := rfl
@[simp, grind =]
lemma symStrategyOfMapP1b_apply {X₀ U : Type u} {X : Type*} (f : ℕ → X₀ → X → U) {T : ℕ}
    (t : Fin T) (p : LocalHistory X t.val) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t.val) :
    symStrategyOfMapP1b f t p c = PMF.pure (f t.val (currentShared c) (currentLocal p)) := rfl
lemma isDeterministicStrategy_symStrategyOfMapP1b {X₀ U : Type u} {X : Type*}
    (f : ℕ → X₀ → X → U) {T : ℕ} : IsDeterministicStrategy (symStrategyOfMapP1b (T := T) f) :=
  fun _ _ _ ↦ ⟨_, rfl⟩

/-- Deterministic symmetric behavioral strategy in `infoP1c` choosing $f_t(X^0_t, X^i_t)$. -/
noncomputable def symStrategyOfMapP1c {X₀ U : Type u} {X : Type*} (f : ℕ → X₀ → X → U) {T : ℕ} :
    AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T :=
  fun t x c ↦ PMF.pure (f t.val (currentShared c) x)
lemma symStrategyOfMapP1c_def {X₀ U : Type u} {X : Type*} (f : ℕ → X₀ → X → U) {T : ℕ} :
    symStrategyOfMapP1c (T := T) f = fun t x c ↦ PMF.pure (f t.val (currentShared c) x) := rfl
@[simp, grind =]
lemma symStrategyOfMapP1c_apply {X₀ U : Type u} {X : Type*} (f : ℕ → X₀ → X → U) {T : ℕ}
    (t : Fin T) (x : X) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t.val) :
    symStrategyOfMapP1c f t x c = PMF.pure (f t.val (currentShared c) x) := rfl
lemma isDeterministicStrategy_symStrategyOfMapP1c {X₀ U : Type u} {X : Type*}
    (f : ℕ → X₀ → X → U) {T : ℕ} : IsDeterministicStrategy (symStrategyOfMapP1c (T := T) f) :=
  fun _ _ _ ↦ ⟨_, rfl⟩

/-- Deterministic symmetric behavioral strategy in `infoP1b` choosing $U^i_t = m(X^i_t)$. -/
noncomputable def symStrategyOfStateMapP1b {X₀ U : Type u} {X : Type*} (m : X → U) {T : ℕ} :
    AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T :=
  symStrategyOfMapP1b fun _ _ x ↦ m x
@[simp, grind =]
lemma symStrategyOfStateMapP1b_apply {X₀ U : Type u} {X : Type*} (m : X → U) {T : ℕ}
    (t : Fin T) (p : LocalHistory X t.val) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t.val) :
    symStrategyOfStateMapP1b m t p c = PMF.pure (m (currentLocal p)) := rfl

/-- Deterministic symmetric behavioral strategy in `infoP1c` choosing $U^i_t = m(X^i_t)$. -/
noncomputable def symStrategyOfStateMapP1c {X₀ U : Type u} {X : Type*} (m : X → U) {T : ℕ} :
    AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T :=
  symStrategyOfMapP1c fun _ _ x ↦ m x
@[simp, grind =]
lemma symStrategyOfStateMapP1c_apply {X₀ U : Type u} {X : Type*} (m : X → U) {T : ℕ}
    (t : Fin T) (x : X) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t.val) :
    symStrategyOfStateMapP1c m t x c = PMF.pure (m x) := rfl

/-- Lifting `symStrategyOfStateMapP1c m` from `infoP1c` to `infoP1b` yields
`symStrategyOfStateMapP1b m`. -/
@[simp, grind =]
lemma liftStrategyP1cToP1b_symStrategyOfStateMapP1c {X₀ U : Type u} {X : Type*}
    (m : X → U) {T : ℕ} :
    liftStrategyP1cToP1b (symStrategyOfStateMapP1c (X₀ := X₀) (T := T) m) =
      symStrategyOfStateMapP1b (X₀ := X₀) (T := T) m := rfl

/-! ### Dynamic-Programming Optimality for Specialized Stage Costs -/

section SpecializedCostDP

variable {X₀ U : Type u} {X W₀ W : Type*} (M : DecentralizedTeam X₀ X U W₀ W)

private lemma stageSum_pure_zero {P : Type*} [Fintype P] [Fintype U]
    (t : ℕ) (loc : P → X) (x₀ : X₀) (π₁ π₂ : PMF P) (f : ℕ → X₀ → X → U)
    (hz : ∀ x₁ x₂ : X, M.stageCost t (x₀, x₁, x₂) (f t x₀ x₁, f t x₀ x₂) = 0) :
    (∑ p₁ : P, (π₁ p₁).toReal * ∑ p₂ : P, (π₂ p₂).toReal *
      ∑ u₁ : U, ((PMF.pure (f t x₀ (loc p₁)) : PMF U) u₁).toReal *
        ∑ u₂ : U, ((PMF.pure (f t x₀ (loc p₂)) : PMF U) u₂).toReal *
          M.stageCost t (x₀, loc p₁, loc p₂) (u₁, u₂)) = 0 := by
  classical
  refine Finset.sum_eq_zero fun p₁ _ ↦ mul_eq_zero_of_right _
    (Finset.sum_eq_zero fun p₂ _ ↦ mul_eq_zero_of_right _ ?_)
  rw [Finset.sum_eq_single (f t x₀ (loc p₁))]
  · rw [Finset.sum_eq_single (f t x₀ (loc p₂))]
    · simp [hz (loc p₁) (loc p₂)]
    · intro u₂ _ hu₂; simp [hu₂]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u₁ _ hu₁; simp [hu₁]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma stageSum_nonneg {P : Type*} [Fintype P] [Fintype U]
    (t : ℕ) (loc : P → X) (x₀ : X₀) (π₁ π₂ : PMF P) (γ : P → PMF U)
    (hnn : ∀ (x : X₀ × X × X) (u : U × U), 0 ≤ M.stageCost t x u) :
    0 ≤ ∑ p₁ : P, (π₁ p₁).toReal * ∑ p₂ : P, (π₂ p₂).toReal *
      ∑ u₁ : U, (γ p₁ u₁).toReal * ∑ u₂ : U, (γ p₂ u₂).toReal *
        M.stageCost t (x₀, loc p₁, loc p₂) (u₁, u₂) :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg <|
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg <|
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg <|
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (hnn _ _)

/-- Under nonnegative stage costs with a zero-cost action map `f`, `dpValueP1b` vanishes
identically at all stages $t \le T$. -/
theorem dpValueP1b_eq_zero [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ}
    (hcost_nonneg : ∀ (t : Fin T) (x : X₀ × X × X) (u : U × U), 0 ≤ M.stageCost t.val x u)
    (f : ℕ → X₀ → X → U)
    (hzero : ∀ (t : Fin T) (x₀ : X₀) (x₁ x₂ : X),
      M.stageCost t.val (x₀, x₁, x₂) (f t.val x₀ x₁, f t.val x₀ x₂) = 0)
    {t : ℕ} (ht : t ≤ T) (x₀ : X₀) (π₁ π₂ : PMF (LocalHistory X t)) :
    dpValueP1b M T t x₀ π₁ π₂ = 0 := by
  suffices h : ∀ rem : ℕ, ∀ (s : ℕ), s ≤ T → T - s = rem →
      ∀ (y₀ : X₀) (q₁ q₂ : PMF (LocalHistory X s)), dpValueP1b M T s y₀ q₁ q₂ = 0 from
    h (T - t) t ht rfl x₀ π₁ π₂
  intro rem; induction rem with
  | zero =>
      intro s hs hrem y₀ q₁ q₂
      obtain rfl : s = T := by omega
      exact dpValueP1b_self M s y₀ q₁ q₂
  | succ k ih =>
      intro s hs hrem y₀ q₁ q₂
      have hlt : s < T := by omega
      have hQ : ∀ γ, dpQP1b M T s y₀ q₁ q₂ γ =
          ∑ p₁ : LocalHistory X s, (q₁ p₁).toReal * ∑ p₂ : LocalHistory X s, (q₂ p₂).toReal *
            ∑ u₁ : U, (γ p₁ u₁).toReal * ∑ u₂ : U, (γ p₂ u₂).toReal *
              M.stageCost s (y₀, currentLocal p₁, currentLocal p₂) (u₁, u₂) := fun γ ↦ by
        rw [dpQP1b_eq, add_eq_left]
        exact Finset.sum_eq_zero fun z _ ↦ by
          rw [ih (s + 1) (Nat.succ_le_of_lt hlt) (by omega), mul_zero]
      rw [dpValueP1b_eq_sInf M hlt]
      refine IsLeast.csInf_eq ⟨⟨prescOfMapP1b f s y₀, ?_⟩, ?_⟩
      · rw [hQ]; exact stageSum_pure_zero M s currentLocal y₀ q₁ q₂ f (hzero ⟨s, hlt⟩ y₀)
      · rintro _ ⟨γ, rfl⟩; rw [hQ]
        exact stageSum_nonneg M s currentLocal y₀ q₁ q₂ γ (hcost_nonneg ⟨s, hlt⟩)

/-- Under nonnegative stage costs with a zero-cost action map `f`, `dpQP1b` is nonnegative. -/
theorem dpQP1b_nonneg [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ} (t : Fin T)
    (hcost_nonneg : ∀ (s : Fin T) (x : X₀ × X × X) (u : U × U), 0 ≤ M.stageCost s.val x u)
    (f : ℕ → X₀ → X → U)
    (hzero : ∀ (s : Fin T) (x₀ : X₀) (x₁ x₂ : X),
      M.stageCost s.val (x₀, x₁, x₂) (f s.val x₀ x₁, f s.val x₀ x₂) = 0)
    (x₀ : X₀) (π₁ π₂ : PMF (LocalHistory X t.val))
    (γ : Prescription (LocalHistory X) U t.val) :
    0 ≤ dpQP1b M T t.val x₀ π₁ π₂ γ := by
  rw [dpQP1b_eq]
  simp only [dpValueP1b_eq_zero M hcost_nonneg f hzero (Nat.succ_le_of_lt t.isLt), mul_zero,
    Finset.sum_const_zero, add_zero]
  exact stageSum_nonneg M t.val currentLocal x₀ π₁ π₂ γ (hcost_nonneg t)

/-- Under nonnegative stage costs with a zero-cost action map `f`, `prescOfMapP1b f t.val x₀`
achieves `dpQP1b = 0`. -/
theorem dpQP1b_prescOfMapP1b_eq_zero [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ} (t : Fin T)
    (hcost_nonneg : ∀ (s : Fin T) (x : X₀ × X × X) (u : U × U), 0 ≤ M.stageCost s.val x u)
    (f : ℕ → X₀ → X → U)
    (hzero : ∀ (s : Fin T) (x₀ : X₀) (x₁ x₂ : X),
      M.stageCost s.val (x₀, x₁, x₂) (f s.val x₀ x₁, f s.val x₀ x₂) = 0)
    (x₀ : X₀) (π₁ π₂ : PMF (LocalHistory X t.val)) :
    dpQP1b M T t.val x₀ π₁ π₂ (prescOfMapP1b f t.val x₀) = 0 := by
  rw [dpQP1b_eq]
  simp only [dpValueP1b_eq_zero M hcost_nonneg f hzero (Nat.succ_le_of_lt t.isLt), mul_zero,
    Finset.sum_const_zero, add_zero]
  exact stageSum_pure_zero M t.val currentLocal x₀ π₁ π₂ f (hzero t x₀)

/-- Under nonnegative stage costs with a zero-cost action map `f`, `dpValueP1c` vanishes
identically at all stages $t \le T$. -/
theorem dpValueP1c_eq_zero [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ}
    (hcost_nonneg : ∀ (t : Fin T) (x : X₀ × X × X) (u : U × U), 0 ≤ M.stageCost t.val x u)
    (f : ℕ → X₀ → X → U)
    (hzero : ∀ (t : Fin T) (x₀ : X₀) (x₁ x₂ : X),
      M.stageCost t.val (x₀, x₁, x₂) (f t.val x₀ x₁, f t.val x₀ x₂) = 0)
    {t : ℕ} (ht : t ≤ T) (x₀ : X₀) (π₁ π₂ : PMF X) :
    dpValueP1c M T t x₀ π₁ π₂ = 0 := by
  suffices h : ∀ rem : ℕ, ∀ (s : ℕ), s ≤ T → T - s = rem →
      ∀ (y₀ : X₀) (q₁ q₂ : PMF X), dpValueP1c M T s y₀ q₁ q₂ = 0 from
    h (T - t) t ht rfl x₀ π₁ π₂
  intro rem; induction rem with
  | zero =>
      intro s hs hrem y₀ q₁ q₂
      obtain rfl : s = T := by omega
      exact dpValueP1c_self M s y₀ q₁ q₂
  | succ k ih =>
      intro s hs hrem y₀ q₁ q₂
      have hlt : s < T := by omega
      have hQ : ∀ γ, dpQP1c M T s y₀ q₁ q₂ γ =
          ∑ p₁ : X, (q₁ p₁).toReal * ∑ p₂ : X, (q₂ p₂).toReal *
            ∑ u₁ : U, (γ p₁ u₁).toReal * ∑ u₂ : U, (γ p₂ u₂).toReal *
              M.stageCost s (y₀, p₁, p₂) (u₁, u₂) := fun γ ↦ by
        rw [dpQP1c_eq, add_eq_left]
        exact Finset.sum_eq_zero fun z _ ↦ by
          rw [ih (s + 1) (Nat.succ_le_of_lt hlt) (by omega), mul_zero]
      rw [dpValueP1c_eq_sInf M hlt]
      refine IsLeast.csInf_eq ⟨⟨prescOfMapP1c f s y₀, ?_⟩, ?_⟩
      · rw [hQ]; exact stageSum_pure_zero M s id y₀ q₁ q₂ f (hzero ⟨s, hlt⟩ y₀)
      · rintro _ ⟨γ, rfl⟩; rw [hQ]
        exact stageSum_nonneg M s id y₀ q₁ q₂ γ (hcost_nonneg ⟨s, hlt⟩)

/-- Under nonnegative stage costs with a zero-cost action map `f`, `dpQP1c` is nonnegative. -/
theorem dpQP1c_nonneg [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ} (t : Fin T)
    (hcost_nonneg : ∀ (s : Fin T) (x : X₀ × X × X) (u : U × U), 0 ≤ M.stageCost s.val x u)
    (f : ℕ → X₀ → X → U)
    (hzero : ∀ (s : Fin T) (x₀ : X₀) (x₁ x₂ : X),
      M.stageCost s.val (x₀, x₁, x₂) (f s.val x₀ x₁, f s.val x₀ x₂) = 0)
    (x₀ : X₀) (π₁ π₂ : PMF X) (γ : Prescription (fun _ ↦ X) U t.val) :
    0 ≤ dpQP1c M T t.val x₀ π₁ π₂ γ := by
  rw [dpQP1c_eq]
  simp only [dpValueP1c_eq_zero M hcost_nonneg f hzero (Nat.succ_le_of_lt t.isLt), mul_zero,
    Finset.sum_const_zero, add_zero]
  exact stageSum_nonneg M t.val id x₀ π₁ π₂ γ (hcost_nonneg t)

/-- Under nonnegative stage costs with a zero-cost action map `f`, `prescOfMapP1c f t.val x₀`
achieves `dpQP1c = 0`. -/
theorem dpQP1c_prescOfMapP1c_eq_zero [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ} (t : Fin T)
    (hcost_nonneg : ∀ (s : Fin T) (x : X₀ × X × X) (u : U × U), 0 ≤ M.stageCost s.val x u)
    (f : ℕ → X₀ → X → U)
    (hzero : ∀ (s : Fin T) (x₀ : X₀) (x₁ x₂ : X),
      M.stageCost s.val (x₀, x₁, x₂) (f s.val x₀ x₁, f s.val x₀ x₂) = 0)
    (x₀ : X₀) (π₁ π₂ : PMF X) :
    dpQP1c M T t.val x₀ π₁ π₂ (prescOfMapP1c f t.val x₀) = 0 := by
  rw [dpQP1c_eq]
  simp only [dpValueP1c_eq_zero M hcost_nonneg f hzero (Nat.succ_le_of_lt t.isLt), mul_zero,
    Finset.sum_const_zero, add_zero]
  exact stageSum_pure_zero M t.val id x₀ π₁ π₂ f (hzero t x₀)

/-- State-only `Q`-function optimality inequality $Q_t(\pi^1_t, \pi^2_t, x^0_t, \gamma_t) \ge
Q_t(\pi^1_t, \pi^2_t, x^0_t, m) = 0$ in `infoP1b`. -/
theorem dpQP1b_stateMap_nonneg_and_zero [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ} (t : Fin T)
    (hcost_nonneg : ∀ (s : Fin T) (x : X₀ × X × X) (u : U × U), 0 ≤ M.stageCost s.val x u)
    (m : X → U)
    (hzero : ∀ (s : Fin T) (x₀ : X₀) (x₁ x₂ : X),
      M.stageCost s.val (x₀, x₁, x₂) (m x₁, m x₂) = 0)
    (x₀ : X₀) (π₁ π₂ : PMF (LocalHistory X t.val))
    (γ : Prescription (LocalHistory X) U t.val) :
    dpQP1b M T t.val x₀ π₁ π₂ (prescOfStateMapP1b m t.val) = 0 ∧
      dpQP1b M T t.val x₀ π₁ π₂ (prescOfStateMapP1b m t.val) ≤ dpQP1b M T t.val x₀ π₁ π₂ γ := by
  have hz := dpQP1b_prescOfMapP1b_eq_zero M t hcost_nonneg (fun _ _ x ↦ m x) hzero x₀ π₁ π₂
  have hnn := dpQP1b_nonneg M t hcost_nonneg (fun _ _ x ↦ m x) hzero x₀ π₁ π₂ γ
  change dpQP1b M T t.val x₀ π₁ π₂ (prescOfMapP1b (fun _ _ x ↦ m x) t.val x₀) = 0 ∧ _
  exact ⟨hz, hz.trans_le hnn⟩

/-- State-only `Q`-function optimality inequality $Q_t(\pi^1_t, \pi^2_t, x^0_t, \gamma_t) \ge
Q_t(\pi^1_t, \pi^2_t, x^0_t, m) = 0$ in `infoP1c`. -/
theorem dpQP1c_stateMap_nonneg_and_zero [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ} (t : Fin T)
    (hcost_nonneg : ∀ (s : Fin T) (x : X₀ × X × X) (u : U × U), 0 ≤ M.stageCost s.val x u)
    (m : X → U)
    (hzero : ∀ (s : Fin T) (x₀ : X₀) (x₁ x₂ : X),
      M.stageCost s.val (x₀, x₁, x₂) (m x₁, m x₂) = 0)
    (x₀ : X₀) (π₁ π₂ : PMF X) (γ : Prescription (fun _ ↦ X) U t.val) :
    dpQP1c M T t.val x₀ π₁ π₂ (prescOfStateMapP1c m t.val) = 0 ∧
      dpQP1c M T t.val x₀ π₁ π₂ (prescOfStateMapP1c m t.val) ≤ dpQP1c M T t.val x₀ π₁ π₂ γ := by
  have hz := dpQP1c_prescOfMapP1c_eq_zero M t hcost_nonneg (fun _ _ x ↦ m x) hzero x₀ π₁ π₂
  have hnn := dpQP1c_nonneg M t hcost_nonneg (fun _ _ x ↦ m x) hzero x₀ π₁ π₂ γ
  change dpQP1c M T t.val x₀ π₁ π₂ (prescOfMapP1c (fun _ _ x ↦ m x) t.val x₀) = 0 ∧ _
  exact ⟨hz, hz.trans_le hnn⟩

/-! ### General Discrete-Space and Finite-Space Behavioral Optimality -/

private lemma stageCost_eq_zero_of_stageStateAction_ne_zero {Priv : ℕ → Type*} {Incr : ℕ → Type u}
    (I : InfoStructure X₀ X U W₀ W Priv X₀ Incr) {T : ℕ}
    (loc : ∀ s, Priv s → X) (sh : ∀ s, HistoryPrefix X₀ Incr s → X₀) (f : ℕ → X₀ → X → U)
    (hzero : ∀ (t : Fin T) (x₀ : X₀) (x₁ x₂ : X),
      M.stageCost t.val (x₀, x₁, x₂) (f t.val x₀ x₁, f t.val x₀ x₂) = 0)
    (hstate : ∀ (t : Fin T) x p c,
      (x, p, c) ∈ (rollout M I (fun s p c ↦ PMF.pure (f s.val (sh s.val c) (loc s.val p)))
        (fun s p c ↦ PMF.pure (f s.val (sh s.val c) (loc s.val p)))
        t.val (Nat.le_of_lt t.isLt)).support →
      x = (sh t.val c, loc t.val p.1, loc t.val p.2))
    (t : Fin T) {xu : (X₀ × X × X) × (U × U)}
    (hne : stageStateActionPMF M I (fun s p c ↦ PMF.pure (f s.val (sh s.val c) (loc s.val p)))
      (fun s p c ↦ PMF.pure (f s.val (sh s.val c) (loc s.val p))) t xu ≠ 0) :
    M.stageCost t.val xu.1 xu.2 = 0 := by
  rw [stageStateActionPMF_apply] at hne
  obtain ⟨⟨p, c⟩, hq⟩ : ∃ pc : (Priv t.val × Priv t.val) × HistoryPrefix X₀ Incr t.val,
      stageFullPMF M I (fun s p c ↦ PMF.pure (f s.val (sh s.val c) (loc s.val p)))
        (fun s p c ↦ PMF.pure (f s.val (sh s.val c) (loc s.val p))) t
        (xu.1, pc.1, pc.2, xu.2) ≠ 0 := by
    by_contra! hall; exact hne (by simp [hall])
  obtain ⟨hr, hu₁, hu₂⟩ := (mem_support_stageFullPMF M I _ _ t (xu.1, p, c, xu.2)).mp
    ((PMF.mem_support_iff _ _).mpr hq)
  rw [PMF.support_pure, Set.mem_singleton_iff] at hu₁ hu₂
  rcases xu with ⟨x, u₁, u₂⟩
  dsimp only at hr hu₁ hu₂ ⊢
  rw [hstate t x p c hr, hu₁, hu₂, hzero]

/-- On arbitrary discrete state and action spaces, `symStrategyOfMapP1b f` achieves zero
`ennrealExpectedCost` under `infoP1b`. -/
theorem ennrealExpectedCost_symStrategyOfMapP1b_eq_zero {T : ℕ} (f : ℕ → X₀ → X → U)
    (hzero : ∀ (t : Fin T) (x₀ : X₀) (x₁ x₂ : X),
      M.stageCost t.val (x₀, x₁, x₂) (f t.val x₀ x₁, f t.val x₀ x₂) = 0) :
    ennrealExpectedCost M (infoP1b M) (symStrategyOfMapP1b (T := T) f)
      (symStrategyOfMapP1b (T := T) f) = 0 := by
  rw [ennrealExpectedCost_def]
  refine Finset.sum_eq_zero fun t _ ↦ tsum_eq_zero_iff.mpr fun xu ↦ ?_
  by_cases hne : stageStateActionPMF M (infoP1b M) (symStrategyOfMapP1b f)
      (symStrategyOfMapP1b f) t xu = 0
  · simp [hne]
  · rw [stageCost_eq_zero_of_stageStateAction_ne_zero M (infoP1b M)
      (fun _ ↦ currentLocal) (fun _ ↦ currentShared) f hzero
      (fun _ x _ _ hp ↦ by
        obtain ⟨h1, h2, h0⟩ := mem_support_rollout_infoP1b_currentLocal M _ _ _ hp
        rcases x with ⟨_, _, _⟩; simp only at h1 h2 h0; rw [h0, h1, h2]) t hne]; simp

/-- On arbitrary discrete state and action spaces, `symStrategyOfMapP1c f` achieves zero
`ennrealExpectedCost` under `infoP1c`. -/
theorem ennrealExpectedCost_symStrategyOfMapP1c_eq_zero {T : ℕ} (f : ℕ → X₀ → X → U)
    (hzero : ∀ (t : Fin T) (x₀ : X₀) (x₁ x₂ : X),
      M.stageCost t.val (x₀, x₁, x₂) (f t.val x₀ x₁, f t.val x₀ x₂) = 0) :
    ennrealExpectedCost M (infoP1c M) (symStrategyOfMapP1c (T := T) f)
      (symStrategyOfMapP1c (T := T) f) = 0 := by
  rw [ennrealExpectedCost_def]
  refine Finset.sum_eq_zero fun t _ ↦ tsum_eq_zero_iff.mpr fun xu ↦ ?_
  by_cases hne : stageStateActionPMF M (infoP1c M) (symStrategyOfMapP1c f)
      (symStrategyOfMapP1c f) t xu = 0
  · simp [hne]
  · rw [stageCost_eq_zero_of_stageStateAction_ne_zero M (infoP1c M)
      (fun _ ↦ id) (fun _ ↦ currentShared) f hzero
      (fun _ x _ _ hp ↦ by
        obtain ⟨h1, h2, h0⟩ := mem_support_rollout_infoP1c_eq M _ _ _ hp
        rcases x with ⟨_, _, _⟩; simp only at h1 h2 h0; rw [h0, h1, h2]; rfl) t hne]; simp

/-- On arbitrary discrete spaces, `symStrategyOfMapP1b f` is an optimal symmetric strategy under
`infoP1b` with respect to `ennrealExpectedCost`. -/
theorem isENNRealOptimalSymmetric_symStrategyOfMapP1b {T : ℕ} (f : ℕ → X₀ → X → U)
    (hzero : ∀ (t : Fin T) (x₀ : X₀) (x₁ x₂ : X),
      M.stageCost t.val (x₀, x₁, x₂) (f t.val x₀ x₁, f t.val x₀ x₂) = 0) :
    IsENNRealOptimalSymmetric M (infoP1b M) (symStrategyOfMapP1b (T := T) f) := fun _ ↦ by
  rw [ennrealExpectedCost_symStrategyOfMapP1b_eq_zero M f hzero]; exact bot_le

/-- On arbitrary discrete spaces, `symStrategyOfMapP1c f` is an optimal symmetric strategy under
`infoP1c` with respect to `ennrealExpectedCost`. -/
theorem isENNRealOptimalSymmetric_symStrategyOfMapP1c {T : ℕ} (f : ℕ → X₀ → X → U)
    (hzero : ∀ (t : Fin T) (x₀ : X₀) (x₁ x₂ : X),
      M.stageCost t.val (x₀, x₁, x₂) (f t.val x₀ x₁, f t.val x₀ x₂) = 0) :
    IsENNRealOptimalSymmetric M (infoP1c M) (symStrategyOfMapP1c (T := T) f) := fun _ ↦ by
  rw [ennrealExpectedCost_symStrategyOfMapP1c_eq_zero M f hzero]; exact bot_le

/-- On arbitrary discrete spaces, `symStrategyOfStateMapP1b m` is optimal in `infoP1b`. -/
theorem isENNRealOptimalSymmetric_symStrategyOfStateMapP1b {T : ℕ} (m : X → U)
    (hzero : ∀ (t : Fin T) (x₀ : X₀) (x₁ x₂ : X),
      M.stageCost t.val (x₀, x₁, x₂) (m x₁, m x₂) = 0) :
    IsENNRealOptimalSymmetric M (infoP1b M) (symStrategyOfStateMapP1b (T := T) m) :=
  isENNRealOptimalSymmetric_symStrategyOfMapP1b M (fun _ _ x ↦ m x) hzero

/-- On arbitrary discrete spaces, `symStrategyOfStateMapP1c m` is optimal in `infoP1c`. -/
theorem isENNRealOptimalSymmetric_symStrategyOfStateMapP1c {T : ℕ} (m : X → U)
    (hzero : ∀ (t : Fin T) (x₀ : X₀) (x₁ x₂ : X),
      M.stageCost t.val (x₀, x₁, x₂) (m x₁, m x₂) = 0) :
    IsENNRealOptimalSymmetric M (infoP1c M) (symStrategyOfStateMapP1c (T := T) m) :=
  isENNRealOptimalSymmetric_symStrategyOfMapP1c M (fun _ _ x ↦ m x) hzero

/-- On finite state and action spaces, `symStrategyOfMapP1b f` achieves `expectedCost = 0`. -/
theorem expectedCost_symStrategyOfMapP1b_eq_zero [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ}
    (f : ℕ → X₀ → X → U)
    (hzero : ∀ (t : Fin T) (x₀ : X₀) (x₁ x₂ : X),
      M.stageCost t.val (x₀, x₁, x₂) (f t.val x₀ x₁, f t.val x₀ x₂) = 0) :
    expectedCost M (infoP1b M) (symStrategyOfMapP1b (T := T) f)
      (symStrategyOfMapP1b (T := T) f) = 0 := by
  rw [expectedCost_def]
  refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun xu _ ↦ ?_
  by_cases hne : stageStateActionPMF M (infoP1b M) (symStrategyOfMapP1b f)
      (symStrategyOfMapP1b f) t xu = 0
  · simp [hne]
  · rw [stageCost_eq_zero_of_stageStateAction_ne_zero M (infoP1b M)
      (fun _ ↦ currentLocal) (fun _ ↦ currentShared) f hzero
      (fun _ x _ _ hp ↦ by
        obtain ⟨h1, h2, h0⟩ := mem_support_rollout_infoP1b_currentLocal M _ _ _ hp
        rcases x with ⟨_, _, _⟩; simp only at h1 h2 h0; rw [h0, h1, h2]) t hne, mul_zero]

/-- On finite state and action spaces, `symStrategyOfMapP1c f` achieves `expectedCost = 0`. -/
theorem expectedCost_symStrategyOfMapP1c_eq_zero [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ}
    (f : ℕ → X₀ → X → U)
    (hzero : ∀ (t : Fin T) (x₀ : X₀) (x₁ x₂ : X),
      M.stageCost t.val (x₀, x₁, x₂) (f t.val x₀ x₁, f t.val x₀ x₂) = 0) :
    expectedCost M (infoP1c M) (symStrategyOfMapP1c (T := T) f)
      (symStrategyOfMapP1c (T := T) f) = 0 := by
  rw [expectedCost_def]
  refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun xu _ ↦ ?_
  by_cases hne : stageStateActionPMF M (infoP1c M) (symStrategyOfMapP1c f)
      (symStrategyOfMapP1c f) t xu = 0
  · simp [hne]
  · rw [stageCost_eq_zero_of_stageStateAction_ne_zero M (infoP1c M)
      (fun _ ↦ id) (fun _ ↦ currentShared) f hzero
      (fun _ x _ _ hp ↦ by
        obtain ⟨h1, h2, h0⟩ := mem_support_rollout_infoP1c_eq M _ _ _ hp
        rcases x with ⟨_, _, _⟩; simp only at h1 h2 h0; rw [h0, h1, h2]; rfl) t hne, mul_zero]

/-- On finite state and action spaces with nonnegative stage costs and a zero-cost action map `f`,
`symStrategyOfMapP1b f` is an optimal symmetric strategy under `infoP1b`. -/
theorem isOptimalSymmetric_symStrategyOfMapP1b [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ}
    (hcost_nonneg : ∀ (t : Fin T) (x : X₀ × X × X) (u : U × U), 0 ≤ M.stageCost t.val x u)
    (f : ℕ → X₀ → X → U)
    (hzero : ∀ (t : Fin T) (x₀ : X₀) (x₁ x₂ : X),
      M.stageCost t.val (x₀, x₁, x₂) (f t.val x₀ x₁, f t.val x₀ x₂) = 0) :
    IsOptimalSymmetric M (infoP1b M) (symStrategyOfMapP1b (T := T) f) :=
  (isENNRealOptimalSymmetric_iff_isOptimalSymmetric M (infoP1b M) _ hcost_nonneg).mp
    (isENNRealOptimalSymmetric_symStrategyOfMapP1b M f hzero)

/-- On finite state and action spaces with nonnegative stage costs and a zero-cost action map `f`,
`symStrategyOfMapP1c f` is an optimal symmetric strategy under `infoP1c`. -/
theorem isOptimalSymmetric_symStrategyOfMapP1c [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ}
    (hcost_nonneg : ∀ (t : Fin T) (x : X₀ × X × X) (u : U × U), 0 ≤ M.stageCost t.val x u)
    (f : ℕ → X₀ → X → U)
    (hzero : ∀ (t : Fin T) (x₀ : X₀) (x₁ x₂ : X),
      M.stageCost t.val (x₀, x₁, x₂) (f t.val x₀ x₁, f t.val x₀ x₂) = 0) :
    IsOptimalSymmetric M (infoP1c M) (symStrategyOfMapP1c (T := T) f) :=
  (isENNRealOptimalSymmetric_iff_isOptimalSymmetric M (infoP1c M) _ hcost_nonneg).mp
    (isENNRealOptimalSymmetric_symStrategyOfMapP1c M f hzero)

/-- On finite state and action spaces with nonnegative stage costs and $k_t(x, (m(x_1), m(x_2))) =
0$, `symStrategyOfStateMapP1b m` is an optimal symmetric strategy in `infoP1b`. -/
theorem isOptimalSymmetric_symStrategyOfStateMapP1b [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ}
    (hcost_nonneg : ∀ (t : Fin T) (x : X₀ × X × X) (u : U × U), 0 ≤ M.stageCost t.val x u)
    (m : X → U)
    (hzero : ∀ (t : Fin T) (x₀ : X₀) (x₁ x₂ : X),
      M.stageCost t.val (x₀, x₁, x₂) (m x₁, m x₂) = 0) :
    IsOptimalSymmetric M (infoP1b M) (symStrategyOfStateMapP1b (T := T) m) :=
  isOptimalSymmetric_symStrategyOfMapP1b M hcost_nonneg (fun _ _ x ↦ m x) hzero

/-- On finite state and action spaces with nonnegative stage costs and $k_t(x, (m(x_1), m(x_2))) =
0$, `symStrategyOfStateMapP1c m` is an optimal symmetric strategy in `infoP1c`. -/
theorem isOptimalSymmetric_symStrategyOfStateMapP1c [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ}
    (hcost_nonneg : ∀ (t : Fin T) (x : X₀ × X × X) (u : U × U), 0 ≤ M.stageCost t.val x u)
    (m : X → U)
    (hzero : ∀ (t : Fin T) (x₀ : X₀) (x₁ x₂ : X),
      M.stageCost t.val (x₀, x₁, x₂) (m x₁, m x₂) = 0) :
    IsOptimalSymmetric M (infoP1c M) (symStrategyOfStateMapP1c (T := T) m) :=
  isOptimalSymmetric_symStrategyOfMapP1c M hcost_nonneg (fun _ _ x ↦ m x) hzero

/-- Under specialized stage costs, every optimal symmetric strategy in `infoP1b` and every optimal
symmetric strategy in `infoP1c` achieve the same optimal expected cost ($0$). -/
theorem optimalExpectedCost_infoP1b_eq_infoP1c_of_specialCost
    [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ}
    (hcost_nonneg : ∀ (t : Fin T) (x : X₀ × X × X) (u : U × U), 0 ≤ M.stageCost t.val x u)
    (f : ℕ → X₀ → X → U)
    (hzero : ∀ (t : Fin T) (x₀ : X₀) (x₁ x₂ : X),
      M.stageCost t.val (x₀, x₁, x₂) (f t.val x₀ x₁, f t.val x₀ x₂) = 0)
    {g_b : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T}
    {g_c : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T}
    (hgb : IsOptimalSymmetric M (infoP1b M) g_b) (hgc : IsOptimalSymmetric M (infoP1c M) g_c) :
    expectedCost M (infoP1b M) g_b g_b = expectedCost M (infoP1c M) g_c g_c := by
  rw [hgb.expectedCost_eq (isOptimalSymmetric_symStrategyOfMapP1b M hcost_nonneg f hzero),
    expectedCost_symStrategyOfMapP1b_eq_zero M f hzero,
    hgc.expectedCost_eq (isOptimalSymmetric_symStrategyOfMapP1c M hcost_nonneg f hzero),
    expectedCost_symStrategyOfMapP1c_eq_zero M f hzero]

end SpecializedCostDP

/-! ### Integer Specialized-Cost Benchmarks -/

/-- Integer-valued specialized stage cost
$k_t(x^0, x^1, x^2, u^1, u^2) = (x^1 - u^1)^2 ((x^2 - u^2)^2 + 1) + (x^2 - u^2)^2$. -/
def paperIntSpecialCost (_t : ℕ) (x : ℤ × ℤ × ℤ) (u : ℤ × ℤ) : ℝ :=
  ((x.2.1 - u.1 : ℤ) : ℝ) ^ 2 * (((x.2.2 - u.2 : ℤ) : ℝ) ^ 2 + 1) + ((x.2.2 - u.2 : ℤ) : ℝ) ^ 2

lemma paperIntSpecialCost_def (t : ℕ) (x : ℤ × ℤ × ℤ) (u : ℤ × ℤ) :
    paperIntSpecialCost t x u =
      ((x.2.1 - u.1 : ℤ) : ℝ) ^ 2 * (((x.2.2 - u.2 : ℤ) : ℝ) ^ 2 + 1) +
        ((x.2.2 - u.2 : ℤ) : ℝ) ^ 2 := rfl

lemma paperIntSpecialCost_nonneg (t : ℕ) (x : ℤ × ℤ × ℤ) (u : ℤ × ℤ) :
    0 ≤ paperIntSpecialCost t x u :=
  add_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) zero_le_one)) (sq_nonneg _)

@[simp, grind =]
lemma paperIntSpecialCost_diag_eq_zero (t : ℕ) (x₀ x₁ x₂ : ℤ) :
    paperIntSpecialCost t (x₀, x₁, x₂) (x₁, x₂) = 0 := by
  simp [paperIntSpecialCost_def]

/-- For any integer-valued decentralized team with stage cost `paperIntSpecialCost`, the identity
state strategy $u^i_t = x^i_t$ achieves zero `ennrealExpectedCost` and `IsENNRealOptimalSymmetric`
under `infoP1b`. -/
theorem isENNRealOptimalSymmetric_paperIntSpecialCost_P1b {W₀ W : Type*}
    (M : DecentralizedTeam ℤ ℤ ℤ W₀ W) (hcost : M.stageCost = paperIntSpecialCost) {T : ℕ} :
    ennrealExpectedCost M (infoP1b M)
        (symStrategyOfStateMapP1b (T := T) id)
        (symStrategyOfStateMapP1b (T := T) id) = 0 ∧
      IsENNRealOptimalSymmetric M (infoP1b M) (symStrategyOfStateMapP1b (T := T) id) := by
  have hz : ∀ (t : Fin T) (x₀ x₁ x₂ : ℤ), M.stageCost t.val (x₀, x₁, x₂) (x₁, x₂) = 0 :=
    fun t x₀ x₁ x₂ ↦ by rw [hcost, paperIntSpecialCost_diag_eq_zero]
  exact ⟨ennrealExpectedCost_symStrategyOfMapP1b_eq_zero M _ hz,
    isENNRealOptimalSymmetric_symStrategyOfStateMapP1b M id hz⟩

/-- For any integer-valued decentralized team with stage cost `paperIntSpecialCost`, the identity
state strategy $u^i_t = x^i_t$ achieves zero `ennrealExpectedCost` and `IsENNRealOptimalSymmetric`
under `infoP1c`. -/
theorem isENNRealOptimalSymmetric_paperIntSpecialCost_P1c {W₀ W : Type*}
    (M : DecentralizedTeam ℤ ℤ ℤ W₀ W) (hcost : M.stageCost = paperIntSpecialCost) {T : ℕ} :
    ennrealExpectedCost M (infoP1c M)
        (symStrategyOfStateMapP1c (T := T) id)
        (symStrategyOfStateMapP1c (T := T) id) = 0 ∧
      IsENNRealOptimalSymmetric M (infoP1c M) (symStrategyOfStateMapP1c (T := T) id) := by
  have hz : ∀ (t : Fin T) (x₀ x₁ x₂ : ℤ), M.stageCost t.val (x₀, x₁, x₂) (x₁, x₂) = 0 :=
    fun t x₀ x₁ x₂ ↦ by rw [hcost, paperIntSpecialCost_diag_eq_zero]
  exact ⟨ennrealExpectedCost_symStrategyOfMapP1c_eq_zero M _ hz,
    isENNRealOptimalSymmetric_symStrategyOfStateMapP1c M id hz⟩

/-- Integer-valued shared-state-coupled specialized stage cost
$k_t(x, u) = (x^1 + x^0 - u^1)^2 (x^2 + x^0 - u^2)^2$ on $\mathbb{Z}^3 \times \mathbb{Z}^2$. -/
def intSpecialCost (_t : ℕ) (x : ℤ × ℤ × ℤ) (u : ℤ × ℤ) : ℝ :=
  ((x.2.1 + x.1 - u.1 : ℤ) : ℝ) ^ 2 * ((x.2.2 + x.1 - u.2 : ℤ) : ℝ) ^ 2

lemma intSpecialCost_def (t : ℕ) (x : ℤ × ℤ × ℤ) (u : ℤ × ℤ) :
    intSpecialCost t x u =
      ((x.2.1 + x.1 - u.1 : ℤ) : ℝ) ^ 2 * ((x.2.2 + x.1 - u.2 : ℤ) : ℝ) ^ 2 := rfl

lemma intSpecialCost_nonneg (t : ℕ) (x : ℤ × ℤ × ℤ) (u : ℤ × ℤ) : 0 ≤ intSpecialCost t x u :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

@[simp, grind =]
lemma intSpecialCost_diag_eq_zero (t : ℕ) (x₀ x₁ x₂ : ℤ) :
    intSpecialCost t (x₀, x₁, x₂) (x₁ + x₀, x₂ + x₀) = 0 := by
  simp [intSpecialCost_def]

/-- For any integer-valued decentralized team with stage cost `intSpecialCost`, the linear strategy
choosing $u^i_t = x^i_t + x^0_t$ achieves zero `ennrealExpectedCost` and `IsENNRealOptimalSymmetric`
under `infoP1b`. -/
theorem isENNRealOptimalSymmetric_intSpecialCost_P1b {W₀ W : Type*}
    (M : DecentralizedTeam ℤ ℤ ℤ W₀ W) (hcost : M.stageCost = intSpecialCost) {T : ℕ} :
    ennrealExpectedCost M (infoP1b M)
        (symStrategyOfMapP1b (T := T) fun _ x₀ x ↦ x + x₀)
        (symStrategyOfMapP1b (T := T) fun _ x₀ x ↦ x + x₀) = 0 ∧
      IsENNRealOptimalSymmetric M (infoP1b M)
        (symStrategyOfMapP1b (T := T) fun _ x₀ x ↦ x + x₀) := by
  have hz : ∀ (t : Fin T) (x₀ x₁ x₂ : ℤ),
      M.stageCost t.val (x₀, x₁, x₂) (x₁ + x₀, x₂ + x₀) = 0 := fun t x₀ x₁ x₂ ↦ by
    rw [hcost, intSpecialCost_diag_eq_zero]
  exact ⟨ennrealExpectedCost_symStrategyOfMapP1b_eq_zero M _ hz,
    isENNRealOptimalSymmetric_symStrategyOfMapP1b M _ hz⟩

/-- For any integer-valued decentralized team with stage cost `intSpecialCost`, the linear strategy
choosing $u^i_t = x^i_t + x^0_t$ achieves zero `ennrealExpectedCost` and `IsENNRealOptimalSymmetric`
under `infoP1c`. -/
theorem isENNRealOptimalSymmetric_intSpecialCost_P1c {W₀ W : Type*}
    (M : DecentralizedTeam ℤ ℤ ℤ W₀ W) (hcost : M.stageCost = intSpecialCost) {T : ℕ} :
    ennrealExpectedCost M (infoP1c M)
        (symStrategyOfMapP1c (T := T) fun _ x₀ x ↦ x + x₀)
        (symStrategyOfMapP1c (T := T) fun _ x₀ x ↦ x + x₀) = 0 ∧
      IsENNRealOptimalSymmetric M (infoP1c M)
        (symStrategyOfMapP1c (T := T) fun _ x₀ x ↦ x + x₀) := by
  have hz : ∀ (t : Fin T) (x₀ x₁ x₂ : ℤ),
      M.stageCost t.val (x₀, x₁, x₂) (x₁ + x₀, x₂ + x₀) = 0 := fun t x₀ x₁ x₂ ↦ by
    rw [hcost, intSpecialCost_diag_eq_zero]
  exact ⟨ennrealExpectedCost_symStrategyOfMapP1c_eq_zero M _ hz,
    isENNRealOptimalSymmetric_symStrategyOfMapP1c M _ hz⟩

end Papers.arxiv_2307_07150
