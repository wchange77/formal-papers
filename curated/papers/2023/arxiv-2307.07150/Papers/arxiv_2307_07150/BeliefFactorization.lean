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

public import Papers.arxiv_2307_07150.CoordinatorDP
public import Papers.arxiv_2307_07150.ConditionalIndependence

/-!
# Coordinator Belief Factorization

This module formalizes under standard Lean axioms the factorization of the coordinator's
conditional belief into a point mass at the current shared state and independent marginal beliefs
on each agent's private information under one-step delayed sharing (`infoP1a`), full local state
histories (`infoP1b`), and current local states (`infoP1c`).

## Main declarations

- `Papers.arxiv_2307_07150.coordMarginal₁`, `Papers.arxiv_2307_07150.coordMarginal₂`,
  `Papers.arxiv_2307_07150.factoredBeliefLocal`, `Papers.arxiv_2307_07150.factoredBeliefHist`:
  coordinator marginal private-information beliefs and factored belief constructors.
- `Papers.arxiv_2307_07150.coordBelief_infoP1a_eq_factored`,
  `Papers.arxiv_2307_07150.coordBelief_infoP1b_eq_factored`,
  `Papers.arxiv_2307_07150.coordBelief_infoP1c_eq_factored`: coordinator belief factorization
  on arbitrary discrete spaces.
- `Papers.arxiv_2307_07150.initCoordBelief_infoP1a_eq`,
  `Papers.arxiv_2307_07150.initCoordBelief_infoP1b_eq`,
  `Papers.arxiv_2307_07150.initCoordBelief_infoP1c_eq`: initial coordinator belief factorizations
  and stage-$0$ marginal evaluations.

## Source correspondence

Source files: `main.tex` and `Appendix_lemma4.tex`
(`arXiv:2307.07150v1`):

- Section III, Lemma 3, Equation (13) (`\label{lem:lemma3}`, `\eqref{eq:lemma3_eq1}`,
  `main.tex:524-532`, `Appendix_lemma4.tex:76-92`): `coordMarginal₁`, `coordMarginal₂`,
  `factoredBeliefLocal`, `factoredBeliefHist`, `coordBelief_infoP1a_eq_factored`,
  `coordBelief_infoP1a_map_triple_apply`, `coordBelief_infoP1b_eq_factored`,
  `coordBelief_infoP1b_map_triple_apply`, `coordBelief_infoP1c_eq_factored`,
  `coordBelief_infoP1c_map_triple_apply`, `initCoordBelief_infoP1a_eq`,
  `initCoordBelief_infoP1b_eq`, `initCoordBelief_infoP1c_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2307_07150

universe u v

/-! ### Private Pushforward and Factored-Belief Helpers -/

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

private lemma factoredBeliefAux_map_priv₁ {X₀ X P : Type*} (loc : P → X) (x₀ : X₀)
    (π₁ π₂ : PMF P) : (factoredBeliefAux loc x₀ π₁ π₂).map (fun xp ↦ xp.2.1) = π₁ := by
  ext p₁; rw [factoredBeliefAux, PMF.map_bind, PMF.bind_apply]
  have hconst : ∀ q₁ : P, ((π₂.map fun p₂ ↦ ((x₀, loc q₁, loc p₂), (q₁, p₂))).map fun xp ↦ xp.2.1) =
      PMF.pure q₁ := fun q₁ ↦ by rw [PMF.map_comp]; exact π₂.map_const q₁
  simp_rw [hconst, PMF.pure_apply, mul_ite, mul_one, mul_zero]
  classical
  rw [tsum_eq_single p₁]; · simp
  · intro q₁ hq₁; simp [hq₁.symm]

private lemma factoredBeliefAux_map_priv₂ {X₀ X P : Type*} (loc : P → X) (x₀ : X₀)
    (π₁ π₂ : PMF P) : (factoredBeliefAux loc x₀ π₁ π₂).map (fun xp ↦ xp.2.2) = π₂ := by
  ext p₂; rw [factoredBeliefAux, PMF.map_bind, PMF.bind_apply]
  have hid : ∀ q₁ : P, ((π₂.map fun q₂ ↦ ((x₀, loc q₁, loc q₂), (q₁, q₂))).map fun xp ↦ xp.2.2) =
      π₂ := fun _ ↦ by rw [PMF.map_comp]; exact PMF.map_id π₂
  simp_rw [hid, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private lemma factoredBeliefAux_map_shared {X₀ X P : Type*} (loc : P → X) (x₀ : X₀)
    (π₁ π₂ : PMF P) : (factoredBeliefAux loc x₀ π₁ π₂).map (fun xp ↦ xp.1.1) = PMF.pure x₀ := by
  rw [factoredBeliefAux, PMF.map_bind]
  have hconst : ∀ q₁ : P, ((π₂.map fun q₂ ↦ ((x₀, loc q₁, loc q₂), (q₁, q₂))).map fun xp ↦ xp.1.1) =
      PMF.pure x₀ := fun _ ↦ by rw [PMF.map_comp]; exact π₂.map_const x₀
  simp_rw [hconst]; exact π₁.bind_const (PMF.pure x₀)

private lemma factoredBeliefAux_map_triple_apply {X₀ X P : Type*} (loc : P → X) (x₀ : X₀)
    (π₁ π₂ : PMF P) (q : X₀ × P × P) :
    ((factoredBeliefAux loc x₀ π₁ π₂).map fun xp ↦ (xp.1.1, xp.2.1, xp.2.2)) q =
      PMF.pure x₀ q.1 * π₁ q.2.1 * π₂ q.2.2 := by
  classical
  rcases q with ⟨x₀', p₁, p₂⟩; rw [factoredBeliefAux, PMF.map_bind, PMF.bind_apply]
  by_cases hx₀ : x₀' = x₀
  · subst hx₀; rw [PMF.pure_apply, ite_eq_left (hc := rfl), one_mul, tsum_eq_single p₁]
    · congr 1; rw [PMF.map_comp]
      exact pmf_map_injective_apply π₂ (f := fun q₂ ↦ (x₀', p₁, q₂))
        (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2) p₂
    · intro q₁ hq₁; rw [PMF.map_comp, Function.comp_def, pmf_map_eq_zero_of_forall_ne _ fun _ h ↦
        hq₁ (Prod.mk.inj (Prod.mk.inj h).2).1.symm, mul_zero]
  · rw [PMF.pure_apply, ite_eq_right (hnc := hx₀), zero_mul, zero_mul]
    refine tsum_eq_zero_iff.mpr fun _ ↦ ?_
    rw [PMF.map_comp, Function.comp_def, pmf_map_eq_zero_of_forall_ne _ fun _ h ↦
      hx₀ (Prod.mk.inj h).1, mul_zero]

/-! ### Coordinator Marginal Beliefs and Factored Belief Constructors -/

section MarginalsAndFactored

variable {X₀ X U W₀ W : Type*} {Priv : ℕ → Type*} {InitComm : Type u} {Incr : ℕ → Type u} {T : ℕ}
  (M : DecentralizedTeam X₀ X U W₀ W) (I : InfoStructure X₀ X U W₀ W Priv InitComm Incr)

/-- Coordinator's marginal conditional belief $\Pi^1_t$ on agent $1$'s private information $P^1_t$
given $(C_t, \Gamma_{0:t-1}) = (c, \gamma_s)$. -/
noncomputable def coordMarginal₁ (d : CoordStrategy Priv InitComm Incr U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix InitComm Incr t) (γs : PrescHistory Priv U t) :
    PMF (Priv t) := (coordBelief M I d t ht c γs).map fun xp ↦ xp.2.1
lemma coordMarginal₁_def (d : CoordStrategy Priv InitComm Incr U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix InitComm Incr t) (γs : PrescHistory Priv U t) :
    coordMarginal₁ M I d t ht c γs = (coordBelief M I d t ht c γs).map fun xp ↦ xp.2.1 := rfl

/-- Coordinator's marginal conditional belief $\Pi^2_t$ on agent $2$'s private information $P^2_t$
given $(C_t, \Gamma_{0:t-1}) = (c, \gamma_s)$. -/
noncomputable def coordMarginal₂ (d : CoordStrategy Priv InitComm Incr U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix InitComm Incr t) (γs : PrescHistory Priv U t) :
    PMF (Priv t) := (coordBelief M I d t ht c γs).map fun xp ↦ xp.2.2
lemma coordMarginal₂_def (d : CoordStrategy Priv InitComm Incr U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix InitComm Incr t) (γs : PrescHistory Priv U t) :
    coordMarginal₂ M I d t ht c γs = (coordBelief M I d t ht c γs).map fun xp ↦ xp.2.2 := rfl

end MarginalsAndFactored

/-- Factored coordinator belief on `BeliefState X₀ X (fun _ ↦ X) t` supported on states with
$X^0_t = x_0$ and $X^i_t = P^i_t$, with independent private-state marginals $\pi_1$ and $\pi_2$. -/
noncomputable def factoredBeliefLocal {X₀ X : Type*} {t : ℕ} (x₀ : X₀) (π₁ π₂ : PMF X) :
    CoordBelief X₀ X (fun _ ↦ X) t :=
  π₁.bind fun p₁ ↦ π₂.map fun p₂ ↦ ((x₀, p₁, p₂), (p₁, p₂))
lemma factoredBeliefLocal_def {X₀ X : Type*} {t : ℕ} (x₀ : X₀) (π₁ π₂ : PMF X) :
    factoredBeliefLocal (t := t) x₀ π₁ π₂ =
      π₁.bind fun p₁ ↦ π₂.map fun p₂ ↦ ((x₀, p₁, p₂), (p₁, p₂)) := rfl
@[simp, grind =]
lemma factoredBeliefLocal_apply {X₀ X : Type*} {t : ℕ} (x₀ : X₀) (π₁ π₂ : PMF X)
    (xp : BeliefState X₀ X (fun _ ↦ X) t) :
    factoredBeliefLocal (t := t) x₀ π₁ π₂ xp =
      @ite ℝ≥0∞ (xp.1 = (x₀, xp.2.1, xp.2.2)) (Classical.propDecidable _)
        (π₁ xp.2.1 * π₂ xp.2.2) 0 := factoredBeliefAux_apply id x₀ π₁ π₂ xp
@[simp, grind =]
lemma factoredBeliefLocal_map_priv₁ {X₀ X : Type*} {t : ℕ} (x₀ : X₀) (π₁ π₂ : PMF X) :
    (factoredBeliefLocal (t := t) x₀ π₁ π₂).map (fun xp ↦ xp.2.1) = π₁ :=
  factoredBeliefAux_map_priv₁ id x₀ π₁ π₂
@[simp, grind =]
lemma factoredBeliefLocal_map_priv₂ {X₀ X : Type*} {t : ℕ} (x₀ : X₀) (π₁ π₂ : PMF X) :
    (factoredBeliefLocal (t := t) x₀ π₁ π₂).map (fun xp ↦ xp.2.2) = π₂ :=
  factoredBeliefAux_map_priv₂ id x₀ π₁ π₂
@[simp, grind =]
lemma factoredBeliefLocal_map_shared {X₀ X : Type*} {t : ℕ} (x₀ : X₀) (π₁ π₂ : PMF X) :
    (factoredBeliefLocal (t := t) x₀ π₁ π₂).map (fun xp ↦ xp.1.1) = PMF.pure x₀ :=
  factoredBeliefAux_map_shared id x₀ π₁ π₂
@[grind =]
lemma factoredBeliefLocal_map_triple_apply {X₀ X : Type*} {t : ℕ} (x₀ : X₀) (π₁ π₂ : PMF X)
    (q : X₀ × X × X) :
    ((factoredBeliefLocal (t := t) x₀ π₁ π₂).map fun xp ↦ (xp.1.1, xp.2.1, xp.2.2)) q =
      PMF.pure x₀ q.1 * π₁ q.2.1 * π₂ q.2.2 :=
  factoredBeliefAux_map_triple_apply id x₀ π₁ π₂ q

/-- Factored coordinator belief on `BeliefState X₀ X (LocalHistory X) t` supported on states with
$X^0_t = x_0$ and $X^i_t = \mathrm{currentLocal}(P^i_t)$, with independent local-history marginals
$\pi_1$ and $\pi_2$. -/
noncomputable def factoredBeliefHist {X₀ X : Type*} {t : ℕ} (x₀ : X₀)
    (π₁ π₂ : PMF (LocalHistory X t)) : CoordBelief X₀ X (LocalHistory X) t :=
  π₁.bind fun p₁ ↦ π₂.map fun p₂ ↦ ((x₀, currentLocal p₁, currentLocal p₂), (p₁, p₂))
lemma factoredBeliefHist_def {X₀ X : Type*} {t : ℕ} (x₀ : X₀) (π₁ π₂ : PMF (LocalHistory X t)) :
    factoredBeliefHist x₀ π₁ π₂ =
      π₁.bind fun p₁ ↦ π₂.map fun p₂ ↦ ((x₀, currentLocal p₁, currentLocal p₂), (p₁, p₂)) := rfl
@[simp, grind =]
lemma factoredBeliefHist_apply {X₀ X : Type*} {t : ℕ} (x₀ : X₀)
    (π₁ π₂ : PMF (LocalHistory X t)) (xp : BeliefState X₀ X (LocalHistory X) t) :
    factoredBeliefHist x₀ π₁ π₂ xp =
      @ite ℝ≥0∞ (xp.1 = (x₀, currentLocal xp.2.1, currentLocal xp.2.2))
        (Classical.propDecidable _) (π₁ xp.2.1 * π₂ xp.2.2) 0 :=
  factoredBeliefAux_apply currentLocal x₀ π₁ π₂ xp
@[simp, grind =]
lemma factoredBeliefHist_map_priv₁ {X₀ X : Type*} {t : ℕ} (x₀ : X₀)
    (π₁ π₂ : PMF (LocalHistory X t)) :
    (factoredBeliefHist x₀ π₁ π₂).map (fun xp ↦ xp.2.1) = π₁ :=
  factoredBeliefAux_map_priv₁ currentLocal x₀ π₁ π₂
@[simp, grind =]
lemma factoredBeliefHist_map_priv₂ {X₀ X : Type*} {t : ℕ} (x₀ : X₀)
    (π₁ π₂ : PMF (LocalHistory X t)) :
    (factoredBeliefHist x₀ π₁ π₂).map (fun xp ↦ xp.2.2) = π₂ :=
  factoredBeliefAux_map_priv₂ currentLocal x₀ π₁ π₂
@[simp, grind =]
lemma factoredBeliefHist_map_shared {X₀ X : Type*} {t : ℕ} (x₀ : X₀)
    (π₁ π₂ : PMF (LocalHistory X t)) :
    (factoredBeliefHist x₀ π₁ π₂).map (fun xp ↦ xp.1.1) = PMF.pure x₀ :=
  factoredBeliefAux_map_shared currentLocal x₀ π₁ π₂
@[grind =]
lemma factoredBeliefHist_map_triple_apply {X₀ X : Type*} {t : ℕ} (x₀ : X₀)
    (π₁ π₂ : PMF (LocalHistory X t)) (q : X₀ × LocalHistory X t × LocalHistory X t) :
    ((factoredBeliefHist x₀ π₁ π₂).map fun xp ↦ (xp.1.1, xp.2.1, xp.2.2)) q =
      PMF.pure x₀ q.1 * π₁ q.2.1 * π₂ q.2.2 :=
  factoredBeliefAux_map_triple_apply currentLocal x₀ π₁ π₂ q

private lemma stepExpectedCost_factoredBeliefAux {X₀ X U W₀ W : Type*} {Priv : ℕ → Type*}
    [Fintype X₀] [Fintype X] [Fintype U] {t : ℕ} [Fintype (Priv t)]
    (M : DecentralizedTeam X₀ X U W₀ W) (loc : Priv t → X) (x₀ : X₀)
    (π₁ π₂ : PMF (Priv t)) (γ : Prescription Priv U t) :
    stepExpectedCost M t (factoredBeliefAux loc x₀ π₁ π₂) γ =
      ∑ p₁ : Priv t, (π₁ p₁).toReal * ∑ p₂ : Priv t, (π₂ p₂).toReal *
        ∑ u₁ : U, (γ p₁ u₁).toReal * ∑ u₂ : U, (γ p₂ u₂).toReal *
          M.stageCost t (x₀, loc p₁, loc p₂) (u₁, u₂) := by
  classical
  rw [stepExpectedCost_eq_sum_beliefState, Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ p : Priv t × Priv t,
      (∑ x : X₀ × X × X, (factoredBeliefAux loc x₀ π₁ π₂ (x, p)).toReal *
        ∑ u₁ : U, (γ p.1 u₁).toReal * ∑ u₂ : U, (γ p.2 u₂).toReal * M.stageCost t x (u₁, u₂)) =
      (π₁ p.1).toReal * (π₂ p.2).toReal *
        ∑ u₁ : U, (γ p.1 u₁).toReal * ∑ u₂ : U, (γ p.2 u₂).toReal *
          M.stageCost t (x₀, loc p.1, loc p.2) (u₁, u₂) := fun ⟨p₁, p₂⟩ ↦ by
    rw [Finset.sum_eq_single (x₀, loc p₁, loc p₂)]
    · rw [factoredBeliefAux_apply, ite_eq_left (hc := rfl), ENNReal.toReal_mul]
    · intro x _ hx; rw [factoredBeliefAux_apply, ite_eq_right (hnc := hx)]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum]

/-- Stage expected cost under a local-state factored belief `factoredBeliefLocal`. -/
theorem stepExpectedCost_factoredBeliefLocal {X₀ X U W₀ W : Type*}
    [Fintype X₀] [Fintype X] [Fintype U] {t : ℕ}
    (M : DecentralizedTeam X₀ X U W₀ W) (x₀ : X₀) (π₁ π₂ : PMF X)
    (γ : Prescription (fun _ ↦ X) U t) :
    stepExpectedCost M t (factoredBeliefLocal x₀ π₁ π₂) γ =
      ∑ p₁ : X, (π₁ p₁).toReal * ∑ p₂ : X, (π₂ p₂).toReal *
        ∑ u₁ : U, (γ p₁ u₁).toReal * ∑ u₂ : U, (γ p₂ u₂).toReal *
          M.stageCost t (x₀, p₁, p₂) (u₁, u₂) :=
  stepExpectedCost_factoredBeliefAux (Priv := fun _ ↦ X) M id x₀ π₁ π₂ γ

/-- Stage expected cost under a local-history factored belief `factoredBeliefHist`. -/
theorem stepExpectedCost_factoredBeliefHist {X₀ X U W₀ W : Type*}
    [Fintype X₀] [Fintype X] [Fintype U] {t : ℕ}
    (M : DecentralizedTeam X₀ X U W₀ W) (x₀ : X₀) (π₁ π₂ : PMF (LocalHistory X t))
    (γ : Prescription (LocalHistory X) U t) :
    stepExpectedCost M t (factoredBeliefHist x₀ π₁ π₂) γ =
      ∑ p₁ : LocalHistory X t, (π₁ p₁).toReal * ∑ p₂ : LocalHistory X t, (π₂ p₂).toReal *
        ∑ u₁ : U, (γ p₁ u₁).toReal * ∑ u₂ : U, (γ p₂ u₂).toReal *
          M.stageCost t (x₀, currentLocal p₁, currentLocal p₂) (u₁, u₂) :=
  stepExpectedCost_factoredBeliefAux M currentLocal x₀ π₁ π₂ γ

/-! ### Coordinator Belief Factorization for `infoP1a`, `infoP1b`, and `infoP1c` -/

private lemma coordCommPMF_eq_commPMF_symOfCoord {X₀ X U W₀ W : Type*} {Priv : ℕ → Type*}
    {InitComm : Type u} {Incr : ℕ → Type u} {T : ℕ}
    (M : DecentralizedTeam X₀ X U W₀ W) (I : InfoStructure X₀ X U W₀ W Priv InitComm Incr)
    (d : CoordStrategy Priv InitComm Incr U T) (t : ℕ) (ht : t ≤ T) :
    coordCommPMF M I d t ht = commPMF M I (symOfCoord d) (symOfCoord d) t ht := by
  rw [coordCommPMF_def, commPMF_def, ← coordRollout_map_forget_presc M I d t ht, PMF.map_comp]
  rfl

private lemma commPMF_symOfCoord_ne_zero {X₀ X U W₀ W : Type*} {Priv : ℕ → Type*}
    {InitComm : Type u} {Incr : ℕ → Type u} {T t : ℕ}
    (M : DecentralizedTeam X₀ X U W₀ W) (I : InfoStructure X₀ X U W₀ W Priv InitComm Incr)
    (d : CoordStrategy Priv InitComm Incr U T) (ht : t ≤ T)
    {c : HistoryPrefix InitComm Incr t} {γs : PrescHistory Priv U t}
    (hsupp : (c, γs) ∈ (coordObsPMF M I d t ht).support) :
    commPMF M I (symOfCoord d) (symOfCoord d) t ht c ≠ 0 := by
  have hγs : γs = reconstructPrescHistory d t ht c :=
    mem_support_coordObsPMF_prescHistory_eq M I d ht hsupp
  rw [← coordCommPMF_eq_commPMF_symOfCoord, ← coordObsPMF_apply_reconstructPrescHistory, ← hγs]
  exact (PMF.mem_support_iff _ _).mp hsupp

private lemma coordRollout_apply_reconstruct_eq_rollout {X₀ X U W₀ W : Type*} {Priv : ℕ → Type*}
    {InitComm : Type u} {Incr : ℕ → Type u} {T : ℕ}
    (M : DecentralizedTeam X₀ X U W₀ W) (I : InfoStructure X₀ X U W₀ W Priv InitComm Incr)
    (d : CoordStrategy Priv InitComm Incr U T) (t : ℕ) (ht : t ≤ T)
    (x : X₀ × X × X) (p : Priv t × Priv t) (c : HistoryPrefix InitComm Incr t) :
    coordRollout M I d t ht (x, p, c, reconstructPrescHistory d t ht c) =
      rollout M I (symOfCoord d) (symOfCoord d) t ht (x, p, c) := by
  rw [coordRollout_eq_rollout_symOfCoord_map M I d t ht]
  exact pmf_map_injective_apply (rollout M I (symOfCoord d) (symOfCoord d) t ht)
    (f := fun q ↦ (q.1, q.2.1, q.2.2, reconstructPrescHistory d t ht q.2.2))
    (fun q₁ q₂ h ↦ by
      rcases q₁ with ⟨_, _, _⟩; rcases q₂ with ⟨_, _, _⟩
      simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.1, h.2.2.1⟩) (x, p, c)

private lemma coordBelief_eq_factoredBeliefAux_of_condIndep {X₀ X U W₀ W : Type*}
    {Priv : ℕ → Type*} {InitComm : Type u} {Incr : ℕ → Type u} {T t : ℕ}
    (M : DecentralizedTeam X₀ X U W₀ W) (I : InfoStructure X₀ X U W₀ W Priv InitComm Incr)
    (loc : Priv t → X) (sh : HistoryPrefix InitComm Incr t → X₀)
    (d : CoordStrategy Priv InitComm Incr U T) (ht : t ≤ T)
    {c : HistoryPrefix InitComm Incr t} {γs : PrescHistory Priv U t}
    (hsupp : (c, γs) ∈ (coordObsPMF M I d t ht).support)
    (hstate : ∀ x p, (x, p, c) ∈ (rollout M I (symOfCoord d) (symOfCoord d) t ht).support →
      x = (sh c, loc p.1, loc p.2))
    (hindep : ∀ p₁ p₂, condJointPrivPMF M I (symOfCoord d) (symOfCoord d) t ht c (p₁, p₂) =
      condPriv1PMF M I (symOfCoord d) (symOfCoord d) t ht c p₁ *
        condPriv2PMF M I (symOfCoord d) (symOfCoord d) t ht c p₂) :
    coordBelief M I d t ht c γs =
      factoredBeliefAux loc (sh c)
        (coordMarginal₁ M I d t ht c γs) (coordMarginal₂ M I d t ht c γs) := by
  classical
  have hγs : γs = reconstructPrescHistory d t ht c :=
    mem_support_coordObsPMF_prescHistory_eq M I d ht hsupp
  have hobs_ne : coordObsPMF M I d t ht (c, γs) ≠ 0 := (PMF.mem_support_iff _ _).mp hsupp
  have hc_ne := commPMF_symOfCoord_ne_zero M I d ht hsupp
  have hbel : coordBelief M I d t ht c γs = factoredBeliefAux loc (sh c)
      (condPriv1PMF M I (symOfCoord d) (symOfCoord d) t ht c)
      (condPriv2PMF M I (symOfCoord d) (symOfCoord d) t ht c) := by
    ext ⟨x, p₁, p₂⟩
    rw [coordBelief_apply_of_ne_zero M I d t ht hobs_ne, factoredBeliefAux_apply]; subst hγs
    rw [coordRollout_apply_reconstruct_eq_rollout, coordObsPMF_apply_reconstructPrescHistory,
      coordCommPMF_eq_commPMF_symOfCoord]
    by_cases hx : x = (sh c, loc p₁, loc p₂)
    · subst hx; rw [ite_eq_left (hc := rfl), ← hindep,
        condJointPrivPMF_apply_of_ne_zero M I _ _ t ht c hc_ne]
      congr 1; symm; refine tsum_eq_single (sh c, loc p₁, loc p₂) fun x' hx' ↦ ?_
      by_contra hne; exact hx' (hstate x' (p₁, p₂) ((PMF.mem_support_iff _ _).mpr hne))
    · rw [ite_eq_right (hnc := hx)]
      have hr0 : rollout M I (symOfCoord d) (symOfCoord d) t ht (x, (p₁, p₂), c) = 0 := by
        by_contra hne; exact hx (hstate x (p₁, p₂) ((PMF.mem_support_iff _ _).mpr hne))
      rw [hr0, zero_mul]
  rw [coordMarginal₁_def, coordMarginal₂_def, hbel, factoredBeliefAux_map_priv₁,
    factoredBeliefAux_map_priv₂]

private lemma initCommPMF_eq_initShared {X₀ : Type u} {X U W₀ W : Type*} {Priv : ℕ → Type*}
    {Incr : ℕ → Type u} (M : DecentralizedTeam X₀ X U W₀ W)
    (I : InfoStructure X₀ X U W₀ W Priv X₀ Incr) (hcomm : ∀ x, I.initComm x = x.1) :
    initCommPMF M I = M.initShared := by
  have hfn : I.initComm = Prod.fst := funext hcomm
  rw [initCommPMF_def, hfn, DecentralizedTeam.initStatePMF_def, PMF.map_bind]
  have hconst : ∀ x₀ : X₀,
      ((M.initLocal.bind fun x₁ ↦ M.initLocal.map fun x₂ ↦ (x₀, x₁, x₂)).map Prod.fst) =
        PMF.pure x₀ := fun x₀ ↦ by
    rw [PMF.map_bind]
    have h2 : ∀ x₁ : X, ((M.initLocal.map fun x₂ ↦ (x₀, x₁, x₂)).map Prod.fst) = PMF.pure x₀ :=
      fun _ ↦ by rw [PMF.map_comp]; exact M.initLocal.map_const x₀
    simp_rw [h2]; exact M.initLocal.bind_const (PMF.pure x₀)
  simp_rw [hconst, PMF.bind_pure]

private lemma initCoordBelief_eq_factoredAux {X₀ : Type u} {X U W₀ W : Type*}
    {Priv : ℕ → Type*} {Incr : ℕ → Type u}
    (M : DecentralizedTeam X₀ X U W₀ W) (I : InfoStructure X₀ X U W₀ W Priv X₀ Incr)
    (e : Priv 0 ≃ X) (hcomm : ∀ x, I.initComm x = x.1)
    (hp₁ : ∀ x, I.initPriv₁ x = e.symm x.2.1) (hp₂ : ∀ x, I.initPriv₂ x = e.symm x.2.2)
    {c₀ : X₀} (hc₀ : c₀ ∈ M.initShared.support) :
    initCoordBelief M I c₀ =
      factoredBeliefAux e c₀ (M.initLocal.map e.symm) (M.initLocal.map e.symm) := by
  classical
  have hcomm_eq := initCommPMF_eq_initShared M I hcomm
  have hc_ne : initCommPMF M I c₀ ≠ 0 := hcomm_eq ▸ (PMF.mem_support_iff _ _).mp hc₀
  ext ⟨x, p₁, p₂⟩
  rw [initCoordBelief_apply_of_ne_zero M I hc_ne, hcomm_eq, factoredBeliefAux_apply]
  by_cases hx : x = (c₀, e p₁, e p₂)
  · subst hx; rw [ite_eq_left (hc := rfl), initBeliefCommPMF_def]
    have hinj : (M.initStatePMF.map fun y ↦ ((y, (I.initPriv₁ y, I.initPriv₂ y)), I.initComm y))
        (((c₀, e p₁, e p₂), (p₁, p₂)), c₀) = M.initStatePMF (c₀, e p₁, e p₂) := by
      rw [PMF.map_apply, tsum_eq_single (c₀, e p₁, e p₂)]
      · simp [hcomm, hp₁, hp₂]
      · intro y hy; simp [hy.symm]
    have hm₁ : (M.initLocal.map e.symm) p₁ = M.initLocal (e p₁) := by
      simpa using pmf_map_injective_apply M.initLocal e.symm.injective (e p₁)
    have hm₂ : (M.initLocal.map e.symm) p₂ = M.initLocal (e p₂) := by
      simpa using pmf_map_injective_apply M.initLocal e.symm.injective (e p₂)
    rw [hinj, DecentralizedTeam.initStatePMF_apply, hm₁, hm₂]
    calc (M.initShared c₀ * M.initLocal (e p₁) * M.initLocal (e p₂)) * (M.initShared c₀)⁻¹
        = (M.initShared c₀ * (M.initShared c₀)⁻¹) *
            (M.initLocal (e p₁) * M.initLocal (e p₂)) := by ac_rfl
      _ = M.initLocal (e p₁) * M.initLocal (e p₂) := by
          rw [ENNReal.mul_inv_cancel ((PMF.mem_support_iff _ _).mp hc₀)
            (M.initShared.apply_ne_top c₀), one_mul]
  · rw [ite_eq_right (hnc := hx), initBeliefCommPMF_def,
      pmf_map_eq_zero_of_forall_ne _ fun ⟨_, _, _⟩ h ↦ by
        simp only [hcomm, hp₁, hp₂, Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl, hp₁', hp₂'⟩, rfl⟩; exact hx (by rw [hp₁', hp₂']; simp), zero_mul]

section FactorizationP1a

variable {X₀ X U : Type u} {W₀ W : Type*} (M : DecentralizedTeam X₀ X U W₀ W)

/-- Coordinator belief factorization under one-step delayed sharing (`infoP1a`): on every reachable
coordinator observation `(c, γs)`, `coordBelief` factors into `currentShared c` and the two marginal
private-state beliefs `coordMarginal₁` and `coordMarginal₂`. -/
theorem coordBelief_infoP1a_eq_factored {T : ℕ}
    (d : CoordStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) U T) {t : ℕ} (ht : t ≤ T)
    {c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) t} {γs : PrescHistory (fun _ ↦ X) U t}
    (hsupp : (c, γs) ∈ (coordObsPMF M (infoP1a M) d t ht).support) :
    coordBelief M (infoP1a M) d t ht c γs =
      factoredBeliefLocal (currentShared c)
        (coordMarginal₁ M (infoP1a M) d t ht c γs) (coordMarginal₂ M (infoP1a M) d t ht c γs) :=
  coordBelief_eq_factoredBeliefAux_of_condIndep M (infoP1a M) id currentShared d ht hsupp
    (fun x _ hp ↦ by
      obtain ⟨h1, h2, h0⟩ := mem_support_rollout_infoP1a_eq M _ _ ht hp
      rcases x with ⟨_, _, _⟩; simp only at h1 h2 h0; rw [h0, h1, h2]; rfl)
    (condJointPrivPMF_infoP1a_apply M _ _ t ht c
      (commPMF_symOfCoord_ne_zero M (infoP1a M) d ht hsupp))

/-- Pointwise factorization of `(X^0_t, P^1_t, P^2_t)` under `coordBelief` in `infoP1a`. -/
theorem coordBelief_infoP1a_map_triple_apply {T : ℕ}
    (d : CoordStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) U T) {t : ℕ} (ht : t ≤ T)
    {c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) t} {γs : PrescHistory (fun _ ↦ X) U t}
    (hsupp : (c, γs) ∈ (coordObsPMF M (infoP1a M) d t ht).support) (x₀ : X₀) (p₁ p₂ : X) :
    ((coordBelief M (infoP1a M) d t ht c γs).map fun xp ↦ (xp.1.1, xp.2.1, xp.2.2))
        (x₀, p₁, p₂) =
      PMF.pure (currentShared c) x₀ * coordMarginal₁ M (infoP1a M) d t ht c γs p₁ *
        coordMarginal₂ M (infoP1a M) d t ht c γs p₂ := by
  rw [coordBelief_infoP1a_eq_factored M d ht hsupp, factoredBeliefLocal_map_triple_apply]

@[simp, grind =]
lemma initCommPMF_infoP1a : initCommPMF M (infoP1a M) = M.initShared :=
  initCommPMF_eq_initShared M (infoP1a M) fun _ ↦ rfl

/-- Initial coordinator belief factorization at $t = 0$ under `infoP1a`. -/
theorem initCoordBelief_infoP1a_eq {c₀ : X₀} (hc₀ : c₀ ∈ M.initShared.support) :
    initCoordBelief M (infoP1a M) c₀ = factoredBeliefLocal (t := 0) c₀ M.initLocal M.initLocal := by
  simpa [factoredBeliefAux, factoredBeliefLocal_def, PMF.map_id] using
    initCoordBelief_eq_factoredAux M (infoP1a M) (Equiv.refl X)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hc₀

/-- At $t = 0$ under `infoP1a`, agent $1$'s coordinator marginal belief equals `M.initLocal`. -/
theorem coordMarginal₁_infoP1a_zero {T : ℕ}
    (d : CoordStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) U T) (h0 : 0 ≤ T)
    {c₀ : X₀} {u : PrescHistory (fun _ ↦ X) U 0}
    (hsupp : (c₀, u) ∈ (coordObsPMF M (infoP1a M) d 0 h0).support) :
    coordMarginal₁ M (infoP1a M) d 0 h0 c₀ u = M.initLocal := by
  rw [PMF.mem_support_iff, coordObsPMF_zero_apply, initCommPMF_infoP1a, ← PMF.mem_support_iff]
    at hsupp
  rw [coordMarginal₁_def, coordBelief_zero, initCoordBelief_infoP1a_eq M hsupp,
    factoredBeliefLocal_map_priv₁]

/-- At $t = 0$ under `infoP1a`, agent $2$'s coordinator marginal belief equals `M.initLocal`. -/
theorem coordMarginal₂_infoP1a_zero {T : ℕ}
    (d : CoordStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) U T) (h0 : 0 ≤ T)
    {c₀ : X₀} {u : PrescHistory (fun _ ↦ X) U 0}
    (hsupp : (c₀, u) ∈ (coordObsPMF M (infoP1a M) d 0 h0).support) :
    coordMarginal₂ M (infoP1a M) d 0 h0 c₀ u = M.initLocal := by
  rw [PMF.mem_support_iff, coordObsPMF_zero_apply, initCommPMF_infoP1a, ← PMF.mem_support_iff]
    at hsupp
  rw [coordMarginal₂_def, coordBelief_zero, initCoordBelief_infoP1a_eq M hsupp,
    factoredBeliefLocal_map_priv₂]

end FactorizationP1a

section FactorizationP1bP1c

variable {X₀ U : Type u} {X W₀ W : Type*} (M : DecentralizedTeam X₀ X U W₀ W)

/-- Coordinator belief factorization under full local state history (`infoP1b`): on every reachable
coordinator observation `(c, γs)`, `coordBelief` factors into `currentShared c` and the two marginal
local-history beliefs `coordMarginal₁` and `coordMarginal₂`. -/
theorem coordBelief_infoP1b_eq_factored {T : ℕ}
    (d : CoordStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T) {t : ℕ} (ht : t ≤ T)
    {c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t} {γs : PrescHistory (LocalHistory X) U t}
    (hsupp : (c, γs) ∈ (coordObsPMF M (infoP1b M) d t ht).support) :
    coordBelief M (infoP1b M) d t ht c γs =
      factoredBeliefHist (currentShared c)
        (coordMarginal₁ M (infoP1b M) d t ht c γs) (coordMarginal₂ M (infoP1b M) d t ht c γs) :=
  coordBelief_eq_factoredBeliefAux_of_condIndep M (infoP1b M) currentLocal currentShared d ht hsupp
    (fun x _ hp ↦ by
      obtain ⟨h1, h2, h0⟩ := mem_support_rollout_infoP1b_currentLocal M _ _ ht hp
      rcases x with ⟨_, _, _⟩; simp only at h1 h2 h0; rw [h0, h1, h2])
    (condJointPrivPMF_infoP1b_apply M _ _ t ht c
      (commPMF_symOfCoord_ne_zero M (infoP1b M) d ht hsupp))

/-- Pointwise factorization of `(X^0_t, P^1_t, P^2_t)` under `coordBelief` in `infoP1b`. -/
theorem coordBelief_infoP1b_map_triple_apply {T : ℕ}
    (d : CoordStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T) {t : ℕ} (ht : t ≤ T)
    {c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t} {γs : PrescHistory (LocalHistory X) U t}
    (hsupp : (c, γs) ∈ (coordObsPMF M (infoP1b M) d t ht).support)
    (x₀ : X₀) (p₁ p₂ : LocalHistory X t) :
    ((coordBelief M (infoP1b M) d t ht c γs).map fun xp ↦ (xp.1.1, xp.2.1, xp.2.2))
        (x₀, p₁, p₂) =
      PMF.pure (currentShared c) x₀ * coordMarginal₁ M (infoP1b M) d t ht c γs p₁ *
        coordMarginal₂ M (infoP1b M) d t ht c γs p₂ := by
  rw [coordBelief_infoP1b_eq_factored M d ht hsupp, factoredBeliefHist_map_triple_apply]

/-- Coordinator belief factorization under current local state sharing (`infoP1c`): on every
reachable coordinator observation `(c, γs)`, `coordBelief` factors into `currentShared c` and the
two marginal local-state beliefs `coordMarginal₁` and `coordMarginal₂`. -/
theorem coordBelief_infoP1c_eq_factored {T : ℕ}
    (d : CoordStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) {t : ℕ} (ht : t ≤ T)
    {c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t} {γs : PrescHistory (fun _ ↦ X) U t}
    (hsupp : (c, γs) ∈ (coordObsPMF M (infoP1c M) d t ht).support) :
    coordBelief M (infoP1c M) d t ht c γs =
      factoredBeliefLocal (currentShared c)
        (coordMarginal₁ M (infoP1c M) d t ht c γs) (coordMarginal₂ M (infoP1c M) d t ht c γs) :=
  coordBelief_eq_factoredBeliefAux_of_condIndep M (infoP1c M) id currentShared d ht hsupp
    (fun x _ hp ↦ by
      obtain ⟨h1, h2, h0⟩ := mem_support_rollout_infoP1c_eq M _ _ ht hp
      rcases x with ⟨_, _, _⟩; simp only at h1 h2 h0; rw [h0, h1, h2]; rfl)
    (condJointPrivPMF_infoP1c_apply M _ _ t ht c
      (commPMF_symOfCoord_ne_zero M (infoP1c M) d ht hsupp))

/-- Pointwise factorization of `(X^0_t, P^1_t, P^2_t)` under `coordBelief` in `infoP1c`. -/
theorem coordBelief_infoP1c_map_triple_apply {T : ℕ}
    (d : CoordStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) {t : ℕ} (ht : t ≤ T)
    {c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t} {γs : PrescHistory (fun _ ↦ X) U t}
    (hsupp : (c, γs) ∈ (coordObsPMF M (infoP1c M) d t ht).support) (x₀ : X₀) (p₁ p₂ : X) :
    ((coordBelief M (infoP1c M) d t ht c γs).map fun xp ↦ (xp.1.1, xp.2.1, xp.2.2))
        (x₀, p₁, p₂) =
      PMF.pure (currentShared c) x₀ * coordMarginal₁ M (infoP1c M) d t ht c γs p₁ *
        coordMarginal₂ M (infoP1c M) d t ht c γs p₂ := by
  rw [coordBelief_infoP1c_eq_factored M d ht hsupp, factoredBeliefLocal_map_triple_apply]

@[simp, grind =]
lemma initCommPMF_infoP1b : initCommPMF M (infoP1b M) = M.initShared :=
  initCommPMF_eq_initShared M (infoP1b M) fun _ ↦ rfl
@[simp, grind =]
lemma initCommPMF_infoP1c : initCommPMF M (infoP1c M) = M.initShared :=
  initCommPMF_eq_initShared M (infoP1c M) fun _ ↦ rfl

/-- Initial coordinator belief factorization at $t = 0$ under `infoP1b`. -/
theorem initCoordBelief_infoP1b_eq {c₀ : X₀} (hc₀ : c₀ ∈ M.initShared.support) :
    initCoordBelief M (infoP1b M) c₀ = factoredBeliefHist (t := 0) c₀ M.initLocal M.initLocal := by
  simpa [factoredBeliefAux, factoredBeliefHist_def, PMF.map_id] using
    initCoordBelief_eq_factoredAux M (infoP1b M) (Equiv.refl X)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hc₀

/-- Initial coordinator belief factorization at $t = 0$ under `infoP1c`. -/
theorem initCoordBelief_infoP1c_eq {c₀ : X₀} (hc₀ : c₀ ∈ M.initShared.support) :
    initCoordBelief M (infoP1c M) c₀ = factoredBeliefLocal (t := 0) c₀ M.initLocal M.initLocal := by
  simpa [factoredBeliefAux, factoredBeliefLocal_def, PMF.map_id] using
    initCoordBelief_eq_factoredAux M (infoP1c M) (Equiv.refl X)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hc₀

/-- At $t = 0$ under `infoP1b`, agent $1$'s coordinator marginal belief equals `M.initLocal`. -/
theorem coordMarginal₁_infoP1b_zero {T : ℕ}
    (d : CoordStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T) (h0 : 0 ≤ T)
    {c₀ : X₀} {u : PrescHistory (LocalHistory X) U 0}
    (hsupp : (c₀, u) ∈ (coordObsPMF M (infoP1b M) d 0 h0).support) :
    coordMarginal₁ M (infoP1b M) d 0 h0 c₀ u = M.initLocal := by
  rw [PMF.mem_support_iff, coordObsPMF_zero_apply, initCommPMF_infoP1b, ← PMF.mem_support_iff]
    at hsupp
  rw [coordMarginal₁_def, coordBelief_zero, initCoordBelief_infoP1b_eq M hsupp,
    factoredBeliefHist_map_priv₁]

/-- At $t = 0$ under `infoP1b`, agent $2$'s coordinator marginal belief equals `M.initLocal`. -/
theorem coordMarginal₂_infoP1b_zero {T : ℕ}
    (d : CoordStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T) (h0 : 0 ≤ T)
    {c₀ : X₀} {u : PrescHistory (LocalHistory X) U 0}
    (hsupp : (c₀, u) ∈ (coordObsPMF M (infoP1b M) d 0 h0).support) :
    coordMarginal₂ M (infoP1b M) d 0 h0 c₀ u = M.initLocal := by
  rw [PMF.mem_support_iff, coordObsPMF_zero_apply, initCommPMF_infoP1b, ← PMF.mem_support_iff]
    at hsupp
  rw [coordMarginal₂_def, coordBelief_zero, initCoordBelief_infoP1b_eq M hsupp,
    factoredBeliefHist_map_priv₂]

/-- At $t = 0$ under `infoP1c`, agent $1$'s coordinator marginal belief equals `M.initLocal`. -/
theorem coordMarginal₁_infoP1c_zero {T : ℕ}
    (d : CoordStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) (h0 : 0 ≤ T)
    {c₀ : X₀} {u : PrescHistory (fun _ ↦ X) U 0}
    (hsupp : (c₀, u) ∈ (coordObsPMF M (infoP1c M) d 0 h0).support) :
    coordMarginal₁ M (infoP1c M) d 0 h0 c₀ u = M.initLocal := by
  rw [PMF.mem_support_iff, coordObsPMF_zero_apply, initCommPMF_infoP1c, ← PMF.mem_support_iff]
    at hsupp
  rw [coordMarginal₁_def, coordBelief_zero, initCoordBelief_infoP1c_eq M hsupp,
    factoredBeliefLocal_map_priv₁]

/-- At $t = 0$ under `infoP1c`, agent $2$'s coordinator marginal belief equals `M.initLocal`. -/
theorem coordMarginal₂_infoP1c_zero {T : ℕ}
    (d : CoordStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) (h0 : 0 ≤ T)
    {c₀ : X₀} {u : PrescHistory (fun _ ↦ X) U 0}
    (hsupp : (c₀, u) ∈ (coordObsPMF M (infoP1c M) d 0 h0).support) :
    coordMarginal₂ M (infoP1c M) d 0 h0 c₀ u = M.initLocal := by
  rw [PMF.mem_support_iff, coordObsPMF_zero_apply, initCommPMF_infoP1c, ← PMF.mem_support_iff]
    at hsupp
  rw [coordMarginal₂_def, coordBelief_zero, initCoordBelief_infoP1c_eq M hsupp,
    factoredBeliefLocal_map_priv₂]

end FactorizationP1bP1c

end Papers.arxiv_2307_07150
