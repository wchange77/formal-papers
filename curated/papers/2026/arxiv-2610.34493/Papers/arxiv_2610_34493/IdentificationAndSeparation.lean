module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouya Ahadi, Kamran Paynabar, "Certifying
   Distributionally Robust Decisions from Projection Observations", arXiv:2610.34493 (v1),
   https://arxiv.org/abs/2610.34493v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2610_34493.AmbiguityAndDecisions
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Identification Fibers, Decision Separation, and Contrast Sufficiency

Formalization of Section 4.1 of Ahadi and Paynabar,
*Certifying Distributionally Robust Decisions from Projection Observations*
(`arXiv:2610.34493v1`, <https://arxiv.org/abs/2610.34493v1>):

1. **Population observation map and fiber**:
   `obsMap`, `fiber`, `mem_fiber_iff_queryLaw`, `self_mem_fiber`, and `convex_fiber`.
2. **Margins, separation, sufficiency, and runtime certificate**:
   `worstCaseContrast`, `decisionMargin`, `IsStrictlyDecisionSeparating`,
   `optimalDecisions_eq_singleton_of_mem_fiber`, `IsContrastValueSufficient`,
   `isStrictlyDecisionSeparating_of_contrastValueSufficient`, `contrastValueSufficient_of_span`,
   `runtimeCertificate`, and `optimalDecisions_eq_singleton_of_runtimeCertificate`.

## Main declarations

- `Papers.arxiv_2610_34493.obsMap`, `Papers.arxiv_2610_34493.fiber`,
  `Papers.arxiv_2610_34493.mem_fiber_iff_queryLaw`,
  `Papers.arxiv_2610_34493.convex_fiber`.
- `Papers.arxiv_2610_34493.worstCaseContrast`,
  `Papers.arxiv_2610_34493.decisionMargin`,
  `Papers.arxiv_2610_34493.IsStrictlyDecisionSeparating`,
  `Papers.arxiv_2610_34493.optimalDecisions_eq_singleton_of_mem_fiber`,
  `Papers.arxiv_2610_34493.IsContrastValueSufficient`,
  `Papers.arxiv_2610_34493.isStrictlyDecisionSeparating_of_contrastValueSufficient`,
  `Papers.arxiv_2610_34493.contrastValueSufficient_of_span`,
  `Papers.arxiv_2610_34493.runtimeCertificate`,
  `Papers.arxiv_2610_34493.optimalDecisions_eq_singleton_of_runtimeCertificate`.

## Source correspondence

`main.tex` (`arXiv:2610.34493v1`):

- Section 4.1 (`\label{sec:identification}`, lines 166–204): `\label{eq:moment-map}`, and the
  linear/quadratic
  span sufficiency condition (lines 194–196).

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2610_34493

/-! ### 1. Observation Map and Identification Fiber -/

section ObservationFiber

/-- Population observation map `B_S(θ) = (φQ(q)ᵀ μ, φQ(q)ᵀ Σ φQ(q))_{q ∈ S}`. -/
def obsMap {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Set Q)
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) : S → ℝ × ℝ :=
  fun q ↦ (queryMean φQ θ.1 q.1, queryVar φQ θ.2 q.1)

theorem obsMap_def {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Set Q)
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    obsMap φQ S θ = fun q ↦ (queryMean φQ θ.1 q.1, queryVar φQ θ.2 q.1) := by
  rfl

@[simp, grind =]
theorem obsMap_apply {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Set Q)
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) (q : S) :
    obsMap φQ S θ q = (queryMean φQ θ.1 q.1, queryVar φQ θ.2 q.1) := by
  rfl

/-- Fiber `F_S(θ★) = {θ ∈ Θ : B_S(θ) = B_S(θ★)}` of models indistinguishable on `S`. -/
def fiber {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Set Q)
    (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :=
  {θ ∈ Θ | obsMap φQ S θ = obsMap φQ S θstar}

theorem fiber_def {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Set Q)
    (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    fiber φQ S Θ θstar = {θ ∈ Θ | obsMap φQ S θ = obsMap φQ S θstar} := by
  rfl

@[simp, grind =]
theorem mem_fiber_iff {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Set Q)
    (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (θstar θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    θ ∈ fiber φQ S Θ θstar ↔ θ ∈ Θ ∧ obsMap φQ S θ = obsMap φQ S θstar := by
  rfl

/-- When `θ★ ∈ Θ`, `θ★` belongs to its own fiber `F_S(θ★)`. -/
theorem self_mem_fiber {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Set Q)
    {Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ} (hθstar : θstar ∈ Θ) :
    θstar ∈ fiber φQ S Θ θstar :=
  ⟨hθstar, rfl⟩

/-- Under positive semidefiniteness, membership in `fiber φQ S Θ θ★` is equivalent to `θ ∈ Θ`
together with identical marginal Gaussian observation laws `queryLaw φQ θ.1 θ.2 q` for all
`q ∈ S`. -/
theorem mem_fiber_iff_queryLaw {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Set Q)
    (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    {θstar θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ}
    (hSstar : θstar.2.PosSemidef) (hS : θ.2.PosSemidef) :
    θ ∈ fiber φQ S Θ θstar ↔
      θ ∈ Θ ∧ ∀ q ∈ S, queryLaw φQ θ.1 θ.2 q = queryLaw φQ θstar.1 θstar.2 q := by
  constructor
  · rintro ⟨hΘ, hobs⟩
    refine ⟨hΘ, fun q hq ↦ ?_⟩
    have hq' := congr_fun hobs ⟨q, hq⟩
    simp only [obsMap_apply, Prod.mk.injEq] at hq'
    exact (queryLaw_eq_iff φQ θ.1 θstar.1 hS hSstar q).mpr hq'
  · rintro ⟨hΘ, hlaw⟩
    refine ⟨hΘ, funext fun q ↦ ?_⟩
    have hq' := (queryLaw_eq_iff φQ θ.1 θstar.1 hS hSstar q.1).mp (hlaw q.1 q.2)
    simp only [obsMap_apply, Prod.mk.injEq]
    exact hq'

/-- Because `obsMap φQ S` is affine in `(μ, Σ)`, the fiber `fiber φQ S Θ θ★` is convex whenever
`Θ` is convex. -/
theorem convex_fiber {M : ℕ} {Q : Type*} (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Set Q)
    {Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)} (hΘ : Convex ℝ Θ)
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    Convex ℝ (fiber φQ S Θ θstar) := by
  rintro θ₁ ⟨h₁, hobs₁⟩ θ₂ ⟨h₂, hobs₂⟩ a b ha hb hab
  refine ⟨hΘ h₁ h₂ ha hb hab, funext fun q ↦ ?_⟩
  have hq₁ := congr_fun hobs₁ q
  have hq₂ := congr_fun hobs₂ q
  simp only [obsMap_apply, Prod.mk.injEq, queryMean_def, queryVar_def] at hq₁ hq₂ ⊢
  refine ⟨?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, projMean_add_left, projMean_smul_left, hq₁.1, hq₂.1]
    linear_combination hab * projMean θstar.1 (φQ q.1)
  · simp only [Prod.snd_add, Prod.smul_snd, projVar_add, projVar_smul, hq₁.2, hq₂.2]
    linear_combination hab * projVar θstar.2 (φQ q.1)

end ObservationFiber

/-! ### 2. Margins, Decision Separation, Sufficiency, and Runtime Certificate -/

section SeparationAndSufficiency

private lemma lt_of_lt_sInf {s : Set ℝ} {x : ℝ} (hs : 0 < sInf s) (hx : x ∈ s) : 0 < x := by
  have hbdd : BddBelow s := by
    by_contra hnb
    rw [Real.sInf_of_not_bddBelow hnb] at hs
    exact lt_irrefl 0 hs
  exact hs.trans_le (csInf_le hbdd hx)

/-- Worst-case pairwise contrast `g_{S,xz}(θ★) = inf_{θ ∈ F_S(θ★)} [R_θ(z) - R_θ(x)]`. -/
def worstCaseContrast {M : ℕ} {Q X : Type*} (c : ℝ)
    (φX : X → EuclideanSpace ℝ (Fin M)) (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Set Q) (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) (x z : X) : ℝ :=
  sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX x)) '' fiber φQ S Θ θstar)

theorem worstCaseContrast_def {M : ℕ} {Q X : Type*} (c : ℝ)
    (φX : X → EuclideanSpace ℝ (Fin M)) (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Set Q) (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) (x z : X) :
    worstCaseContrast c φX φQ S Θ θstar x z =
      sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX x)) ''
        fiber φQ S Θ θstar) := by
  rfl

/-- Decision margin `Δ_S(x; θ★) = inf_{z ≠ x} g_{S,xz}(θ★)`. -/
def decisionMargin {M : ℕ} {Q X : Type*} (c : ℝ)
    (φX : X → EuclideanSpace ℝ (Fin M)) (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Set Q) (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) (x : X) : ℝ :=
  sInf ((fun z ↦ worstCaseContrast c φX φQ S Θ θstar x z) '' {z | z ≠ x})

theorem decisionMargin_def {M : ℕ} {Q X : Type*} (c : ℝ)
    (φX : X → EuclideanSpace ℝ (Fin M)) (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Set Q) (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) (x : X) :
    decisionMargin c φX φQ S Θ θstar x =
      sInf ((fun z ↦ worstCaseContrast c φX φQ S Θ θstar x z) '' {z | z ≠ x}) := by
  rfl

/-- On a finite decision set with at least one competitor `z ≠ x`, `decisionMargin` equals the
`Finset.inf'` minimum over `{z | z ≠ x}`. -/
theorem decisionMargin_eq_inf' {M : ℕ} {Q X : Type*} [Fintype X] [DecidableEq X] (c : ℝ)
    (φX : X → EuclideanSpace ℝ (Fin M)) (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Set Q) (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) (x : X)
    (hne : (Finset.univ.filter (· ≠ x)).Nonempty) :
    decisionMargin c φX φQ S Θ θstar x =
      (Finset.univ.filter (· ≠ x)).inf' hne
        (fun z ↦ worstCaseContrast c φX φQ S Θ θstar x z) := by
  let T : Finset X := Finset.univ.filter (· ≠ x)
  let f : X → ℝ := fun z ↦ worstCaseContrast c φX φQ S Θ θstar x z
  have himg : f '' {z | z ≠ x} = f '' (T : Set X) := by
    ext r
    simp [T]
  rw [decisionMargin_def, himg]
  refine le_antisymm ?_ ?_
  · obtain ⟨z₀, hz₀, hmin⟩ := T.exists_mem_eq_inf' hne f
    change sInf (f '' ↑T) ≤ T.inf' hne f
    rw [hmin]
    exact csInf_le (T.finite_toSet.image f).bddBelow ⟨z₀, hz₀, rfl⟩
  · obtain ⟨z₀, hz₀⟩ := hne
    refine le_csInf ⟨f z₀, z₀, hz₀, rfl⟩ ?_
    rintro r ⟨z, hz, rfl⟩
    exact Finset.inf'_le f hz

/-- `S` is strictly decision-separating at `θ★` if some decision `x` has strictly positive
margin `Δ_S(x; θ★) > 0`. -/
def IsStrictlyDecisionSeparating {M : ℕ} {Q X : Type*} (c : ℝ)
    (φX : X → EuclideanSpace ℝ (Fin M)) (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Set Q) (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) : Prop :=
  ∃ x : X, 0 < decisionMargin c φX φQ S Θ θstar x

theorem isStrictlyDecisionSeparating_def {M : ℕ} {Q X : Type*} (c : ℝ)
    (φX : X → EuclideanSpace ℝ (Fin M)) (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Set Q) (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    IsStrictlyDecisionSeparating c φX φQ S Θ θstar =
      ∃ x : X, 0 < decisionMargin c φX φQ S Θ θstar x := by
  rfl

@[simp, grind =]
theorem isStrictlyDecisionSeparating_iff {M : ℕ} {Q X : Type*} (c : ℝ)
    (φX : X → EuclideanSpace ℝ (Fin M)) (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Set Q) (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    IsStrictlyDecisionSeparating c φX φQ S Θ θstar ↔
      ∃ x : X, 0 < decisionMargin c φX φQ S Θ θstar x := by
  rfl

/-- If `0 < decisionMargin c φX φQ S Θ θ★ x`, then `x` uniquely minimizes `droRisk` at every
model `θ` in the fiber `F_S(θ★)`. -/
theorem optimalDecisions_eq_singleton_of_mem_fiber {M : ℕ} {Q X : Type*} (c : ℝ)
    (φX : X → EuclideanSpace ℝ (Fin M)) (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Set Q) (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    {θstar θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ} {x : X}
    (hmargin : 0 < decisionMargin c φX φQ S Θ θstar x)
    (hθ : θ ∈ fiber φQ S Θ θstar) :
    optimalDecisions c φX θ = {x} := by
  rw [isUniqueOptimalDecision_iff]
  intro z hz
  have hwcc : 0 < worstCaseContrast c φX φQ S Θ θstar x z :=
    lt_of_lt_sInf hmargin ⟨z, hz, rfl⟩
  have hdiff : 0 < droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX x) :=
    lt_of_lt_sInf hwcc ⟨θ, hθ, rfl⟩
  linarith

/-- Contrast-value sufficiency: every pairwise risk contrast `R_θ(z) - R_θ(x)` is constant
across the observation fiber `F_S(θ★)`. -/
def IsContrastValueSufficient {M : ℕ} {Q X : Type*} (c : ℝ)
    (φX : X → EuclideanSpace ℝ (Fin M)) (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Set Q) (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) : Prop :=
  ∀ x z : X, ∀ θ₁ ∈ fiber φQ S Θ θstar, ∀ θ₂ ∈ fiber φQ S Θ θstar,
    droRisk c θ₁.1 θ₁.2 (φX z) - droRisk c θ₁.1 θ₁.2 (φX x) =
      droRisk c θ₂.1 θ₂.2 (φX z) - droRisk c θ₂.1 θ₂.2 (φX x)

theorem isContrastValueSufficient_def {M : ℕ} {Q X : Type*} (c : ℝ)
    (φX : X → EuclideanSpace ℝ (Fin M)) (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Set Q) (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    IsContrastValueSufficient c φX φQ S Θ θstar =
      ∀ x z : X, ∀ θ₁ ∈ fiber φQ S Θ θstar, ∀ θ₂ ∈ fiber φQ S Θ θstar,
        droRisk c θ₁.1 θ₁.2 (φX z) - droRisk c θ₁.1 θ₁.2 (φX x) =
          droRisk c θ₂.1 θ₂.2 (φX z) - droRisk c θ₂.1 θ₂.2 (φX x) := by
  rfl

@[simp, grind =]
theorem isContrastValueSufficient_iff {M : ℕ} {Q X : Type*} (c : ℝ)
    (φX : X → EuclideanSpace ℝ (Fin M)) (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Set Q) (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    IsContrastValueSufficient c φX φQ S Θ θstar ↔
      ∀ x z : X, ∀ θ₁ ∈ fiber φQ S Θ θstar, ∀ θ₂ ∈ fiber φQ S Θ θstar,
        droRisk c θ₁.1 θ₁.2 (φX z) - droRisk c θ₁.1 θ₁.2 (φX x) =
          droRisk c θ₂.1 θ₂.2 (φX z) - droRisk c θ₂.1 θ₂.2 (φX x) := by
  rfl

/-- Contrast-value sufficiency together with a unique optimal decision at `θ★ ∈ Θ` (on a
finite nontrivial decision set) implies strict decision separation. -/
theorem isStrictlyDecisionSeparating_of_contrastValueSufficient {M : ℕ} {Q X : Type*}
    [Finite X] [Nontrivial X] (c : ℝ)
    (φX : X → EuclideanSpace ℝ (Fin M)) (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Set Q) (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    {θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ} {x : X}
    (hθstar : θstar ∈ Θ) (hopt : optimalDecisions c φX θstar = {x})
    (hsuff : IsContrastValueSufficient c φX φQ S Θ θstar) :
    IsStrictlyDecisionSeparating c φX φQ S Θ θstar := by
  classical
  have := Fintype.ofFinite X
  have hmem : θstar ∈ fiber φQ S Θ θstar := self_mem_fiber φQ S hθstar
  have hpos_contrast : ∀ z : X, z ≠ x → 0 < worstCaseContrast c φX φQ S Θ θstar x z := by
    intro z hz
    have hlt := (isUniqueOptimalDecision_iff c φX θstar x).mp hopt z hz
    have himg : (fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX x)) ''
        fiber φQ S Θ θstar =
        {droRisk c θstar.1 θstar.2 (φX z) - droRisk c θstar.1 θstar.2 (φX x)} := by
      ext r
      constructor
      · rintro ⟨θ, hθ, rfl⟩
        exact Set.mem_singleton_iff.mpr (hsuff x z θ hθ θstar hmem)
      · intro hr
        rw [Set.mem_singleton_iff] at hr
        exact ⟨θstar, hmem, hr.symm⟩
    rw [worstCaseContrast_def, himg, csInf_singleton]
    linarith
  obtain ⟨z₀, hz₀⟩ := exists_ne x
  have hne : (Finset.univ.filter (· ≠ x)).Nonempty :=
    ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, hz₀⟩⟩
  refine ⟨x, ?_⟩
  rw [decisionMargin_eq_inf' c φX φQ S Θ θstar x hne]
  obtain ⟨z₁, hz₁, hmin⟩ := (Finset.univ.filter (· ≠ x)).exists_mem_eq_inf' hne
    (fun z ↦ worstCaseContrast c φX φQ S Θ θstar x z)
  rw [hmin]
  exact hpos_contrast z₁ (Finset.mem_filter.mp hz₁).2

private def matTracePairing {M : ℕ} (S : Matrix (Fin M) (Fin M) ℝ) :
    (Fin M → Fin M → ℝ) →ₗ[ℝ] ℝ where
  toFun A := ∑ i : Fin M, ∑ j : Fin M, S i j * A i j
  map_add' A B := by
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a A := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring

private lemma projVar_eq_matTracePairing {M : ℕ} (S : Matrix (Fin M) (Fin M) ℝ)
    (w : EuclideanSpace ℝ (Fin M)) :
    projVar S w = matTracePairing S (fun i j : Fin M ↦ w i * w j) := by
  simp only [projVar_apply, dotProduct, Matrix.mulVec, matTracePairing, LinearMap.coe_mk,
    AddHom.coe_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Linear-span identification of `projMean` over an observation fiber. -/
theorem projMean_eq_of_mem_span_fiber {M : ℕ} {Q : Type*}
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Set Q)
    (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    {θstar θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ}
    (hθ : θ ∈ fiber φQ S Θ θstar) {w : EuclideanSpace ℝ (Fin M)}
    (hw : w ∈ Submodule.span ℝ (φQ '' S)) :
    projMean θ.1 w = projMean θstar.1 w := by
  induction hw using Submodule.span_induction with
  | mem u hu =>
      rcases hu with ⟨q, hq, rfl⟩
      have hq' := congr_fun hθ.2 ⟨q, hq⟩
      simp only [obsMap_apply, Prod.mk.injEq, queryMean_def] at hq'
      exact hq'.1
  | zero => rw [projMean_zero_right, projMean_zero_right]
  | add u v _ _ hu hv => rw [projMean_add_right, projMean_add_right, hu, hv]
  | smul a u _ hu => rw [projMean_smul_right, projMean_smul_right, hu]

/-- Quadratic-span identification of `projVar` over an observation fiber. -/
theorem projVar_eq_of_mem_span_fiber {M : ℕ} {Q : Type*}
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Set Q)
    (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    {θstar θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ}
    (hθ : θ ∈ fiber φQ S Θ θstar) {w : EuclideanSpace ℝ (Fin M)}
    (hw : (fun i j : Fin M ↦ w i * w j) ∈
      Submodule.span ℝ ((fun q (i j : Fin M) ↦ (φQ q) i * (φQ q) j) '' S)) :
    projVar θ.2 w = projVar θstar.2 w := by
  rw [projVar_eq_matTracePairing, projVar_eq_matTracePairing]
  generalize hA_eq : (fun i j : Fin M ↦ w i * w j) = A at hw
  clear hA_eq
  induction hw using Submodule.span_induction with
  | mem B hB =>
      rcases hB with ⟨q, hq, rfl⟩
      have hq' := congr_fun hθ.2 ⟨q, hq⟩
      simp only [obsMap_apply, Prod.mk.injEq, queryVar_def] at hq'
      rw [← projVar_eq_matTracePairing, ← projVar_eq_matTracePairing]
      exact hq'.2
  | zero => simp only [map_zero]
  | add B C _ _ hB hC => simp only [map_add, hB, hC]
  | smul a B _ hB => simp only [map_smul, hB]

/-- If every decision feature lies in `span(φQ '' S)` and every decision rank-1 matrix
`φX(x) φX(x)ᵀ` lies in `span({φQ(q) φQ(q)ᵀ : q ∈ S})`, then every decision mean and variance
is identified across the fiber and `S` is contrast-value sufficient. -/
theorem contrastValueSufficient_of_span {M : ℕ} {Q X : Type*} (c : ℝ)
    (φX : X → EuclideanSpace ℝ (Fin M)) (φQ : Q → EuclideanSpace ℝ (Fin M))
    (S : Set Q) (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)
    (hlin : ∀ x : X, φX x ∈ Submodule.span ℝ (φQ '' S))
    (hquad : ∀ x : X, (fun i j : Fin M ↦ (φX x) i * (φX x) j) ∈
      Submodule.span ℝ ((fun q (i j : Fin M) ↦ (φQ q) i * (φQ q) j) '' S)) :
    IsContrastValueSufficient c φX φQ S Θ θstar := by
  have hrisk : ∀ x : X, ∀ θ ∈ fiber φQ S Θ θstar,
      droRisk c θ.1 θ.2 (φX x) = droRisk c θstar.1 θstar.2 (φX x) := by
    intro x θ hθ
    simp only [droRisk_def]
    rw [projMean_eq_of_mem_span_fiber φQ S Θ hθ (hlin x),
      projVar_eq_of_mem_span_fiber φQ S Θ hθ (hquad x)]
  intro x z θ₁ hθ₁ θ₂ hθ₂
  rw [hrisk z θ₁ hθ₁, hrisk x θ₁ hθ₁, hrisk z θ₂ hθ₂, hrisk x θ₂ hθ₂]

/-- Runtime confidence-set separation certificate:
`inf_{θ ∈ C} [R_θ(z) - R_θ(x)] > 0` for every competitor `z ≠ x`. -/
def runtimeCertificate {M : ℕ} {X : Type*} (c : ℝ)
    (φX : X → EuclideanSpace ℝ (Fin M))
    (C : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)) (x : X) : Prop :=
  ∀ z : X, z ≠ x →
    0 < sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX x)) '' C)

theorem runtimeCertificate_def {M : ℕ} {X : Type*} (c : ℝ)
    (φX : X → EuclideanSpace ℝ (Fin M))
    (C : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)) (x : X) :
    runtimeCertificate c φX C x =
      ∀ z : X, z ≠ x →
        0 < sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX x)) '' C) := by
  rfl

@[simp, grind =]
theorem runtimeCertificate_iff {M : ℕ} {X : Type*} (c : ℝ)
    (φX : X → EuclideanSpace ℝ (Fin M))
    (C : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)) (x : X) :
    runtimeCertificate c φX C x ↔
      ∀ z : X, z ≠ x →
        0 < sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX x)) '' C) := by
  rfl

/-- Soundness of the runtime certificate: if `θ★ ∈ C` and `runtimeCertificate c φX C x` holds,
then `x` is the unique optimal decision at `θ★`. -/
theorem optimalDecisions_eq_singleton_of_runtimeCertificate {M : ℕ} {X : Type*} (c : ℝ)
    (φX : X → EuclideanSpace ℝ (Fin M))
    {C : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ} {x : X}
    (hθstar : θstar ∈ C) (hcert : runtimeCertificate c φX C x) :
    optimalDecisions c φX θstar = {x} := by
  rw [isUniqueOptimalDecision_iff]
  intro z hz
  have hdiff : 0 < droRisk c θstar.1 θstar.2 (φX z) - droRisk c θstar.1 θstar.2 (φX x) :=
    lt_of_lt_sInf (hcert z hz) ⟨θstar, hθstar, rfl⟩
  linarith

end SeparationAndSufficiency

end Papers.arxiv_2610_34493
