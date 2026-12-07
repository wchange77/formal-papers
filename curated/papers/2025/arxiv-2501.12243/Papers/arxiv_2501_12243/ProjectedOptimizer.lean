module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Liu, Ziming Liu, Jeff Gore, "FOCUS:
   First Order Concentrated Updating Scheme", arXiv:2501.12243 (v1),
   https://arxiv.org/abs/2501.12243v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12243.Optimizer
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Positivity

/-!
# Box-Projected and General Convex-Projected FOCUS, Appendix C Lemmas, and Regret Definitions

Formalization under standard Lean axioms of coordinatewise box-projected FOCUS and general
compact-convex weighted-projected FOCUS (`convexWeightedProj`), the online convex optimization
trajectory adapters on `EuclideanSpace ℝ (Fin d)`, Appendix C supporting lemmas (Lemma C.1 and
Lemma C.2), and the diagonal preconditioning weights and regret upper-bound expressions from
Yizhou Liu, Ziming Liu, and Jeff Gore, *FOCUS: First Order Concentrated Updating Scheme*
(`arXiv:2501.12243v1`, `FOCUS.tex`).

## Main declarations

- **Coordinatewise box projection & box-projected FOCUS**: `Papers.arxiv_2501_12243.boxClamp`,
  `Papers.arxiv_2501_12243.boxClamp_def`, `Papers.arxiv_2501_12243.boxClamp_apply`,
  `Papers.arxiv_2501_12243.boxClamp_mem`, `Papers.arxiv_2501_12243.boxClamp_eq_self`,
  `Papers.arxiv_2501_12243.sq_boxClamp_sub_add_sq_le`,
  `Papers.arxiv_2501_12243.sq_boxClamp_sub_le`,
  `Papers.arxiv_2501_12243.projectedFocusStep`,
  `Papers.arxiv_2501_12243.projectedFocusStep_def`,
  `Papers.arxiv_2501_12243.projectedFocusRollout`,
  `Papers.arxiv_2501_12243.projectedFocusRollout_def`,
  `Papers.arxiv_2501_12243.projectedFocusRollout_mem`,
  `Papers.arxiv_2501_12243.projectedFocusRollout_init_mem`,
  `Papers.arxiv_2501_12243.projectedFocusOcoRollout`,
  `Papers.arxiv_2501_12243.projectedFocusOcoRollout_def`,
  `Papers.arxiv_2501_12243.projectedFocusOcoRollout_mem`.
- **General convex-set diagonal-weighted projection & projected FOCUS**:
  `Papers.arxiv_2501_12243.convexWeightedProj`,
  `Papers.arxiv_2501_12243.convexWeightedProj_def`,
  `Papers.arxiv_2501_12243.isCompact_of_isClosed_diam`,
  `Papers.arxiv_2501_12243.exists_isMinOn_weightedSq`,
  `Papers.arxiv_2501_12243.convexWeightedProj_mem`,
  `Papers.arxiv_2501_12243.convexWeightedProj_eq_self_of_pos`,
  `Papers.arxiv_2501_12243.sum_weighted_sq_convexWeightedProj_sub_add_le`,
  `Papers.arxiv_2501_12243.sum_weighted_sq_convexWeightedProj_sub_le`,
  `Papers.arxiv_2501_12243.convexProjectedFocusStep`,
  `Papers.arxiv_2501_12243.convexProjectedFocusRollout`,
  `Papers.arxiv_2501_12243.convexProjectedFocusOcoRollout`,
  `Papers.arxiv_2501_12243.convexProjectedFocusOcoTraj`,
  `Papers.arxiv_2501_12243.convexProjectedFocusOcoTraj_mem`.
- **Online convex optimization trajectory adapters**:
  `Papers.arxiv_2501_12243.lossGradOracle`,
  `Papers.arxiv_2501_12243.lossGradOracle_def`,
  `Papers.arxiv_2501_12243.lossGradOracle_apply`,
  `Papers.arxiv_2501_12243.focusOcoTraj`,
  `Papers.arxiv_2501_12243.focusOcoTraj_def`,
  `Papers.arxiv_2501_12243.focusOcoTraj_apply`,
  `Papers.arxiv_2501_12243.projectedFocusOcoTraj`,
  `Papers.arxiv_2501_12243.projectedFocusOcoTraj_def`,
  `Papers.arxiv_2501_12243.projectedFocusOcoTraj_apply`,
  `Papers.arxiv_2501_12243.projectedFocusOcoTraj_mem`.
- **Appendix C supporting lemmas (Lemma C.1 and Lemma C.2)**:
  `Papers.arxiv_2501_12243.convex_sub_le_inner_gradient`,
  `Papers.arxiv_2501_12243.abs_focusRollout_init_firstMoment_le`,
  `Papers.arxiv_2501_12243.abs_projectedFocusRollout_init_firstMoment_le`,
  `Papers.arxiv_2501_12243.abs_convexProjectedFocusRollout_init_firstMoment_le`.
- **Preconditioning weights and regret upper-bound definitions**:
  `Papers.arxiv_2501_12243.focusPrecondWeight`,
  `Papers.arxiv_2501_12243.focusPrecondWeight_def`,
  `Papers.arxiv_2501_12243.focusPrecondWeight_apply`,
  `Papers.arxiv_2501_12243.focusPrecondWeight_nonneg`,
  `Papers.arxiv_2501_12243.focusClaimedRegretBound`,
  `Papers.arxiv_2501_12243.focusClaimedRegretBound_def`,
  `Papers.arxiv_2501_12243.focusVariationRegretBound`,
  `Papers.arxiv_2501_12243.focusVariationRegretBound_def`,
  `Papers.arxiv_2501_12243.focusUnconditionalRegretBound`,
  `Papers.arxiv_2501_12243.focusUnconditionalRegretBound_def`,
  `Papers.arxiv_2501_12243.focusClaimedRegretBound_le_unconditional_of_ne_one`.

## Source correspondence

Corresponds to `FOCUS.tex` (`arXiv:2501.12243v1`), Section 4 and Appendix C.

## Formalization Notes

See `README.md#formalization-notes` for the discussion of `focusClaimedRegretBound` vs
`focusVariationRegretBound` and `focusUnconditionalRegretBound`, and the diagonal-weighted
projection onto arbitrary nonempty compact convex feasible sets.
-/

public section

namespace Papers.arxiv_2501_12243

open Optimization

/-! ### Coordinatewise box projection and box-projected FOCUS -/

section BoxProjection

variable {ι : Type*}

/-- Coordinatewise box projection onto `{θ : ι → ℝ | ∀ i, a i ≤ θ i ∧ θ i ≤ b i}`, clamping
each coordinate `x i` to `[a i, b i]`. -/
@[expose] def boxClamp (a b x : ι → ℝ) : ι → ℝ := fun i ↦ max (a i) (min (b i) (x i))

/-- Definitional unfolding of `boxClamp`. -/
theorem boxClamp_def :
    boxClamp = fun (a b x : ι → ℝ) (i : ι) ↦ max (a i) (min (b i) (x i)) := rfl

/-- Pointwise evaluation of `boxClamp`. -/
@[simp, grind =]
theorem boxClamp_apply (a b x : ι → ℝ) (i : ι) :
    boxClamp a b x i = max (a i) (min (b i) (x i)) := rfl

/-- Box feasibility of `boxClamp a b x` whenever `∀ i, a i ≤ b i`. -/
theorem boxClamp_mem {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i) (x : ι → ℝ) :
    boxClamp a b x ∈ {θ : ι → ℝ | ∀ i, a i ≤ θ i ∧ θ i ≤ b i} :=
  fun i ↦ ⟨le_max_left _ _, max_le (hab i) (min_le_left _ _)⟩

/-- Fixed-point property of `boxClamp a b` on points already in the box `[a, b]`. -/
theorem boxClamp_eq_self {a b x : ι → ℝ}
    (hx : x ∈ {θ : ι → ℝ | ∀ i, a i ≤ θ i ∧ θ i ≤ b i}) :
    boxClamp a b x = x := by
  ext i
  rw [boxClamp_apply, min_eq_right (hx i).2, max_eq_right (hx i).1]

/-- Coordinatewise firm non-expansiveness of `boxClamp a b`: for any `y` with `a i ≤ y i ≤ b i`,
`(boxClamp a b x i - y i) ^ 2 + (x i - boxClamp a b x i) ^ 2 ≤ (x i - y i) ^ 2`. -/
theorem sq_boxClamp_sub_add_sq_le (a b x y : ι → ℝ) (i : ι)
    (hay : a i ≤ y i) (hyb : y i ≤ b i) :
    (boxClamp a b x i - y i) ^ 2 + (x i - boxClamp a b x i) ^ 2 ≤ (x i - y i) ^ 2 := by
  have hab : a i ≤ b i := hay.trans hyb
  rw [boxClamp_apply]
  rcases le_total (x i) (a i) with hxa | hax
  · rw [min_eq_right (hxa.trans hab), max_eq_left hxa]
    have hprod : 0 ≤ (a i - x i) * (y i - a i) :=
      mul_nonneg (sub_nonneg.mpr hxa) (sub_nonneg.mpr hay)
    nlinarith
  · rcases le_total (x i) (b i) with hxb | hbx
    · rw [min_eq_right hxb, max_eq_right hax]; simp
    · rw [min_eq_left hbx, max_eq_right hab]
      have hprod : 0 ≤ (x i - b i) * (b i - y i) :=
        mul_nonneg (sub_nonneg.mpr hbx) (sub_nonneg.mpr hyb)
      nlinarith

/-- Coordinatewise projection contraction of `boxClamp a b`: for `a i ≤ y i ≤ b i`,
`(boxClamp a b x i - y i) ^ 2 ≤ (x i - y i) ^ 2`. -/
theorem sq_boxClamp_sub_le (a b x y : ι → ℝ) (i : ι) (hay : a i ≤ y i) (hyb : y i ≤ b i) :
    (boxClamp a b x i - y i) ^ 2 ≤ (x i - y i) ^ 2 :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (sq_boxClamp_sub_add_sq_le a b x y i hay hyb)

/-- Single box-projected FOCUS update step onto `{θ : ι → ℝ | ∀ i, a i ≤ θ i ∧ θ i ≤ b i}`. -/
@[expose] noncomputable def projectedFocusStep (cfg : FocusParams) (a b ω : ι → ℝ) (η : ℝ)
    (st : FocusState ι) (g : ι → ℝ) : FocusState ι :=
  let next := focusStep cfg ω η st g
  { next with params := boxClamp a b next.params }

/-- Definitional unfolding of `projectedFocusStep`. -/
theorem projectedFocusStep_def (cfg : FocusParams) (a b ω : ι → ℝ) (η : ℝ)
    (st : FocusState ι) (g : ι → ℝ) :
    projectedFocusStep cfg a b ω η st g =
      let next := focusStep cfg ω η st g
      { next with params := boxClamp a b next.params } := rfl

section ProjectedStepAPI
variable (cfg : FocusParams) (a b ω : ι → ℝ) (η : ℝ) (st : FocusState ι) (g : ι → ℝ)
@[simp, grind =] theorem projectedFocusStep_step :
    (projectedFocusStep cfg a b ω η st g).step = st.step + 1 := rfl
@[simp, grind =] theorem projectedFocusStep_firstMoment :
    (projectedFocusStep cfg a b ω η st g).firstMoment = (focusStep cfg ω η st g).firstMoment := rfl
@[simp, grind =] theorem projectedFocusStep_paramAvg :
    (projectedFocusStep cfg a b ω η st g).paramAvg = (focusStep cfg ω η st g).paramAvg := rfl
@[simp, grind =] theorem projectedFocusStep_params :
    (projectedFocusStep cfg a b ω η st g).params =
      boxClamp a b (focusStep cfg ω η st g).params := rfl
end ProjectedStepAPI

/-- `n`-step box-projected FOCUS rollout onto `{θ : ι → ℝ | ∀ i, a i ≤ θ i ∧ θ i ≤ b i}`. -/
@[expose] noncomputable def projectedFocusRollout (cfg : FocusParams) (a b ω : ι → ℝ)
    (ηSeq : ℕ → ℝ) (grad : ℕ → (ι → ℝ) → (ι → ℝ)) : ℕ → FocusState ι → FocusState ι
  | 0, st => st
  | n + 1, st =>
    let s := projectedFocusRollout cfg a b ω ηSeq grad n st
    projectedFocusStep cfg a b ω (ηSeq (s.step + 1)) s (grad (s.step + 1) s.params)

section ProjectedRolloutAPI
variable (cfg : FocusParams) (a b ω : ι → ℝ) (ηSeq : ℕ → ℝ) (grad : ℕ → (ι → ℝ) → (ι → ℝ))
/-- Definitional equation for `projectedFocusRollout`. -/
theorem projectedFocusRollout_def (n : ℕ) (st : FocusState ι) :
    projectedFocusRollout cfg a b ω ηSeq grad n st = match n with
      | 0 => st
      | k + 1 =>
        let s := projectedFocusRollout cfg a b ω ηSeq grad k st
        projectedFocusStep cfg a b ω (ηSeq (s.step + 1)) s (grad (s.step + 1) s.params) := by
  cases n <;> rfl
@[simp, grind =] theorem projectedFocusRollout_zero (st : FocusState ι) :
    projectedFocusRollout cfg a b ω ηSeq grad 0 st = st := rfl
@[simp, grind =] theorem projectedFocusRollout_succ (n : ℕ) (st : FocusState ι) :
    projectedFocusRollout cfg a b ω ηSeq grad (n + 1) st =
      projectedFocusStep cfg a b ω
        (ηSeq ((projectedFocusRollout cfg a b ω ηSeq grad n st).step + 1))
        (projectedFocusRollout cfg a b ω ηSeq grad n st)
        (grad ((projectedFocusRollout cfg a b ω ηSeq grad n st).step + 1)
          (projectedFocusRollout cfg a b ω ηSeq grad n st).params) := rfl
@[simp, grind =] theorem projectedFocusRollout_step (n : ℕ) (st : FocusState ι) :
    (projectedFocusRollout cfg a b ω ηSeq grad n st).step = st.step + n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [projectedFocusRollout_succ, projectedFocusStep_step, ih]; omega

/-- Semigroup composition law for `projectedFocusRollout`. -/
theorem projectedFocusRollout_add (m n : ℕ) (st : FocusState ι) :
    projectedFocusRollout cfg a b ω ηSeq grad (m + n) st =
      projectedFocusRollout cfg a b ω ηSeq grad n
        (projectedFocusRollout cfg a b ω ηSeq grad m st) := by
  induction n with
  | zero =>
    rw [Nat.add_zero]
    exact (projectedFocusRollout_zero cfg a b ω ηSeq grad
      (projectedFocusRollout cfg a b ω ηSeq grad m st)).symm
  | succ n ih =>
    rw [← Nat.add_assoc, projectedFocusRollout_succ, projectedFocusRollout_succ, ih]

/-- Feasibility invariance of `projectedFocusRollout`: if the initial state `st` satisfies
`st.params ∈ {θ | ∀ i, a i ≤ θ i ∧ θ i ≤ b i}`, then every iterate remains in the box. -/
theorem projectedFocusRollout_mem (n : ℕ) (st : FocusState ι)
    (hst : st.params ∈ {θ : ι → ℝ | ∀ i, a i ≤ θ i ∧ θ i ≤ b i}) :
    (projectedFocusRollout cfg a b ω ηSeq grad n st).params ∈
      {θ : ι → ℝ | ∀ i, a i ≤ θ i ∧ θ i ≤ b i} := by
  have hab : ∀ i, a i ≤ b i := fun i ↦ (hst i).1.trans (hst i).2
  induction n with
  | zero => exact hst
  | succ n _ =>
    rw [projectedFocusRollout_succ, projectedFocusStep_params]
    exact boxClamp_mem hab _

/-- Feasibility invariance of `projectedFocusRollout` starting from `FocusState.init θ₁`. -/
theorem projectedFocusRollout_init_mem (n : ℕ) (θ₁ : ι → ℝ)
    (hθ : θ₁ ∈ {θ : ι → ℝ | ∀ i, a i ≤ θ i ∧ θ i ≤ b i}) :
    (projectedFocusRollout cfg a b ω ηSeq grad n (FocusState.init θ₁)).params ∈
      {θ : ι → ℝ | ∀ i, a i ≤ θ i ∧ θ i ≤ b i} :=
  projectedFocusRollout_mem cfg a b ω ηSeq grad n (FocusState.init θ₁) hθ

end ProjectedRolloutAPI

/-- `n`-step box-projected online convex optimization FOCUS trajectory starting from
`FocusState.init θ₁` with zero weight decay `ω = 0` and decaying step size `η_t = η / √t`. -/
@[expose] noncomputable def projectedFocusOcoRollout (cfg : FocusParams) (a b : ι → ℝ)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (n : ℕ) (θ₁ : ι → ℝ) : FocusState ι :=
  projectedFocusRollout cfg a b 0 (focusOcoStepSize cfg) grad n (FocusState.init θ₁)

/-- Definitional unfolding of `projectedFocusOcoRollout`. -/
theorem projectedFocusOcoRollout_def (cfg : FocusParams) (a b : ι → ℝ)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (n : ℕ) (θ₁ : ι → ℝ) :
    projectedFocusOcoRollout cfg a b grad n θ₁ =
      projectedFocusRollout cfg a b 0 (focusOcoStepSize cfg) grad n (FocusState.init θ₁) := rfl

@[simp, grind =] theorem projectedFocusOcoRollout_zero (cfg : FocusParams) (a b : ι → ℝ)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (θ₁ : ι → ℝ) :
    projectedFocusOcoRollout cfg a b grad 0 θ₁ = FocusState.init θ₁ := rfl

@[simp, grind =] theorem projectedFocusOcoRollout_succ (cfg : FocusParams) (a b : ι → ℝ)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (n : ℕ) (θ₁ : ι → ℝ) :
    projectedFocusOcoRollout cfg a b grad (n + 1) θ₁ =
      projectedFocusStep cfg a b 0 (focusOcoStepSize cfg (n + 1))
        (projectedFocusOcoRollout cfg a b grad n θ₁)
        (grad (n + 1) (projectedFocusOcoRollout cfg a b grad n θ₁).params) := by
  rw [projectedFocusOcoRollout_def, projectedFocusRollout_succ, projectedFocusRollout_step,
    FocusState.init_step, Nat.zero_add]
  rfl

@[simp, grind =] theorem projectedFocusOcoRollout_step (cfg : FocusParams) (a b : ι → ℝ)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (n : ℕ) (θ₁ : ι → ℝ) :
    (projectedFocusOcoRollout cfg a b grad n θ₁).step = n := by
  simp [projectedFocusOcoRollout_def]

/-- Box feasibility invariance for `projectedFocusOcoRollout`. -/
theorem projectedFocusOcoRollout_mem (cfg : FocusParams) {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) {n : ℕ} (hn : n ≠ 0) (θ₁ : ι → ℝ) (i : ι) :
    a i ≤ (projectedFocusOcoRollout cfg a b grad n θ₁).params i ∧
      (projectedFocusOcoRollout cfg a b grad n θ₁).params i ≤ b i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [projectedFocusOcoRollout_succ, projectedFocusStep_params]
  exact boxClamp_mem hab _ i

end BoxProjection

/-! ### General convex-set diagonal-weighted projection and projected FOCUS -/

section ConvexProjection

/-- Diagonal-weighted quadratic projection `Π_{F, w}(x)` onto `F ⊆ EuclideanSpace ℝ (Fin d)`
with coordinate weights `w : Fin d → ℝ`, choosing a minimizer of
`z ↦ ∑ i : Fin d, w i * (z i - x i) ^ 2` over `z ∈ F` whenever one exists (and defaulting to
`x` otherwise). When `F` is compact and nonempty (in particular closed and bounded in
`EuclideanSpace ℝ (Fin d)`), a minimizer always exists. -/
@[expose] noncomputable def convexWeightedProj {d : ℕ} (F : Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  @dite (EuclideanSpace ℝ (Fin d))
    (∃ p ∈ F,
      IsMinOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, w i * (z i - x i) ^ 2) F p)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ x)

/-- Definitional unfolding of `convexWeightedProj`. -/
theorem convexWeightedProj_def {d : ℕ} (F : Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    convexWeightedProj F w x =
      @dite (EuclideanSpace ℝ (Fin d))
        (∃ p ∈ F,
          IsMinOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, w i * (z i - x i) ^ 2) F p)
        (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ x) := rfl

/-- In `EuclideanSpace ℝ (Fin d)`, any closed nonempty set `F` with bounded diameter
`∀ x ∈ F, ∀ y ∈ F, ‖x - y‖ ≤ D` is compact. -/
theorem isCompact_of_isClosed_diam {d : ℕ} {F : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hclosed : IsClosed F) (hne : F.Nonempty) (hdiam : ∀ x ∈ F, ∀ y ∈ F, ‖x - y‖ ≤ D) :
    IsCompact F := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine (isCompact_closedBall x₀ D).of_isClosed_subset hclosed fun y hy ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact hdiam y hy x₀ hx₀

/-- Existence of a minimizer of `z ↦ ∑ i : Fin d, w i * (z i - x i) ^ 2` on any nonempty compact
set `F ⊆ EuclideanSpace ℝ (Fin d)`. -/
theorem exists_isMinOn_weightedSq {d : ℕ} {F : Set (EuclideanSpace ℝ (Fin d))}
    (hcompact : IsCompact F) (hne : F.Nonempty) (w : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ p ∈ F,
      IsMinOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, w i * (z i - x i) ^ 2) F p := by
  have hcont : Continuous
      (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, w i * (z i - x i) ^ 2) := by
    suffices h : ∀ s : Finset (Fin d), Continuous
        (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ i ∈ s, w i * (z i - x i) ^ 2) from h Finset.univ
    intro s
    refine Finset.induction_on s (by simpa using continuous_const) fun a s ha ih ↦ ?_
    simp only [Finset.sum_insert ha]
    exact (continuous_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.sub continuous_const).pow 2)).add ih
  exact hcompact.exists_isMinOn hne hcont.continuousOn

/-- Feasibility of `convexWeightedProj F w x` whenever a weighted-quadratic minimizer exists on
`F`. -/
theorem convexWeightedProj_mem_of_exists {d : ℕ} {F : Set (EuclideanSpace ℝ (Fin d))}
    {w : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hex : ∃ p ∈ F,
      IsMinOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, w i * (z i - x i) ^ 2) F p) :
    convexWeightedProj F w x ∈ F := by
  classical
  simp only [convexWeightedProj_def, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).1

/-- Feasibility of `convexWeightedProj F w x` on any nonempty compact set `F`. -/
theorem convexWeightedProj_mem {d : ℕ} {F : Set (EuclideanSpace ℝ (Fin d))}
    (hcompact : IsCompact F) (hne : F.Nonempty) (w : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    convexWeightedProj F w x ∈ F :=
  convexWeightedProj_mem_of_exists (exists_isMinOn_weightedSq hcompact hne w x)

/-- Fixed-point property of `convexWeightedProj F w` on points `x ∈ F` when all weights are
strictly positive. -/
theorem convexWeightedProj_eq_self_of_pos {d : ℕ} {F : Set (EuclideanSpace ℝ (Fin d))}
    {w : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ F) (hw : ∀ i : Fin d, 0 < w i) :
    convexWeightedProj F w x = x := by
  classical
  have hmin_x :
      IsMinOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, w i * (z i - x i) ^ 2) F x := by
    intro z _
    change (∑ i : Fin d, w i * (x i - x i) ^ 2) ≤ ∑ i : Fin d, w i * (z i - x i) ^ 2
    have hx0 : (∑ i : Fin d, w i * (x i - x i) ^ 2) = 0 := by simp
    rw [hx0]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _)
  have hex : ∃ p ∈ F,
      IsMinOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, w i * (z i - x i) ^ 2) F p :=
    ⟨x, hx, hmin_x⟩
  have hspec : (∑ i : Fin d, w i * (Classical.choose hex i - x i) ^ 2) ≤
      ∑ i : Fin d, w i * (x i - x i) ^ 2 := (Classical.choose_spec hex).2 hx
  have hx0 : (∑ i : Fin d, w i * (x i - x i) ^ 2) = 0 := by simp
  rw [hx0] at hspec
  simp only [convexWeightedProj_def, hex, ↓reduceDIte]
  ext i
  have hterm_nonneg : ∀ j ∈ Finset.univ, 0 ≤ w j * (Classical.choose hex j - x j) ^ 2 :=
    fun j _ ↦ mul_nonneg (hw j).le (sq_nonneg _)
  have hi_le : w i * (Classical.choose hex i - x i) ^ 2 ≤ 0 :=
    (Finset.single_le_sum hterm_nonneg (Finset.mem_univ i)).trans hspec
  have hi_eq : w i * (Classical.choose hex i - x i) ^ 2 = 0 :=
    le_antisymm hi_le (hterm_nonneg i (Finset.mem_univ i))
  rcases mul_eq_zero.mp hi_eq with hwi | hsq
  · exact absurd hwi (hw i).ne'
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Weighted firm non-expansiveness of `convexWeightedProj F w` on any convex set `F` for
nonnegative weights `w`: for any `y ∈ F`,
`∑ i, w i * (Π_{F,w}(x)_i - y_i)^2 + ∑ i, w i * (x_i - Π_{F,w}(x)_i)^2 ≤`
`∑ i, w i * (x_i - y_i)^2`. -/
theorem sum_weighted_sq_convexWeightedProj_sub_add_le {d : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ F)
    {w : Fin d → ℝ} (hw : ∀ i : Fin d, 0 ≤ w i)
    (x : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ F)
    (hex : ∃ p ∈ F,
      IsMinOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, w i * (z i - x i) ^ 2) F p) :
    (∑ i : Fin d, w i * (convexWeightedProj F w x i - y i) ^ 2) +
      (∑ i : Fin d, w i * (x i - convexWeightedProj F w x i) ^ 2) ≤
      ∑ i : Fin d, w i * (x i - y i) ^ 2 := by
  classical
  set p := convexWeightedProj F w x
  have hp_def : p = Classical.choose hex := by
    change convexWeightedProj F w x = Classical.choose hex
    simp only [convexWeightedProj_def, hex, ↓reduceDIte]
  have hp_mem : p ∈ F := hp_def ▸ (Classical.choose_spec hex).1
  have hp_min :
      IsMinOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, w i * (z i - x i) ^ 2) F p :=
    hp_def ▸ (Classical.choose_spec hex).2
  set A : ℝ := ∑ i : Fin d, w i * (p i - x i) * (y i - p i)
  set B : ℝ := ∑ i : Fin d, w i * (y i - p i) ^ 2
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)
  have hA : 0 ≤ A := by
    by_contra hlt
    push Not at hlt
    set t : ℝ := min 1 (-A / (B + 1))
    have ht_pos : 0 < t := lt_min one_pos (div_pos (neg_pos.mpr hlt) (by linarith))
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have hmem_t : (1 - t) • p + t • y ∈ F :=
      hconv hp_mem hy (by linarith) ht_pos.le (by linarith)
    have hmin_t :
        (∑ i : Fin d, w i * (p i - x i) ^ 2) ≤
          ∑ i : Fin d, w i * (((1 - t) • p + t • y) i - x i) ^ 2 := hp_min hmem_t
    have hexp_t :
        (∑ i : Fin d, w i * (((1 - t) • p + t • y) i - x i) ^ 2) =
          (∑ i : Fin d, w i * (p i - x i) ^ 2) + 2 * t * A + t ^ 2 * B := by
      have hcoord : ∀ i : Fin d,
          w i * (((1 - t) • p + t • y) i - x i) ^ 2 =
            w i * (p i - x i) ^ 2 + 2 * t * (w i * (p i - x i) * (y i - p i)) +
              t ^ 2 * (w i * (y i - p i) ^ 2) := by
        intro i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    have hquad : 0 ≤ 2 * t * A + t ^ 2 * B := by linarith
    have hlin : 0 ≤ 2 * A + t * B := by
      have hfactor : t * (2 * A + t * B) = 2 * t * A + t ^ 2 * B := by ring
      rw [← hfactor] at hquad
      exact nonneg_of_mul_nonneg_right hquad ht_pos
    have ht_le_frac : t ≤ -A / (B + 1) := min_le_right _ _
    have htB_lt : t * B ≤ -A * B / (B + 1) := by
      calc t * B ≤ (-A / (B + 1)) * B := mul_le_mul_of_nonneg_right ht_le_frac hB
      _ = -A * B / (B + 1) := by ring
    have hfrac_lt : -A * B / (B + 1) < -A := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  have hident :
      (∑ i : Fin d, w i * (x i - y i) ^ 2) =
        (∑ i : Fin d, w i * (p i - y i) ^ 2) +
          (∑ i : Fin d, w i * (x i - p i) ^ 2) + 2 * A := by
    have hcoord : ∀ i : Fin d,
        w i * (x i - y i) ^ 2 =
          w i * (p i - y i) ^ 2 + w i * (x i - p i) ^ 2 +
            2 * (w i * (p i - x i) * (y i - p i)) := fun i ↦ by ring
    simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  linarith

/-- Weighted projection contraction of `convexWeightedProj F w` on any nonempty compact convex
set `F` for nonnegative weights `w`: for any `y ∈ F`,
`∑ i, w i * (Π_{F,w}(x)_i - y_i)^2 ≤ ∑ i, w i * (x_i - y_i)^2`. -/
theorem sum_weighted_sq_convexWeightedProj_sub_le {d : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin d))} (hcompact : IsCompact F) (hconv : Convex ℝ F)
    {w : Fin d → ℝ} (hw : ∀ i : Fin d, 0 ≤ w i)
    (x : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ F) :
    ∑ i : Fin d, w i * (convexWeightedProj F w x i - y i) ^ 2 ≤
      ∑ i : Fin d, w i * (x i - y i) ^ 2 := by
  have hex := exists_isMinOn_weightedSq hcompact ⟨y, hy⟩ w x
  have hadd := sum_weighted_sq_convexWeightedProj_sub_add_le hconv hw x hy hex
  have hnonneg : 0 ≤ ∑ i : Fin d, w i * (x i - convexWeightedProj F w x i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)
  linarith

/-- Single diagonal-weighted projected FOCUS update step onto a general convex set
`F ⊆ EuclideanSpace ℝ (Fin d)`, using diagonal weights
`w_i = |m_{t,i}| / (2 * η * (1 - β_{1,t}))`. -/
@[expose] noncomputable def convexProjectedFocusStep {d : ℕ} (cfg : FocusParams)
    (F : Set (EuclideanSpace ℝ (Fin d))) (ω : Fin d → ℝ) (η : ℝ)
    (st : FocusState (Fin d)) (g : Fin d → ℝ) : FocusState (Fin d) :=
  let next := focusStep cfg ω η st g
  let t := st.step + 1
  let w : Fin d → ℝ := fun i ↦ |next.firstMoment i| / (2 * η * (1 - focusBeta1At cfg t))
  { next with params := WithLp.ofLp (convexWeightedProj F w (WithLp.toLp 2 next.params)) }

/-- Definitional unfolding of `convexProjectedFocusStep`. -/
theorem convexProjectedFocusStep_def {d : ℕ} (cfg : FocusParams)
    (F : Set (EuclideanSpace ℝ (Fin d))) (ω : Fin d → ℝ) (η : ℝ)
    (st : FocusState (Fin d)) (g : Fin d → ℝ) :
    convexProjectedFocusStep cfg F ω η st g =
      let next := focusStep cfg ω η st g
      let t := st.step + 1
      let w : Fin d → ℝ := fun i ↦ |next.firstMoment i| / (2 * η * (1 - focusBeta1At cfg t))
      { next with params := WithLp.ofLp (convexWeightedProj F w (WithLp.toLp 2 next.params)) } :=
  rfl

section ConvexProjectedStepAPI
variable {d : ℕ} (cfg : FocusParams) (F : Set (EuclideanSpace ℝ (Fin d)))
  (ω : Fin d → ℝ) (η : ℝ) (st : FocusState (Fin d)) (g : Fin d → ℝ)
@[simp, grind =] theorem convexProjectedFocusStep_step :
    (convexProjectedFocusStep cfg F ω η st g).step = st.step + 1 := rfl
@[simp, grind =] theorem convexProjectedFocusStep_firstMoment :
    (convexProjectedFocusStep cfg F ω η st g).firstMoment =
      (focusStep cfg ω η st g).firstMoment := rfl
@[simp, grind =] theorem convexProjectedFocusStep_paramAvg :
    (convexProjectedFocusStep cfg F ω η st g).paramAvg =
      (focusStep cfg ω η st g).paramAvg := rfl
@[simp, grind =] theorem convexProjectedFocusStep_params :
    (convexProjectedFocusStep cfg F ω η st g).params =
      WithLp.ofLp (convexWeightedProj F
        (fun i ↦ |(focusStep cfg ω η st g).firstMoment i| /
          (2 * η * (1 - focusBeta1At cfg (st.step + 1))))
        (WithLp.toLp 2 (focusStep cfg ω η st g).params)) := rfl
end ConvexProjectedStepAPI

/-- `n`-step diagonal-weighted projected FOCUS rollout onto `F ⊆ EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def convexProjectedFocusRollout {d : ℕ} (cfg : FocusParams)
    (F : Set (EuclideanSpace ℝ (Fin d))) (ω : Fin d → ℝ) (ηSeq : ℕ → ℝ)
    (grad : ℕ → (Fin d → ℝ) → (Fin d → ℝ)) : ℕ → FocusState (Fin d) → FocusState (Fin d)
  | 0, st => st
  | n + 1, st =>
    let s := convexProjectedFocusRollout cfg F ω ηSeq grad n st
    convexProjectedFocusStep cfg F ω (ηSeq (s.step + 1)) s (grad (s.step + 1) s.params)

section ConvexProjectedRolloutAPI
variable {d : ℕ} (cfg : FocusParams) (F : Set (EuclideanSpace ℝ (Fin d)))
  (ω : Fin d → ℝ) (ηSeq : ℕ → ℝ) (grad : ℕ → (Fin d → ℝ) → (Fin d → ℝ))
/-- Definitional equation for `convexProjectedFocusRollout`. -/
theorem convexProjectedFocusRollout_def (n : ℕ) (st : FocusState (Fin d)) :
    convexProjectedFocusRollout cfg F ω ηSeq grad n st = match n with
      | 0 => st
      | k + 1 =>
        let s := convexProjectedFocusRollout cfg F ω ηSeq grad k st
        convexProjectedFocusStep cfg F ω (ηSeq (s.step + 1)) s (grad (s.step + 1) s.params) := by
  cases n <;> rfl
@[simp, grind =] theorem convexProjectedFocusRollout_zero (st : FocusState (Fin d)) :
    convexProjectedFocusRollout cfg F ω ηSeq grad 0 st = st := rfl
@[simp, grind =] theorem convexProjectedFocusRollout_succ (n : ℕ) (st : FocusState (Fin d)) :
    convexProjectedFocusRollout cfg F ω ηSeq grad (n + 1) st =
      convexProjectedFocusStep cfg F ω
        (ηSeq ((convexProjectedFocusRollout cfg F ω ηSeq grad n st).step + 1))
        (convexProjectedFocusRollout cfg F ω ηSeq grad n st)
        (grad ((convexProjectedFocusRollout cfg F ω ηSeq grad n st).step + 1)
          (convexProjectedFocusRollout cfg F ω ηSeq grad n st).params) := rfl
@[simp, grind =] theorem convexProjectedFocusRollout_step (n : ℕ) (st : FocusState (Fin d)) :
    (convexProjectedFocusRollout cfg F ω ηSeq grad n st).step = st.step + n := by
  induction n with
  | zero => simp
  | succ k ih => simp [ih, Nat.add_assoc]

/-- Semigroup composition law for `convexProjectedFocusRollout`. -/
theorem convexProjectedFocusRollout_add (m n : ℕ) (st : FocusState (Fin d)) :
    convexProjectedFocusRollout cfg F ω ηSeq grad (m + n) st =
      convexProjectedFocusRollout cfg F ω ηSeq grad n
        (convexProjectedFocusRollout cfg F ω ηSeq grad m st) := by
  induction n with
  | zero =>
    rw [Nat.add_zero]
    exact (convexProjectedFocusRollout_zero cfg F ω ηSeq grad
      (convexProjectedFocusRollout cfg F ω ηSeq grad m st)).symm
  | succ k ih => rw [← Nat.add_assoc, convexProjectedFocusRollout_succ, ih]; rfl

/-- Feasibility invariance of `convexProjectedFocusRollout` on any nonempty compact set `F`. -/
theorem convexProjectedFocusRollout_mem (n : ℕ) (st : FocusState (Fin d))
    (hcompact : IsCompact F) (hne : F.Nonempty)
    (hst : WithLp.toLp 2 st.params ∈ F) :
    WithLp.toLp 2 (convexProjectedFocusRollout cfg F ω ηSeq grad n st).params ∈ F := by
  induction n with
  | zero => simpa using hst
  | succ k _ =>
    rw [convexProjectedFocusRollout_succ, convexProjectedFocusStep_params]
    simpa only [WithLp.toLp_ofLp] using convexWeightedProj_mem hcompact hne _ _

end ConvexProjectedRolloutAPI

/-- `n`-step diagonal-weighted projected online convex optimization FOCUS trajectory onto `F`
starting from `FocusState.init θ₁` with zero weight decay `ω = 0` and decaying step size
`η_t = η / √t`. -/
@[expose] noncomputable def convexProjectedFocusOcoRollout {d : ℕ} (cfg : FocusParams)
    (F : Set (EuclideanSpace ℝ (Fin d)))
    (grad : ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (n : ℕ) (θ₁ : Fin d → ℝ) : FocusState (Fin d) :=
  convexProjectedFocusRollout cfg F 0 (focusOcoStepSize cfg) grad n (FocusState.init θ₁)

/-- Definitional unfolding of `convexProjectedFocusOcoRollout`. -/
theorem convexProjectedFocusOcoRollout_def {d : ℕ} (cfg : FocusParams)
    (F : Set (EuclideanSpace ℝ (Fin d)))
    (grad : ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (n : ℕ) (θ₁ : Fin d → ℝ) :
    convexProjectedFocusOcoRollout cfg F grad n θ₁ =
      convexProjectedFocusRollout cfg F 0 (focusOcoStepSize cfg) grad n
        (FocusState.init θ₁) := rfl

@[simp, grind =] theorem convexProjectedFocusOcoRollout_zero {d : ℕ} (cfg : FocusParams)
    (F : Set (EuclideanSpace ℝ (Fin d)))
    (grad : ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (θ₁ : Fin d → ℝ) :
    convexProjectedFocusOcoRollout cfg F grad 0 θ₁ = FocusState.init θ₁ := rfl

@[simp, grind =] theorem convexProjectedFocusOcoRollout_succ {d : ℕ} (cfg : FocusParams)
    (F : Set (EuclideanSpace ℝ (Fin d)))
    (grad : ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (n : ℕ) (θ₁ : Fin d → ℝ) :
    convexProjectedFocusOcoRollout cfg F grad (n + 1) θ₁ =
      convexProjectedFocusStep cfg F 0 (focusOcoStepSize cfg (n + 1))
        (convexProjectedFocusOcoRollout cfg F grad n θ₁)
        (grad (n + 1) (convexProjectedFocusOcoRollout cfg F grad n θ₁).params) := by
  rw [convexProjectedFocusOcoRollout_def, convexProjectedFocusRollout_succ,
    convexProjectedFocusRollout_step, FocusState.init_step, Nat.zero_add]
  rfl

@[simp, grind =] theorem convexProjectedFocusOcoRollout_step {d : ℕ} (cfg : FocusParams)
    (F : Set (EuclideanSpace ℝ (Fin d)))
    (grad : ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (n : ℕ) (θ₁ : Fin d → ℝ) :
    (convexProjectedFocusOcoRollout cfg F grad n θ₁).step = n := by
  simp [convexProjectedFocusOcoRollout_def]

/-- Feasibility invariance for `convexProjectedFocusOcoRollout` on any nonempty compact set `F`. -/
theorem convexProjectedFocusOcoRollout_mem {d : ℕ} (cfg : FocusParams)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hcompact : IsCompact F) (hne : F.Nonempty)
    (grad : ℕ → (Fin d → ℝ) → (Fin d → ℝ)) {n : ℕ} (hn : n ≠ 0) (θ₁ : Fin d → ℝ) :
    WithLp.toLp 2 (convexProjectedFocusOcoRollout cfg F grad n θ₁).params ∈ F := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [convexProjectedFocusOcoRollout_succ, convexProjectedFocusStep_params]
  simpa only [WithLp.toLp_ofLp] using convexWeightedProj_mem hcompact hne _ _

end ConvexProjection

/-! ### Online convex optimization trajectory adapters on `EuclideanSpace ℝ (Fin d)` -/

section OcoTrajectories

/-- Coordinatewise gradient oracle `(s, θ, i) ↦ gradient (L s) (WithLp.toLp 2 θ) i` associated
to a sequence of loss functions `L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ`. -/
@[expose] noncomputable def lossGradOracle {d : ℕ} (L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) :
    ℕ → (Fin d → ℝ) → (Fin d → ℝ) :=
  fun s θ i ↦ gradient (L s) (WithLp.toLp 2 θ) i

/-- Definitional unfolding of `lossGradOracle`. -/
theorem lossGradOracle_def {d : ℕ} (L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) :
    lossGradOracle L = fun s θ i ↦ gradient (L s) (WithLp.toLp 2 θ) i := rfl

@[simp, grind =] theorem lossGradOracle_apply {d : ℕ} (L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ℕ) (θ : Fin d → ℝ) (i : Fin d) :
    lossGradOracle L s θ i = gradient (L s) (WithLp.toLp 2 θ) i := rfl

/-- `1`-based sequence of `EuclideanSpace ℝ (Fin d)` iterates `t ↦ θ_t` produced by unprojected
`focusOcoRollout` starting from `θ₁` on loss sequence `L` (so `focusOcoTraj cfg L θ₁ t` is
`θ_t` for `1 ≤ t`, and `θ₁` at `t = 0`). -/
@[expose] noncomputable def focusOcoTraj {d : ℕ} (cfg : FocusParams)
    (L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (focusOcoRollout cfg (lossGradOracle L) (t - 1) θ₁).params

/-- Definitional unfolding of `focusOcoTraj`. -/
theorem focusOcoTraj_def {d : ℕ} (cfg : FocusParams)
    (L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    focusOcoTraj cfg L θ₁ t =
      WithLp.toLp 2 (focusOcoRollout cfg (lossGradOracle L) (t - 1) θ₁).params := rfl

@[simp, grind =] theorem focusOcoTraj_apply {d : ℕ} (cfg : FocusParams)
    (L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    focusOcoTraj cfg L θ₁ t =
      WithLp.toLp 2 (focusOcoRollout cfg (lossGradOracle L) (t - 1) θ₁).params := rfl

@[grind =] theorem focusOcoTraj_zero {d : ℕ} (cfg : FocusParams)
    (L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) :
    focusOcoTraj cfg L θ₁ 0 = θ₁ := by
  simp

@[grind =] theorem focusOcoTraj_one {d : ℕ} (cfg : FocusParams)
    (L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) :
    focusOcoTraj cfg L θ₁ 1 = θ₁ := by
  simp

theorem focusOcoTraj_succ {d : ℕ} (cfg : FocusParams)
    (L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    focusOcoTraj cfg L θ₁ (k + 1) =
      WithLp.toLp 2 (focusOcoRollout cfg (lossGradOracle L) k θ₁).params := by
  rw [focusOcoTraj_apply cfg L θ₁ (k + 1), Nat.add_sub_cancel]

/-- `1`-based sequence of `EuclideanSpace ℝ (Fin d)` iterates `t ↦ θ_t` produced by box-projected
`projectedFocusOcoRollout` onto `[a, b]` starting from `θ₁` on loss sequence `L`. -/
@[expose] noncomputable def projectedFocusOcoTraj {d : ℕ} (cfg : FocusParams) (a b : Fin d → ℝ)
    (L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (projectedFocusOcoRollout cfg a b (lossGradOracle L) (t - 1) θ₁).params

/-- Definitional unfolding of `projectedFocusOcoTraj`. -/
theorem projectedFocusOcoTraj_def {d : ℕ} (cfg : FocusParams) (a b : Fin d → ℝ)
    (L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    projectedFocusOcoTraj cfg a b L θ₁ t =
      WithLp.toLp 2 (projectedFocusOcoRollout cfg a b (lossGradOracle L) (t - 1) θ₁).params :=
  rfl

@[simp, grind =] theorem projectedFocusOcoTraj_apply {d : ℕ} (cfg : FocusParams) (a b : Fin d → ℝ)
    (L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    projectedFocusOcoTraj cfg a b L θ₁ t =
      WithLp.toLp 2 (projectedFocusOcoRollout cfg a b (lossGradOracle L) (t - 1) θ₁).params :=
  rfl

@[grind =] theorem projectedFocusOcoTraj_zero {d : ℕ} (cfg : FocusParams) (a b : Fin d → ℝ)
    (L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) :
    projectedFocusOcoTraj cfg a b L θ₁ 0 = θ₁ := by
  simp

@[grind =] theorem projectedFocusOcoTraj_one {d : ℕ} (cfg : FocusParams) (a b : Fin d → ℝ)
    (L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) :
    projectedFocusOcoTraj cfg a b L θ₁ 1 = θ₁ := by
  simp

theorem projectedFocusOcoTraj_succ {d : ℕ} (cfg : FocusParams) (a b : Fin d → ℝ)
    (L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    projectedFocusOcoTraj cfg a b L θ₁ (k + 1) =
      WithLp.toLp 2 (projectedFocusOcoRollout cfg a b (lossGradOracle L) k θ₁).params := by
  rw [projectedFocusOcoTraj_apply cfg a b L θ₁ (k + 1), Nat.add_sub_cancel]

/-- Feasibility invariance of `projectedFocusOcoTraj`: whenever `θ₁ ∈ [a, b]`, every iterate
`projectedFocusOcoTraj cfg a b L θ₁ t` lies in `[a, b]`. -/
theorem projectedFocusOcoTraj_mem {d : ℕ} (cfg : FocusParams) {a b : Fin d → ℝ}
    (L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) {θ₁ : EuclideanSpace ℝ (Fin d)}
    (hθ₁ : ∀ i : Fin d, a i ≤ θ₁ i ∧ θ₁ i ≤ b i) (t : ℕ) (i : Fin d) :
    a i ≤ projectedFocusOcoTraj cfg a b L θ₁ t i ∧
      projectedFocusOcoTraj cfg a b L θ₁ t i ≤ b i := by
  have hab : ∀ j : Fin d, a j ≤ b j := fun j ↦ (hθ₁ j).1.trans (hθ₁ j).2
  cases t with
  | zero => simpa using hθ₁ i
  | succ k =>
    cases k with
    | zero => simpa using hθ₁ i
    | succ m =>
      rw [projectedFocusOcoTraj_succ]
      exact projectedFocusOcoRollout_mem cfg hab (lossGradOracle L) (Nat.succ_ne_zero m) θ₁ i

/-- `1`-based sequence of `EuclideanSpace ℝ (Fin d)` iterates `t ↦ θ_t` produced by
diagonal-weighted projected `convexProjectedFocusOcoRollout` onto `F` starting from `θ₁` on loss
sequence `L`. -/
@[expose] noncomputable def convexProjectedFocusOcoTraj {d : ℕ} (cfg : FocusParams)
    (F : Set (EuclideanSpace ℝ (Fin d)))
    (L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (convexProjectedFocusOcoRollout cfg F (lossGradOracle L) (t - 1) θ₁).params

/-- Definitional unfolding of `convexProjectedFocusOcoTraj`. -/
theorem convexProjectedFocusOcoTraj_def {d : ℕ} (cfg : FocusParams)
    (F : Set (EuclideanSpace ℝ (Fin d)))
    (L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    convexProjectedFocusOcoTraj cfg F L θ₁ t =
      WithLp.toLp 2
        (convexProjectedFocusOcoRollout cfg F (lossGradOracle L) (t - 1) θ₁).params := rfl

@[simp, grind =] theorem convexProjectedFocusOcoTraj_apply {d : ℕ} (cfg : FocusParams)
    (F : Set (EuclideanSpace ℝ (Fin d)))
    (L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    convexProjectedFocusOcoTraj cfg F L θ₁ t =
      WithLp.toLp 2
        (convexProjectedFocusOcoRollout cfg F (lossGradOracle L) (t - 1) θ₁).params := rfl

@[grind =] theorem convexProjectedFocusOcoTraj_zero {d : ℕ} (cfg : FocusParams)
    (F : Set (EuclideanSpace ℝ (Fin d)))
    (L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) :
    convexProjectedFocusOcoTraj cfg F L θ₁ 0 = θ₁ := by
  simp

@[grind =] theorem convexProjectedFocusOcoTraj_one {d : ℕ} (cfg : FocusParams)
    (F : Set (EuclideanSpace ℝ (Fin d)))
    (L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) :
    convexProjectedFocusOcoTraj cfg F L θ₁ 1 = θ₁ := by
  simp

theorem convexProjectedFocusOcoTraj_succ {d : ℕ} (cfg : FocusParams)
    (F : Set (EuclideanSpace ℝ (Fin d)))
    (L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    convexProjectedFocusOcoTraj cfg F L θ₁ (k + 1) =
      WithLp.toLp 2
        (convexProjectedFocusOcoRollout cfg F (lossGradOracle L) k θ₁).params := by
  rw [convexProjectedFocusOcoTraj_apply cfg F L θ₁ (k + 1), Nat.add_sub_cancel]

/-- Feasibility invariance of `convexProjectedFocusOcoTraj`: on any compact convex (or compact)
set `F`, whenever `θ₁ ∈ F`, every iterate `convexProjectedFocusOcoTraj cfg F L θ₁ t` lies in `F`. -/
theorem convexProjectedFocusOcoTraj_mem {d : ℕ} (cfg : FocusParams)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hcompact : IsCompact F)
    (L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) {θ₁ : EuclideanSpace ℝ (Fin d)} (hθ₁ : θ₁ ∈ F)
    (t : ℕ) :
    convexProjectedFocusOcoTraj cfg F L θ₁ t ∈ F := by
  cases t with
  | zero => simpa using hθ₁
  | succ k =>
    cases k with
    | zero => simpa using hθ₁
    | succ m =>
      rw [convexProjectedFocusOcoTraj_succ]
      exact convexProjectedFocusOcoRollout_mem cfg hcompact ⟨θ₁, hθ₁⟩ (lossGradOracle L)
        (Nat.succ_ne_zero m) θ₁

end OcoTrajectories

/-! ### Appendix C supporting lemmas (Lemma C.1 and Lemma C.2) -/

section SupportingLemmas

/-- Supporting-hyperplane inequality on `EuclideanSpace ℝ (Fin d)`: if `f` is convex on
`Set.univ` and differentiable at `x`, then for all `y`,
`f y ≥ f x + ∑ i : Fin d, gradient f x i * (y i - x i)`. -/
theorem convex_sub_le_inner_gradient {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {x : EuclideanSpace ℝ (Fin d)} (hd : DifferentiableAt ℝ f x)
    (y : EuclideanSpace ℝ (Fin d)) :
    f x + ∑ i : Fin d, gradient f x i * (y i - x i) ≤ f y := by
  have hle := sub_le_sum_gradient_mul hf hd y
  have hneg : ∑ i : Fin d, gradient f x i * (y i - x i) =
      -∑ i : Fin d, gradient f x i * (x i - y i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  linarith

private lemma abs_focusBeta1_convexComb_le (cfg : FocusParams) (hcfg : cfg.IsAdmissible)
    (t : ℕ) {m g G : ℝ} (hm : |m| ≤ G) (hg : |g| ≤ G) :
    |focusBeta1At cfg t * m + (1 - focusBeta1At cfg t) * g| ≤ G := by
  set β1 := focusBeta1At cfg t
  have hβ1_0 : 0 ≤ β1 := focusBeta1At_nonneg hcfg.beta1_nonneg hcfg.lambdaBeta_nonneg t
  have hβ1_1 : 0 ≤ 1 - β1 := sub_nonneg.mpr (focusBeta1At_lt_one hcfg t).le
  calc |β1 * m + (1 - β1) * g|
      ≤ |β1 * m| + |(1 - β1) * g| := abs_add_le _ _
    _ = β1 * |m| + (1 - β1) * |g| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hβ1_0, abs_of_nonneg hβ1_1]
    _ ≤ β1 * G + (1 - β1) * G := by gcongr
    _ = G := by ring

/-- Coordinatewise momentum envelope `|m_{n,i}| ≤ G` along a `focusRollout` from
`FocusState.init θ₁` whenever `|g_{k,i}| ≤ G` for `1 ≤ k ≤ n`. -/
theorem abs_focusRollout_init_firstMoment_le {ι : Type*} (cfg : FocusParams) (ω : ι → ℝ)
    (ηSeq : ℕ → ℝ) (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (n : ℕ) (θ₁ : ι → ℝ) (i : ι) (G : ℝ)
    (hcfg : cfg.IsAdmissible) (hG0 : 0 ≤ G)
    (hG : ∀ k, 1 ≤ k → k ≤ n →
      |grad k (focusRollout cfg ω ηSeq grad (k - 1) (FocusState.init θ₁)).params i| ≤ G) :
    |(focusRollout cfg ω ηSeq grad n (FocusState.init θ₁)).firstMoment i| ≤ G := by
  induction n with
  | zero => simpa using hG0
  | succ n ih =>
    rw [focusRollout_succ, focusStep_firstMoment, focusRollout_step, FocusState.init_step,
      Nat.zero_add]
    have hih := ih (fun k hk1 hkn ↦ hG k hk1 (Nat.le_succ_of_le hkn))
    have hstep := hG (n + 1) (Nat.succ_pos n) (le_refl (n + 1))
    simp only [Nat.add_sub_cancel] at hstep
    exact abs_focusBeta1_convexComb_le cfg hcfg (n + 1) hih hstep

/-- Coordinatewise momentum envelope `|m_{n,i}| ≤ G` along a box-projected FOCUS rollout
`projectedFocusRollout` from `FocusState.init θ₁` whenever `|g_{k,i}| ≤ G` for `1 ≤ k ≤ n`. -/
theorem abs_projectedFocusRollout_init_firstMoment_le {ι : Type*} (cfg : FocusParams)
    (a b ω : ι → ℝ) (ηSeq : ℕ → ℝ) (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (n : ℕ) (θ₁ : ι → ℝ)
    (i : ι) (G : ℝ) (hcfg : cfg.IsAdmissible) (hG0 : 0 ≤ G)
    (hG : ∀ k, 1 ≤ k → k ≤ n →
      |grad k (projectedFocusRollout cfg a b ω ηSeq grad (k - 1)
        (FocusState.init θ₁)).params i| ≤ G) :
    |(projectedFocusRollout cfg a b ω ηSeq grad n (FocusState.init θ₁)).firstMoment i| ≤ G := by
  induction n with
  | zero => simpa using hG0
  | succ n ih =>
    rw [projectedFocusRollout_succ, projectedFocusStep_firstMoment, focusStep_firstMoment,
      projectedFocusRollout_step, FocusState.init_step, Nat.zero_add]
    have hih := ih (fun k hk1 hkn ↦ hG k hk1 (Nat.le_succ_of_le hkn))
    have hstep := hG (n + 1) (Nat.succ_pos n) (le_refl (n + 1))
    simp only [Nat.add_sub_cancel] at hstep
    exact abs_focusBeta1_convexComb_le cfg hcfg (n + 1) hih hstep

/-- Coordinatewise momentum envelope `|m_{n,i}| ≤ G` along a general convex-projected FOCUS
rollout `convexProjectedFocusRollout` from `FocusState.init θ₁` whenever `|g_{k,i}| ≤ G` for
`1 ≤ k ≤ n`. -/
theorem abs_convexProjectedFocusRollout_init_firstMoment_le {d : ℕ} (cfg : FocusParams)
    (F : Set (EuclideanSpace ℝ (Fin d))) (ω : Fin d → ℝ) (ηSeq : ℕ → ℝ)
    (grad : ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (n : ℕ) (θ₁ : Fin d → ℝ) (i : Fin d) (G : ℝ)
    (hcfg : cfg.IsAdmissible) (hG0 : 0 ≤ G)
    (hG : ∀ k, 1 ≤ k → k ≤ n →
      |grad k (convexProjectedFocusRollout cfg F ω ηSeq grad (k - 1)
        (FocusState.init θ₁)).params i| ≤ G) :
    |(convexProjectedFocusRollout cfg F ω ηSeq grad n (FocusState.init θ₁)).firstMoment i| ≤
      G := by
  induction n with
  | zero => simpa using hG0
  | succ n ih =>
    rw [convexProjectedFocusRollout_succ, convexProjectedFocusStep_firstMoment,
      focusStep_firstMoment, convexProjectedFocusRollout_step, FocusState.init_step,
      Nat.zero_add]
    have hih := ih (fun k hk1 hkn ↦ hG k hk1 (Nat.le_succ_of_le hkn))
    have hstep := hG (n + 1) (Nat.succ_pos n) (le_refl (n + 1))
    simp only [Nat.add_sub_cancel] at hstep
    exact abs_focusBeta1_convexComb_le cfg hcfg (n + 1) hih hstep

end SupportingLemmas

/-! ### Preconditioning weights and regret upper-bound expressions -/

section RegretBoundDefs

/-- Effective diagonal preconditioning weight `w_{t,i} = |m_{t,i}| / (2 * η_t * (1 - β_{1,t}))`
appearing in the FOCUS telescoping analysis at step `t ≥ 1`. -/
@[expose] noncomputable def focusPrecondWeight (cfg : FocusParams) (m : ℕ → ℝ) (t : ℕ) : ℝ :=
  |m t| / (2 * focusOcoStepSize cfg t * (1 - focusBeta1At cfg t))

/-- Definitional unfolding of `focusPrecondWeight`. -/
theorem focusPrecondWeight_def :
    focusPrecondWeight = fun (cfg : FocusParams) (m : ℕ → ℝ) (t : ℕ) ↦
      |m t| / (2 * focusOcoStepSize cfg t * (1 - focusBeta1At cfg t)) := rfl

@[simp, grind =] theorem focusPrecondWeight_apply (cfg : FocusParams) (m : ℕ → ℝ) (t : ℕ) :
    focusPrecondWeight cfg m t =
      |m t| / (2 * focusOcoStepSize cfg t * (1 - focusBeta1At cfg t)) := rfl

/-- Nonnegativity of `focusPrecondWeight cfg m t` under admissible hyperparameters. -/
theorem focusPrecondWeight_nonneg (cfg : FocusParams) (hcfg : cfg.IsAdmissible) (m : ℕ → ℝ)
    (t : ℕ) : 0 ≤ focusPrecondWeight cfg m t := by
  rw [focusPrecondWeight_apply]
  have hη : 0 ≤ focusOcoStepSize cfg t := focusOcoStepSize_nonneg hcfg.lr_pos.le t
  have hβ : 0 ≤ 1 - focusBeta1At cfg t := sub_nonneg.mpr (focusBeta1At_lt_one hcfg t).le
  positivity

/-- Nominal `O(√T)` static regret upper-bound expression for FOCUS obtained by telescoping the
diagonal preconditioning weights. -/
@[expose] noncomputable def focusClaimedRegretBound (cfg : FocusParams) (d : ℕ)
    (GInf D DInf : ℝ) (T : ℕ) : ℝ :=
  GInf * (D ^ 2 + (d : ℝ) * DInf ^ 2 * Real.sqrt T) / (2 * cfg.lr * (1 - cfg.beta1)) +
    (cfg.beta1 * cfg.lambdaBeta * (d : ℝ) / (1 - cfg.lambdaBeta) +
      |cfg.gamma| * cfg.lambdaGamma * (d : ℝ) / (1 - cfg.lambdaGamma)) *
        (GInf * DInf / (1 - cfg.beta1)) +
    GInf * cfg.lr * (d : ℝ) * Real.sqrt T / (1 - cfg.beta1) * (1 + |cfg.gamma|) ^ 2

/-- Definitional unfolding of `focusClaimedRegretBound`. -/
theorem focusClaimedRegretBound_def (cfg : FocusParams) (d : ℕ) (GInf D DInf : ℝ) (T : ℕ) :
    focusClaimedRegretBound cfg d GInf D DInf T =
      GInf * (D ^ 2 + (d : ℝ) * DInf ^ 2 * Real.sqrt T) / (2 * cfg.lr * (1 - cfg.beta1)) +
        (cfg.beta1 * cfg.lambdaBeta * (d : ℝ) / (1 - cfg.lambdaBeta) +
          |cfg.gamma| * cfg.lambdaGamma * (d : ℝ) / (1 - cfg.lambdaGamma)) *
            (GInf * DInf / (1 - cfg.beta1)) +
        GInf * cfg.lr * (d : ℝ) * Real.sqrt T / (1 - cfg.beta1) * (1 + |cfg.gamma|) ^ 2 := rfl

/-- Total-variation repaired static regret bound replacing `G_∞ √T / (2 η (1 - β₁))` in the
first term with the realized initial weight plus cumulative positive variation `V` of
`focusPrecondWeight`. -/
@[expose] noncomputable def focusVariationRegretBound (cfg : FocusParams) (d : ℕ)
    (GInf D DInf V : ℝ) (T : ℕ) : ℝ :=
  (GInf * D ^ 2 / (2 * cfg.lr * (1 - cfg.beta1)) + DInf ^ 2 * V) +
    (cfg.beta1 * cfg.lambdaBeta * (d : ℝ) / (1 - cfg.lambdaBeta) +
      |cfg.gamma| * cfg.lambdaGamma * (d : ℝ) / (1 - cfg.lambdaGamma)) *
        (GInf * DInf / (1 - cfg.beta1)) +
    GInf * cfg.lr * (d : ℝ) * Real.sqrt T / (1 - cfg.beta1) * (1 + |cfg.gamma|) ^ 2

/-- Definitional unfolding of `focusVariationRegretBound`. -/
theorem focusVariationRegretBound_def (cfg : FocusParams) (d : ℕ)
    (GInf D DInf V : ℝ) (T : ℕ) :
    focusVariationRegretBound cfg d GInf D DInf V T =
      (GInf * D ^ 2 / (2 * cfg.lr * (1 - cfg.beta1)) + DInf ^ 2 * V) +
        (cfg.beta1 * cfg.lambdaBeta * (d : ℝ) / (1 - cfg.lambdaBeta) +
          |cfg.gamma| * cfg.lambdaGamma * (d : ℝ) / (1 - cfg.lambdaGamma)) *
            (GInf * DInf / (1 - cfg.beta1)) +
        GInf * cfg.lr * (d : ℝ) * Real.sqrt T / (1 - cfg.beta1) * (1 + |cfg.gamma|) ^ 2 := rfl

/-- Unconditional repaired regret upper bound for FOCUS without assuming monotonicity of
`focusPrecondWeight`, replacing `√T` in the first term by `∑ t ∈ Finset.Icc 2 T, √t`. -/
@[expose] noncomputable def focusUnconditionalRegretBound (cfg : FocusParams) (d : ℕ)
    (GInf D DInf : ℝ) (T : ℕ) : ℝ :=
  GInf * (D ^ 2 + (d : ℝ) * DInf ^ 2 * ∑ t ∈ Finset.Icc 2 T, Real.sqrt t) /
      (2 * cfg.lr * (1 - cfg.beta1)) +
    (cfg.beta1 * cfg.lambdaBeta * (d : ℝ) / (1 - cfg.lambdaBeta) +
      |cfg.gamma| * cfg.lambdaGamma * (d : ℝ) / (1 - cfg.lambdaGamma)) *
        (GInf * DInf / (1 - cfg.beta1)) +
    GInf * cfg.lr * (d : ℝ) * Real.sqrt T / (1 - cfg.beta1) * (1 + |cfg.gamma|) ^ 2

/-- Definitional unfolding of `focusUnconditionalRegretBound`. -/
theorem focusUnconditionalRegretBound_def (cfg : FocusParams) (d : ℕ)
    (GInf D DInf : ℝ) (T : ℕ) :
    focusUnconditionalRegretBound cfg d GInf D DInf T =
      GInf * (D ^ 2 + (d : ℝ) * DInf ^ 2 * ∑ t ∈ Finset.Icc 2 T, Real.sqrt t) /
          (2 * cfg.lr * (1 - cfg.beta1)) +
        (cfg.beta1 * cfg.lambdaBeta * (d : ℝ) / (1 - cfg.lambdaBeta) +
          |cfg.gamma| * cfg.lambdaGamma * (d : ℝ) / (1 - cfg.lambdaGamma)) *
            (GInf * DInf / (1 - cfg.beta1)) +
        GInf * cfg.lr * (d : ℝ) * Real.sqrt T / (1 - cfg.beta1) * (1 + |cfg.gamma|) ^ 2 := rfl

/-- For every horizon `T ≠ 1`, the claimed bound `focusClaimedRegretBound` is dominated by the
unconditional bound `focusUnconditionalRegretBound`. -/
theorem focusClaimedRegretBound_le_unconditional_of_ne_one
    (cfg : FocusParams) (hcfg : cfg.IsAdmissible) (d : ℕ) {GInf D DInf : ℝ}
    (hG0 : 0 ≤ GInf) {T : ℕ} (hT : T ≠ 1) :
    focusClaimedRegretBound cfg d GInf D DInf T ≤
      focusUnconditionalRegretBound cfg d GInf D DInf T := by
  rw [focusClaimedRegretBound_def, focusUnconditionalRegretBound_def]
  have hden_pos : 0 < 2 * cfg.lr * (1 - cfg.beta1) :=
    mul_pos (mul_pos two_pos hcfg.lr_pos) (sub_pos.mpr hcfg.beta1_lt_one)
  have hsqrt_le : Real.sqrt T ≤ ∑ t ∈ Finset.Icc 2 T, Real.sqrt t := by
    rcases Nat.lt_trichotomy T 1 with hlt | rfl | hgt
    · obtain rfl : T = 0 := by omega
      simp
    · exact absurd rfl hT
    · exact Finset.single_le_sum (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_Icc.mpr ⟨hgt, le_rfl⟩)
  have hnum :
      GInf * (D ^ 2 + (d : ℝ) * DInf ^ 2 * Real.sqrt T) ≤
        GInf * (D ^ 2 + (d : ℝ) * DInf ^ 2 * ∑ t ∈ Finset.Icc 2 T, Real.sqrt t) := by
    gcongr
  have hdiv :
      GInf * (D ^ 2 + (d : ℝ) * DInf ^ 2 * Real.sqrt T) / (2 * cfg.lr * (1 - cfg.beta1)) ≤
        GInf * (D ^ 2 + (d : ℝ) * DInf ^ 2 * ∑ t ∈ Finset.Icc 2 T, Real.sqrt t) /
          (2 * cfg.lr * (1 - cfg.beta1)) :=
    div_le_div_of_nonneg_right hnum hden_pos.le
  linarith

end RegretBoundDefs

end Papers.arxiv_2501_12243

end
