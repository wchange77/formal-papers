module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bo Lin, Erick Delage, and Timothy C. Y. Chan, "Conformal Inverse Optimization",
arXiv:2402.01489 (NeurIPS 2024 preprint), https://arxiv.org/abs/2402.01489.
Original paper copyright (c) 2024 Bo Lin, Erick Delage, and Timothy C. Y. Chan, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Statistics.Nonparametric.DescendingOrderStatistic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2402_01489.Defs

/-!
# Calibration Problem Reformulation for Conformal Inverse Optimization

This module formalizes the exact decomposition and quantile reformulation of the conformal inverse
optimization calibration problem over spherical cap uncertainty sets, together with the boundary
cases at $\gamma = 0$ and $\gamma > |\kappa| / (|\kappa| + 1)$ and an exact characterization of
the unit-ball relaxation.

## Main declarations

* `Papers.arxiv_2402_01489.ForwardProblem.CalibExtFeasible` and
  `Papers.arxiv_2402_01489.ForwardProblem.CalibMasterFeasible`: extensive big-$M$ and decoupled
  master reformulations of the calibration problem in terms of $c = \cos \alpha \in [-1, 1]$ and
  binary selection indicators $y : \kappa \to \mathrm{Bool}$.
* `Papers.arxiv_2402_01489.ForwardProblem.calibFeasible_iff_exists_calibExtFeasible`,
  `ForwardProblem.exists_calibExtFeasible_iff_calibMasterFeasible`,
  `ForwardProblem.calibFeasible_iff_exists_calibMasterFeasible`, and
  `ForwardProblem.exists_calibMasterFeasible_iff_le_descOrderStat`: equivalence chain reducing
  calibration feasibility to a lower bound on the $\tau$-th largest unit-sphere conformity score,
  where $\tau = \lceil \gamma (|\kappa| + 1) \rceil$.
* `Papers.arxiv_2402_01489.ForwardProblem.calibAngle`,
  `ForwardProblem.calibFeasible_iff_calibAngle_le`,
  `ForwardProblem.calibAngle_isCalibOptimal`, and
  `ForwardProblem.isCalibOptimal_iff_eq_calibAngle`: exact closed-form calibration half-angle
  $\arccos(\Gamma_\tau(\{c_k\}))$ using unit-sphere conformity scores, proving both optimality
  and uniqueness on $0 < \gamma \le |\kappa| / (|\kappa| + 1)$.
* `Papers.arxiv_2402_01489.ForwardProblem.isCalibOptimal_zero`,
  `ForwardProblem.isCalibOptimal_zero_iff`, and `ForwardProblem.not_calibFeasible_of_gt`: boundary
  characterizations showing $\alpha = 0$ is uniquely optimal at $\gamma = 0$ and that calibration
  is infeasible whenever $\gamma > |\kappa| / (|\kappa| + 1)$.
* `Papers.arxiv_2402_01489.ForwardProblem.relaxedCalibAngle`,
  `ForwardProblem.relaxedConformityScore_eq_max_zero`,
  `ForwardProblem.relaxedCalibAngle_eq_calibAngle_of_nonneg`,
  `ForwardProblem.relaxedCalibAngle_isCalibOptimal_of_nonneg`, and
  `ForwardProblem.not_calibFeasible_relaxedCalibAngle_of_neg`: exact identity
  `relaxedConformityScore = max 0 conformityScore`, establishing that the unit-ball relaxation
  recovers the optimal calibration angle if and only if the $\tau$-th largest unit-sphere
  conformity score is nonnegative.
* `Papers.arxiv_2402_01489.counterexampleProblem`, `counterexampleThetaBar`, and
  `exists_counterexample_relaxed_calibAngle_infeasible`: concrete 1-dimensional linear forward
  problem on $[0, 1]$ exhibiting strict infeasibility of the unit-ball relaxed calibration angle
  at $\gamma = 1 / 2$ and infeasibility of calibration at $\gamma = 1$.

## Source correspondence

Formalizes `paper.tex` (`arXiv:2402.01489`):

* Section 3.1 (`subsec:cio_method`): calibration problem (`prob:calib`, Eq. (10)) and Theorem 1
  (`thm:cali_reform_cone`).
* Appendix B.3 (Proof of Theorem `thm:cali_reform_cone`, lines 1132–1193): extensive formulation
  (`prob:cali_ext`), master problem (`prob:cali_master`), and single-point conformity subproblem
  (`prob:max_cos`).

## Formalization Notes

* Documented in `README.md#formalization-notes` (Theorem 1 / `thm:cali_reform_cone` and
  Appendix B.3): the paper states the calibration solution using the unit-ball relaxed conformity
  scores (`‖θ_k‖_2 ≤ 1`) and asserts that the maximum always occurs at `‖θ_k‖_2 = 1`. Because
  `θ_k = 0` is always inverse feasible whenever `xHat k ∈ feasible (u k)`, every negative
  unit-sphere conformity score is clamped to `0` under the unit-ball relaxation. When the
  $\tau$-th largest unit-sphere conformity score is negative, the unit-ball formula returns
  `π / 2`, which is strictly smaller than the unique optimal angle and infeasible for the
  calibration problem (`exists_counterexample_relaxed_calibAngle_infeasible`). Moreover,
  `thm:cali_reform_cone` states $\gamma \in [0, 1]$ without excluding $\gamma = 0$ (where
  $\alpha = 0$ is optimal) or $\gamma > |\kappa| / (|\kappa| + 1)$ (where calibration is
  infeasible).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_01489

/-! ### Extensive and Master Calibration Reformulations -/

section Reformulation

variable {d : ℕ} {X U : Type*} (P : ForwardProblem d X U)

/-- Feasibility of `(c, θ, y)` for the extensive big-$M$ calibration reformulation with
threshold count `τ`, cosine variable `c ∈ [-1, 1]`, unit inverse-feasible parameters
`θ k ∈ P.invFeasSet (xHat k) (u k)`, and binary selection indicators `y : κ → Bool`. -/
def ForwardProblem.CalibExtFeasible {κ : Type*}
    (θBar : EuclideanSpace ℝ (Fin d)) (xHat : κ → X) (u : κ → U) (τ : ℕ)
    (c : ℝ) (θ : κ → EuclideanSpace ℝ (Fin d)) (y : κ → Bool) : Prop :=
  -1 ≤ c ∧ c ≤ 1 ∧
    (∀ k, θ k ∈ P.invFeasSet (xHat k) (u k)) ∧
    (∀ k, c + 2 * ((if y k then (1 : ℝ) else 0) - 1) ≤ inner ℝ (θ k) θBar) ∧
    τ ≤ ({k : κ | y k = true} : Set κ).ncard

lemma ForwardProblem.calibExtFeasible_def {κ : Type*}
    (θBar : EuclideanSpace ℝ (Fin d)) (xHat : κ → X) (u : κ → U) (τ : ℕ)
    (c : ℝ) (θ : κ → EuclideanSpace ℝ (Fin d)) (y : κ → Bool) :
    P.CalibExtFeasible θBar xHat u τ c θ y =
      (-1 ≤ c ∧ c ≤ 1 ∧
        (∀ k, θ k ∈ P.invFeasSet (xHat k) (u k)) ∧
        (∀ k, c + 2 * ((if y k then (1 : ℝ) else 0) - 1) ≤ inner ℝ (θ k) θBar) ∧
        τ ≤ ({k : κ | y k = true} : Set κ).ncard) :=
  rfl

@[simp, grind =]
lemma ForwardProblem.calibExtFeasible_iff {κ : Type*}
    (θBar : EuclideanSpace ℝ (Fin d)) (xHat : κ → X) (u : κ → U) (τ : ℕ)
    (c : ℝ) (θ : κ → EuclideanSpace ℝ (Fin d)) (y : κ → Bool) :
    P.CalibExtFeasible θBar xHat u τ c θ y ↔
      -1 ≤ c ∧ c ≤ 1 ∧
        (∀ k, θ k ∈ P.invFeasSet (xHat k) (u k)) ∧
        (∀ k, c + 2 * ((if y k then (1 : ℝ) else 0) - 1) ≤ inner ℝ (θ k) θBar) ∧
        τ ≤ ({k : κ | y k = true} : Set κ).ncard :=
  Iff.rfl

/-- Feasibility of `(c, y)` for the decoupled master calibration problem with threshold count `τ`,
cosine variable `c ∈ [-1, 1]`, and selection indicator `y : κ → Bool` requiring `c ≤ c_k` for
each selected index `k` with `y k = true`, where `c_k` is the unit-sphere conformity score. -/
def ForwardProblem.CalibMasterFeasible {κ : Type*}
    (θBar : EuclideanSpace ℝ (Fin d)) (xHat : κ → X) (u : κ → U) (τ : ℕ)
    (c : ℝ) (y : κ → Bool) : Prop :=
  -1 ≤ c ∧ c ≤ 1 ∧
    (∀ k, y k = true → c ≤ P.conformityScore θBar (xHat k) (u k)) ∧
    τ ≤ ({k : κ | y k = true} : Set κ).ncard

lemma ForwardProblem.calibMasterFeasible_def {κ : Type*}
    (θBar : EuclideanSpace ℝ (Fin d)) (xHat : κ → X) (u : κ → U) (τ : ℕ)
    (c : ℝ) (y : κ → Bool) :
    P.CalibMasterFeasible θBar xHat u τ c y =
      (-1 ≤ c ∧ c ≤ 1 ∧
        (∀ k, y k = true → c ≤ P.conformityScore θBar (xHat k) (u k)) ∧
        τ ≤ ({k : κ | y k = true} : Set κ).ncard) :=
  rfl

@[simp, grind =]
lemma ForwardProblem.calibMasterFeasible_iff {κ : Type*}
    (θBar : EuclideanSpace ℝ (Fin d)) (xHat : κ → X) (u : κ → U) (τ : ℕ)
    (c : ℝ) (y : κ → Bool) :
    P.CalibMasterFeasible θBar xHat u τ c y ↔
      -1 ≤ c ∧ c ≤ 1 ∧
        (∀ k, y k = true → c ≤ P.conformityScore θBar (xHat k) (u k)) ∧
        τ ≤ ({k : κ | y k = true} : Set κ).ncard :=
  Iff.rfl

/-- When `‖θBar‖ = 1` and every inverse feasible set is nonempty, `CalibMasterFeasible` is
equivalent to the big-$M$ inequality form `c ≤ c_k - 2 (y_k - 1)`. -/
theorem ForwardProblem.calibMasterFeasible_iff_bigM {κ : Type*}
    {θBar : EuclideanSpace ℝ (Fin d)} {xHat : κ → X} {u : κ → U} {τ : ℕ}
    {c : ℝ} {y : κ → Bool} (hθBar : ‖θBar‖ = 1)
    (hne : ∀ k, (P.invFeasSet (xHat k) (u k)).Nonempty) :
    P.CalibMasterFeasible θBar xHat u τ c y ↔
      -1 ≤ c ∧ c ≤ 1 ∧
        (∀ k, c ≤ P.conformityScore θBar (xHat k) (u k) -
          2 * ((if y k then (1 : ℝ) else 0) - 1)) ∧
        τ ≤ ({k : κ | y k = true} : Set κ).ncard := by
  rw [P.calibMasterFeasible_iff]
  constructor
  · rintro ⟨hc1, hc2, hscore, hcard⟩
    refine ⟨hc1, hc2, fun k ↦ ?_, hcard⟩
    cases hy : y k
    · have hmem := (P.conformityScore_mem_Icc hθBar (hne k)).1
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith
    · simp only [↓reduceIte, sub_self, mul_zero, sub_zero]
      exact hscore k hy
  · rintro ⟨hc1, hc2, hbigM, hcard⟩
    refine ⟨hc1, hc2, fun k hy ↦ ?_, hcard⟩
    have hk := hbigM k
    simpa [hy] using hk

/-- For `α ∈ [0, π]` and unit center `‖θBar‖ = 1`, calibration feasibility at angle `α` is
equivalent to feasibility of the extensive big-$M$ formulation at `c = Real.cos α` and
`τ = Nat.ceil (γ * (Fintype.card κ + 1))`. -/
theorem ForwardProblem.calibFeasible_iff_exists_calibExtFeasible {κ : Type*} [Fintype κ]
    {θBar : EuclideanSpace ℝ (Fin d)} {xHat : κ → X} {u : κ → U} {γ α : ℝ}
    (h0 : 0 ≤ α) (hpi : α ≤ Real.pi) (hθBar : ‖θBar‖ = 1) :
    P.CalibFeasible θBar xHat u γ α ↔
      ∃ θ : κ → EuclideanSpace ℝ (Fin d), ∃ y : κ → Bool,
        P.CalibExtFeasible θBar xHat u
          (Nat.ceil (γ * ((Fintype.card κ : ℝ) + 1))) (Real.cos α) θ y := by
  classical
  rw [P.calibFeasible_iff]
  constructor
  · rintro ⟨-, -, θ, hθ, hcard⟩
    let y : κ → Bool := fun k ↦ decide (Real.cos α ≤ inner ℝ (θ k) θBar)
    refine ⟨θ, y, Real.neg_one_le_cos α, Real.cos_le_one α, hθ, fun k ↦ ?_, ?_⟩
    · by_cases hk : Real.cos α ≤ inner ℝ (θ k) θBar
      · simp only [y, hk, decide_true, ↓reduceIte, sub_self, mul_zero, add_zero]
      · have hcs := abs_real_inner_le_norm (θ k) θBar
        rw [(P.mem_invFeasSet_iff.mp (hθ k)).2, hθBar, mul_one] at hcs
        have hlow : -1 ≤ inner ℝ (θ k) θBar := (abs_le.mp hcs).1
        have hcos_le : Real.cos α ≤ 1 := Real.cos_le_one α
        simp only [y, hk, decide_false, Bool.false_eq_true, ↓reduceIte]
        linarith
    · rw [Nat.ceil_le]
      have hset : ({k : κ | y k = true} : Set κ) = {k : κ | θ k ∈ sphericalCap θBar α} := by
        ext k
        simp only [y, Set.mem_ofPred_eq, decide_eq_true_eq, mem_sphericalCap_iff,
          (P.mem_invFeasSet_iff.mp (hθ k)).2, true_and]
      rwa [hset]
  · rintro ⟨θ, y, -, -, hθ, hbigM, hcard⟩
    refine ⟨h0, hpi, θ, hθ, ?_⟩
    have hsub : {k : κ | y k = true} ⊆ {k : κ | θ k ∈ sphericalCap θBar α} := by
      intro k hk
      rw [Set.mem_ofPred_eq] at hk
      rw [Set.mem_ofPred_eq, mem_sphericalCap_iff]
      refine ⟨(P.mem_invFeasSet_iff.mp (hθ k)).2, ?_⟩
      have hlin := hbigM k
      simpa [hk] using hlin
    have hle :
        Nat.ceil (γ * ((Fintype.card κ : ℝ) + 1)) ≤
          ({k : κ | θ k ∈ sphericalCap θBar α} : Set κ).ncard :=
      hcard.trans (Set.ncard_le_ncard hsub (Set.toFinite _))
    exact Nat.ceil_le.mp hle

/-- For a fixed indicator `y` and unit center `‖θBar‖ = 1` with all inverse feasible sets
nonempty, there exists an inverse-feasible parameter choice `θ` making `(c, θ, y)` extensively
feasible if and only if `(c, y)` is feasible for the master problem. -/
theorem ForwardProblem.exists_calibExtFeasible_iff_calibMasterFeasible {κ : Type*}
    {θBar : EuclideanSpace ℝ (Fin d)} {xHat : κ → X} {u : κ → U} {τ : ℕ}
    {c : ℝ} {y : κ → Bool} (hθBar : ‖θBar‖ = 1)
    (hne : ∀ k, (P.invFeasSet (xHat k) (u k)).Nonempty) :
    (∃ θ : κ → EuclideanSpace ℝ (Fin d), P.CalibExtFeasible θBar xHat u τ c θ y) ↔
      P.CalibMasterFeasible θBar xHat u τ c y := by
  rw [P.calibMasterFeasible_iff]
  constructor
  · rintro ⟨θ, hc1, hc2, hθ, hbigM, hcard⟩
    refine ⟨hc1, hc2, fun k hy ↦ ?_, hcard⟩
    have hk := hbigM k
    have hcle : c ≤ inner ℝ (θ k) θBar := by simpa [hy] using hk
    exact hcle.trans (P.inner_le_conformityScore (hθ k))
  · rintro ⟨hc1, hc2, hscore, hcard⟩
    have hchoice :
        ∀ k, ∃ θk ∈ P.invFeasSet (xHat k) (u k),
          inner ℝ θk θBar = P.conformityScore θBar (xHat k) (u k) :=
      fun k ↦ P.exists_mem_invFeasSet_eq_conformityScore (hne k)
    choose θ hθ_mem hθ_eq using hchoice
    refine ⟨θ, hc1, hc2, hθ_mem, fun k ↦ ?_, hcard⟩
    cases hy : y k
    · have hcs := abs_real_inner_le_norm (θ k) θBar
      rw [(P.mem_invFeasSet_iff.mp (hθ_mem k)).2, hθBar, mul_one] at hcs
      have hlow : -1 ≤ inner ℝ (θ k) θBar := (abs_le.mp hcs).1
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith
    · simp only [↓reduceIte, sub_self, mul_zero, add_zero]
      rw [hθ_eq k]
      exact hscore k hy

/-- For `α ∈ [0, π]` and nonempty inverse feasible sets, calibration feasibility at angle `α` is
equivalent to existence of an indicator `y : κ → Bool` feasible for the master problem at
`c = Real.cos α` and `τ = Nat.ceil (γ * (Fintype.card κ + 1))`. -/
theorem ForwardProblem.calibFeasible_iff_exists_calibMasterFeasible {κ : Type*} [Fintype κ]
    {θBar : EuclideanSpace ℝ (Fin d)} {xHat : κ → X} {u : κ → U} {γ α : ℝ}
    (h0 : 0 ≤ α) (hpi : α ≤ Real.pi)
    (hne : ∀ k, (P.invFeasSet (xHat k) (u k)).Nonempty) :
    P.CalibFeasible θBar xHat u γ α ↔
      ∃ y : κ → Bool,
        P.CalibMasterFeasible θBar xHat u
          (Nat.ceil (γ * ((Fintype.card κ : ℝ) + 1))) (Real.cos α) y := by
  classical
  rw [P.calibFeasible_iff]
  constructor
  · rintro ⟨-, -, θ, hθ, hcard⟩
    let y : κ → Bool := fun k ↦ decide (Real.cos α ≤ inner ℝ (θ k) θBar)
    refine ⟨y, Real.neg_one_le_cos α, Real.cos_le_one α, fun k hy ↦ ?_, ?_⟩
    · have hk : Real.cos α ≤ inner ℝ (θ k) θBar := by
        simpa [y, decide_eq_true_eq] using hy
      exact hk.trans (P.inner_le_conformityScore (hθ k))
    · rw [Nat.ceil_le]
      have hset : ({k : κ | y k = true} : Set κ) = {k : κ | θ k ∈ sphericalCap θBar α} := by
        ext k
        simp only [y, Set.mem_ofPred_eq, decide_eq_true_eq, mem_sphericalCap_iff,
          (P.mem_invFeasSet_iff.mp (hθ k)).2, true_and]
      rwa [hset]
  · rintro ⟨y, -, -, hscore, hcard⟩
    have hchoice :
        ∀ k, ∃ θk ∈ P.invFeasSet (xHat k) (u k),
          inner ℝ θk θBar = P.conformityScore θBar (xHat k) (u k) :=
      fun k ↦ P.exists_mem_invFeasSet_eq_conformityScore (hne k)
    choose θ hθ_mem hθ_eq using hchoice
    refine ⟨h0, hpi, θ, hθ_mem, ?_⟩
    have hsub : {k : κ | y k = true} ⊆ {k : κ | θ k ∈ sphericalCap θBar α} := by
      intro k hk
      rw [Set.mem_ofPred_eq] at hk
      rw [Set.mem_ofPred_eq, mem_sphericalCap_iff]
      refine ⟨(P.mem_invFeasSet_iff.mp (hθ_mem k)).2, ?_⟩
      rw [hθ_eq k]
      exact hscore k hk
    have hle :
        Nat.ceil (γ * ((Fintype.card κ : ℝ) + 1)) ≤
          ({k : κ | θ k ∈ sphericalCap θBar α} : Set κ).ncard :=
      hcard.trans (Set.ncard_le_ncard hsub (Set.toFinite _))
    exact Nat.ceil_le.mp hle

/-- For `1 ≤ τ ≤ Fintype.card κ`, the master calibration problem admits a binary selection `y` at
level `c` if and only if `c ∈ [-1, 1]` and `c` is at most the `τ`-th largest unit-sphere
conformity score. -/
theorem ForwardProblem.exists_calibMasterFeasible_iff_le_descOrderStat {κ : Type*} [Fintype κ]
    {θBar : EuclideanSpace ℝ (Fin d)} {xHat : κ → X} {u : κ → U} {τ : ℕ} {c : ℝ}
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card κ) :
    (∃ y : κ → Bool, P.CalibMasterFeasible θBar xHat u τ c y) ↔
      -1 ≤ c ∧ c ≤ 1 ∧
        c ≤ ProbabilityTheory.descOrderStat
          (fun k ↦ P.conformityScore θBar (xHat k) (u k)) τ := by
  classical
  rw [ProbabilityTheory.le_descOrderStat_iff _ hτ1 hτn c]
  constructor
  · rintro ⟨y, hc1, hc2, hscore, hcard⟩
    refine ⟨hc1, hc2, hcard.trans (Set.ncard_le_ncard (fun k hk ↦ ?_) (Set.toFinite _))⟩
    exact hscore k (Set.mem_ofPred_eq.mp hk)
  · rintro ⟨hc1, hc2, hcard⟩
    let y : κ → Bool := fun k ↦ decide (c ≤ P.conformityScore θBar (xHat k) (u k))
    refine ⟨y, hc1, hc2, fun k hk ↦ ?_, ?_⟩
    · simpa [y, decide_eq_true_eq] using hk
    · have hset :
          ({k : κ | y k = true} : Set κ) =
            {k : κ | c ≤ P.conformityScore θBar (xHat k) (u k)} := by
        ext k
        simp [y]
      rwa [hset]

end Reformulation

/-! ### Exact Unit-Sphere Calibration Solution and Boundary Cases -/

section ExactCalibration

variable {d : ℕ} {X U : Type*} (P : ForwardProblem d X U)

/-- The exact unit-sphere calibration half-angle
$\arccos(\Gamma_\tau(\{c_k\}_{k \in \kappa}))$, where $c_k$ is the unit-sphere conformity score
and $\tau = \lceil \gamma (|\kappa| + 1) \rceil$. -/
def ForwardProblem.calibAngle {κ : Type*} [Fintype κ]
    (θBar : EuclideanSpace ℝ (Fin d)) (xHat : κ → X) (u : κ → U) (γ : ℝ) : ℝ :=
  Real.arccos
    (ProbabilityTheory.descOrderStat (fun k ↦ P.conformityScore θBar (xHat k) (u k))
      (Nat.ceil (γ * ((Fintype.card κ : ℝ) + 1))))

lemma ForwardProblem.calibAngle_def {κ : Type*} [Fintype κ]
    (θBar : EuclideanSpace ℝ (Fin d)) (xHat : κ → X) (u : κ → U) (γ : ℝ) :
    P.calibAngle θBar xHat u γ =
      Real.arccos
        (ProbabilityTheory.descOrderStat (fun k ↦ P.conformityScore θBar (xHat k) (u k))
          (Nat.ceil (γ * ((Fintype.card κ : ℝ) + 1)))) :=
  rfl

private lemma tau_bounds_of_pos_le {κ : Type*} [Fintype κ] {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ (Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) + 1)) :
    1 ≤ Nat.ceil (γ * ((Fintype.card κ : ℝ) + 1)) ∧
      Nat.ceil (γ * ((Fintype.card κ : ℝ) + 1)) ≤ Fintype.card κ := by
  have hden : 0 < (Fintype.card κ : ℝ) + 1 := by positivity
  refine ⟨Nat.ceil_pos.mpr (mul_pos hγ0 hden), Nat.ceil_le.mpr ?_⟩
  exact (mul_le_mul_of_nonneg_right hγ1 hden.le).trans_eq (div_mul_cancel₀ _ hden.ne')

private lemma ForwardProblem.descOrderStat_conformityScore_mem_Icc {κ : Type*} [Fintype κ]
    {θBar : EuclideanSpace ℝ (Fin d)} {xHat : κ → X} {u : κ → U} {τ : ℕ}
    (hθBar : ‖θBar‖ = 1) (hne : ∀ k, (P.invFeasSet (xHat k) (u k)).Nonempty)
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card κ) :
    ProbabilityTheory.descOrderStat (fun k ↦ P.conformityScore θBar (xHat k) (u k)) τ ∈
      Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨k₀, hk₀⟩ := ProbabilityTheory.descOrderStat_mem_range
    (fun k ↦ P.conformityScore θBar (xHat k) (u k)) hτ1 hτn
  rw [hk₀]
  exact P.conformityScore_mem_Icc hθBar (hne k₀)

/-- Under unit center `‖θBar‖ = 1`, nonempty inverse feasible sets, and
`0 < γ ≤ |κ| / (|κ| + 1)`, the cosine of `calibAngle` equals the `τ`-th largest unit-sphere
conformity score. -/
lemma ForwardProblem.cos_calibAngle {κ : Type*} [Fintype κ]
    {θBar : EuclideanSpace ℝ (Fin d)} {xHat : κ → X} {u : κ → U} {γ : ℝ}
    (hθBar : ‖θBar‖ = 1) (hne : ∀ k, (P.invFeasSet (xHat k) (u k)).Nonempty)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ (Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) + 1)) :
    Real.cos (P.calibAngle θBar xHat u γ) =
      ProbabilityTheory.descOrderStat (fun k ↦ P.conformityScore θBar (xHat k) (u k))
        (Nat.ceil (γ * ((Fintype.card κ : ℝ) + 1))) := by
  obtain ⟨hτ1, hτn⟩ := tau_bounds_of_pos_le hγ0 hγ1
  have hmem := P.descOrderStat_conformityScore_mem_Icc hθBar hne hτ1 hτn
  rw [P.calibAngle_def]
  exact Real.cos_arccos hmem.1 hmem.2

/-- Exact feasibility characterization: under `‖θBar‖ = 1`, nonempty inverse feasible sets, and
`0 < γ ≤ |κ| / (|κ| + 1)`, a half-angle `α` is feasible for calibration if and only if
`P.calibAngle θBar xHat u γ ≤ α` and `α ≤ Real.pi`. -/
theorem ForwardProblem.calibFeasible_iff_calibAngle_le {κ : Type*} [Fintype κ]
    {θBar : EuclideanSpace ℝ (Fin d)} {xHat : κ → X} {u : κ → U} {γ α : ℝ}
    (hθBar : ‖θBar‖ = 1) (hne : ∀ k, (P.invFeasSet (xHat k) (u k)).Nonempty)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ (Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) + 1)) :
    P.CalibFeasible θBar xHat u γ α ↔
      P.calibAngle θBar xHat u γ ≤ α ∧ α ≤ Real.pi := by
  obtain ⟨hτ1, hτn⟩ := tau_bounds_of_pos_le hγ0 hγ1
  have hcal_mem : P.calibAngle θBar xHat u γ ∈ Set.Icc 0 Real.pi := by
    rw [P.calibAngle_def]
    exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  constructor
  · intro hfeas
    have h0 : 0 ≤ α := (P.calibFeasible_iff _ _ _ _ _).mp hfeas |>.1
    have hpi : α ≤ Real.pi := (P.calibFeasible_iff _ _ _ _ _).mp hfeas |>.2.1
    rw [P.calibFeasible_iff_exists_calibMasterFeasible h0 hpi hne,
      P.exists_calibMasterFeasible_iff_le_descOrderStat hτ1 hτn] at hfeas
    have hcos : Real.cos α ≤ Real.cos (P.calibAngle θBar xHat u γ) := by
      rw [P.cos_calibAngle hθBar hne hγ0 hγ1]
      exact hfeas.2.2
    exact ⟨(Real.strictAntiOn_cos.le_iff_ge ⟨h0, hpi⟩ hcal_mem).mp hcos, hpi⟩
  · rintro ⟨hle, hpi⟩
    have h0 : 0 ≤ α := hcal_mem.1.trans hle
    rw [P.calibFeasible_iff_exists_calibMasterFeasible h0 hpi hne,
      P.exists_calibMasterFeasible_iff_le_descOrderStat hτ1 hτn]
    refine ⟨Real.neg_one_le_cos α, Real.cos_le_one α, ?_⟩
    rw [← P.cos_calibAngle hθBar hne hγ0 hγ1]
    exact (Real.strictAntiOn_cos.le_iff_ge ⟨h0, hpi⟩ hcal_mem).mpr hle

/-- Under `‖θBar‖ = 1`, nonempty inverse feasible sets, and `0 < γ ≤ |κ| / (|κ| + 1)`, the
exact unit-sphere quantile half-angle `P.calibAngle θBar xHat u γ` is optimal for the calibration
problem. -/
theorem ForwardProblem.calibAngle_isCalibOptimal {κ : Type*} [Fintype κ]
    {θBar : EuclideanSpace ℝ (Fin d)} {xHat : κ → X} {u : κ → U} {γ : ℝ}
    (hθBar : ‖θBar‖ = 1) (hne : ∀ k, (P.invFeasSet (xHat k) (u k)).Nonempty)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ (Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) + 1)) :
    P.IsCalibOptimal θBar xHat u γ (P.calibAngle θBar xHat u γ) := by
  rw [P.isCalibOptimal_iff]
  refine ⟨?_, fun α' hα' ↦ ?_⟩
  · rw [P.calibFeasible_iff_calibAngle_le hθBar hne hγ0 hγ1]
    exact ⟨le_rfl, by rw [P.calibAngle_def]; exact Real.arccos_le_pi _⟩
  · exact ((P.calibFeasible_iff_calibAngle_le hθBar hne hγ0 hγ1).mp hα').1

/-- Under `‖θBar‖ = 1`, nonempty inverse feasible sets, and `0 < γ ≤ |κ| / (|κ| + 1)`, a
half-angle `α` is optimal for calibration if and only if it equals
`P.calibAngle θBar xHat u γ`. -/
theorem ForwardProblem.isCalibOptimal_iff_eq_calibAngle {κ : Type*} [Fintype κ]
    {θBar : EuclideanSpace ℝ (Fin d)} {xHat : κ → X} {u : κ → U} {γ α : ℝ}
    (hθBar : ‖θBar‖ = 1) (hne : ∀ k, (P.invFeasSet (xHat k) (u k)).Nonempty)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ (Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) + 1)) :
    P.IsCalibOptimal θBar xHat u γ α ↔ α = P.calibAngle θBar xHat u γ := by
  constructor
  · intro hopt
    rw [P.isCalibOptimal_iff] at hopt
    have hge : P.calibAngle θBar xHat u γ ≤ α :=
      ((P.calibFeasible_iff_calibAngle_le hθBar hne hγ0 hγ1).mp hopt.1).1
    have hle : α ≤ P.calibAngle θBar xHat u γ :=
      hopt.2 _ (P.calibAngle_isCalibOptimal hθBar hne hγ0 hγ1).1
    exact le_antisymm hle hge
  · rintro rfl
    exact P.calibAngle_isCalibOptimal hθBar hne hγ0 hγ1

/-- Boundary case `γ = 0`: when every inverse feasible set is nonempty, `α = 0` is optimal for
calibration at confidence level `0`. -/
theorem ForwardProblem.isCalibOptimal_zero {κ : Type*} [Fintype κ]
    {θBar : EuclideanSpace ℝ (Fin d)} {xHat : κ → X} {u : κ → U}
    (hne : ∀ k, (P.invFeasSet (xHat k) (u k)).Nonempty) :
    P.IsCalibOptimal θBar xHat u 0 0 := by
  classical
  rw [P.isCalibOptimal_iff]
  refine ⟨?_, fun α' hα' ↦ ((P.calibFeasible_iff _ _ _ _ _).mp hα').1⟩
  rw [P.calibFeasible_iff]
  have hchoice : ∀ k, ∃ θk, θk ∈ P.invFeasSet (xHat k) (u k) := hne
  choose θ hθ using hchoice
  refine ⟨le_rfl, Real.pi_pos.le, θ, hθ, ?_⟩
  simp

/-- At confidence level `γ = 0` with nonempty inverse feasible sets, `α` is optimal for
calibration if and only if `α = 0`. -/
theorem ForwardProblem.isCalibOptimal_zero_iff {κ : Type*} [Fintype κ]
    {θBar : EuclideanSpace ℝ (Fin d)} {xHat : κ → X} {u : κ → U} {α : ℝ}
    (hne : ∀ k, (P.invFeasSet (xHat k) (u k)).Nonempty) :
    P.IsCalibOptimal θBar xHat u 0 α ↔ α = 0 := by
  constructor
  · intro hopt
    rw [P.isCalibOptimal_iff] at hopt
    have h0 : 0 ≤ α := ((P.calibFeasible_iff _ _ _ _ _).mp hopt.1).1
    have hle : α ≤ 0 := hopt.2 0 (P.isCalibOptimal_zero hne).1
    exact le_antisymm hle h0
  · rintro rfl
    exact P.isCalibOptimal_zero hne

/-- Infeasibility boundary: when `|κ| / (|κ| + 1) < γ`, no half-angle `α` is feasible for the
calibration problem. -/
theorem ForwardProblem.not_calibFeasible_of_gt {κ : Type*} [Fintype κ]
    {θBar : EuclideanSpace ℝ (Fin d)} {xHat : κ → X} {u : κ → U} {γ : ℝ}
    (hγ : (Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) + 1) < γ) (α : ℝ) :
    ¬ P.CalibFeasible θBar xHat u γ α := by
  intro hfeas
  rw [P.calibFeasible_iff] at hfeas
  rcases hfeas with ⟨-, -, θ, -, hcard⟩
  have hle_nat : ({k : κ | θ k ∈ sphericalCap θBar α} : Set κ).ncard ≤ Fintype.card κ := by
    calc
      ({k : κ | θ k ∈ sphericalCap θBar α} : Set κ).ncard
          ≤ (Set.univ : Set κ).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      _ = Fintype.card κ := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  have hle_real :
      (({k : κ | θ k ∈ sphericalCap θBar α} : Set κ).ncard : ℝ) ≤ (Fintype.card κ : ℝ) :=
    Nat.cast_le.mpr hle_nat
  have hden : 0 < (Fintype.card κ : ℝ) + 1 := by positivity
  have hlt : (Fintype.card κ : ℝ) < γ * ((Fintype.card κ : ℝ) + 1) := by
    calc
      (Fintype.card κ : ℝ)
          = ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) + 1)) *
              ((Fintype.card κ : ℝ) + 1) := (div_mul_cancel₀ _ hden.ne').symm
      _ < γ * ((Fintype.card κ : ℝ) + 1) := mul_lt_mul_of_pos_right hγ hden
  linarith

end ExactCalibration

/-! ### Unit-Ball Relaxed Calibration Angle -/

section RelaxedCalibration

variable {d : ℕ} {X U : Type*} (P : ForwardProblem d X U)

/-- The unit-ball relaxed calibration half-angle obtained by replacing the unit-sphere
conformity score (`‖θ_k‖ = 1`) with the unit-ball conformity score (`‖θ_k‖ ≤ 1`). -/
def ForwardProblem.relaxedCalibAngle {κ : Type*} [Fintype κ]
    (θBar : EuclideanSpace ℝ (Fin d)) (xHat : κ → X) (u : κ → U) (γ : ℝ) : ℝ :=
  Real.arccos
    (ProbabilityTheory.descOrderStat (fun k ↦ P.relaxedConformityScore θBar (xHat k) (u k))
      (Nat.ceil (γ * ((Fintype.card κ : ℝ) + 1))))

lemma ForwardProblem.relaxedCalibAngle_def {κ : Type*} [Fintype κ]
    (θBar : EuclideanSpace ℝ (Fin d)) (xHat : κ → X) (u : κ → U) (γ : ℝ) :
    P.relaxedCalibAngle θBar xHat u γ =
      Real.arccos
        (ProbabilityTheory.descOrderStat (fun k ↦ P.relaxedConformityScore θBar (xHat k) (u k))
          (Nat.ceil (γ * ((Fintype.card κ : ℝ) + 1)))) :=
  rfl

/-- Unconditionally, the unit-ball relaxed conformity score equals `max 0` of the unit-sphere
conformity score, because `θ = 0` is always inverse feasible whenever `x ∈ P.feasible u` while
every nonzero ball-feasible parameter scales to the unit sphere. -/
theorem ForwardProblem.relaxedConformityScore_eq_max_zero
    (θBar : EuclideanSpace ℝ (Fin d)) (x : X) (u : U) :
    P.relaxedConformityScore θBar x u = max 0 (P.conformityScore θBar x u) := by
  by_cases hne : (P.invFeasSet x u).Nonempty
  · by_cases hnonneg : 0 ≤ P.conformityScore θBar x u
    · rw [P.relaxedConformityScore_eq_conformityScore_of_nonneg hne hnonneg,
        max_eq_right hnonneg]
    · push Not at hnonneg
      rw [max_eq_left hnonneg.le]
      obtain ⟨θ₀, hθ₀⟩ := hne
      have hx : x ∈ P.feasible u := P.optSet_subset_feasible _ _ (P.mem_invFeasSet_iff.mp hθ₀).1
      set R : Set (EuclideanSpace ℝ (Fin d)) := {θ | x ∈ P.optSet θ u ∧ ‖θ‖ ≤ 1}
      have h0R : (0 : EuclideanSpace ℝ (Fin d)) ∈ R := by
        refine ⟨?_, by norm_num⟩
        rw [P.optSet_zero]
        exact hx
      have hR_bdd : BddAbove ((fun θ ↦ inner ℝ θ θBar) '' R) := by
        refine ⟨‖θBar‖, ?_⟩
        rintro _ ⟨θ, hθ, rfl⟩
        calc
          inner ℝ θ θBar ≤ |inner ℝ θ θBar| := le_abs_self _
          _ ≤ ‖θ‖ * ‖θBar‖ := abs_real_inner_le_norm θ θBar
          _ ≤ 1 * ‖θBar‖ := mul_le_mul_of_nonneg_right hθ.2 (norm_nonneg θBar)
          _ = ‖θBar‖ := one_mul _
      refine le_antisymm ?_ ?_
      · rw [P.relaxedConformityScore_def]
        refine csSup_le ⟨0, ⟨0, h0R, inner_zero_left _⟩⟩ ?_
        rintro _ ⟨θ, hθ, rfl⟩
        by_cases hθ0 : θ = 0
        · simp [hθ0]
        · have hnorm_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ0
          have hinv_pos : 0 < ‖θ‖⁻¹ := inv_pos.mpr hnorm_pos
          set θ' : EuclideanSpace ℝ (Fin d) := ‖θ‖⁻¹ • θ
          have hθ'_norm : ‖θ'‖ = 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hinv_pos, inv_mul_cancel₀ hnorm_pos.ne']
          have hθ'_opt : x ∈ P.optSet θ' u := by
            rw [P.optSet_smul_pos hinv_pos]
            exact hθ.1
          have hθ'_le : inner ℝ θ' θBar ≤ P.conformityScore θBar x u :=
            P.inner_le_conformityScore (P.mem_invFeasSet_iff.mpr ⟨hθ'_opt, hθ'_norm⟩)
          have hθ'_neg : inner ℝ θ' θBar ≤ 0 := hθ'_le.trans hnonneg.le
          have hinner_eq : inner ℝ θ θBar = ‖θ‖ * inner ℝ θ' θBar := by
            rw [inner_smul_left, RCLike.conj_to_real, ← mul_assoc,
              mul_inv_cancel₀ hnorm_pos.ne', one_mul]
          dsimp only
          rw [hinner_eq]
          exact mul_nonpos_of_nonneg_of_nonpos hnorm_pos.le hθ'_neg
      · rw [P.relaxedConformityScore_def]
        exact le_csSup hR_bdd ⟨0, h0R, inner_zero_left _⟩
  · have hinv_empty : P.invFeasSet x u = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hconf_zero : P.conformityScore θBar x u = 0 := by
      rw [P.conformityScore_def, hinv_empty, Set.image_empty, Real.sSup_empty]
    rw [hconf_zero, max_self, P.relaxedConformityScore_def]
    set R : Set (EuclideanSpace ℝ (Fin d)) := {θ | x ∈ P.optSet θ u ∧ ‖θ‖ ≤ 1}
    have hR_zero : ∀ θ ∈ R, inner ℝ θ θBar = 0 := by
      intro θ hθ
      by_cases hθ0 : θ = 0
      · simp [hθ0]
      · have hnorm_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ0
        have hinv_pos : 0 < ‖θ‖⁻¹ := inv_pos.mpr hnorm_pos
        set θ' : EuclideanSpace ℝ (Fin d) := ‖θ‖⁻¹ • θ
        have hθ'_norm : ‖θ'‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hinv_pos, inv_mul_cancel₀ hnorm_pos.ne']
        have hθ'_opt : x ∈ P.optSet θ' u := by
          rw [P.optSet_smul_pos hinv_pos]
          exact hθ.1
        have hmem : θ' ∈ P.invFeasSet x u := P.mem_invFeasSet_iff.mpr ⟨hθ'_opt, hθ'_norm⟩
        rw [hinv_empty] at hmem
        exact hmem.elim
    have himg : (fun θ ↦ inner ℝ θ θBar) '' R ⊆ {0} := by
      rintro _ ⟨θ, hθ, rfl⟩
      exact hR_zero θ hθ
    by_cases hR_ne : R.Nonempty
    · obtain ⟨θ₀, hθ₀⟩ := hR_ne
      have himg_eq : (fun θ ↦ inner ℝ θ θBar) '' R = {0} :=
        Set.Subset.antisymm himg (Set.singleton_subset_iff.mpr ⟨θ₀, hθ₀, hR_zero θ₀ hθ₀⟩)
      rw [himg_eq, csSup_singleton]
    · have hR_empty : R = ∅ := Set.not_nonempty_iff_eq_empty.mp hR_ne
      rw [hR_empty, Set.image_empty, Real.sSup_empty]

private lemma descOrderStat_comp_monotone {κ : Type*} [Fintype κ] {f : ℝ → ℝ}
    (hf : Monotone f) (a : κ → ℝ) {τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card κ) :
    ProbabilityTheory.descOrderStat (fun k ↦ f (a k)) τ =
      f (ProbabilityTheory.descOrderStat a τ) := by
  refine le_antisymm ?_ ?_
  · rw [ProbabilityTheory.descOrderStat_le_iff _ hτ1 hτn]
    have hsub :
        {k : κ | f (ProbabilityTheory.descOrderStat a τ) < f (a k)} ⊆
          {k : κ | ProbabilityTheory.descOrderStat a τ < a k} := by
      intro k hk
      exact hf.reflect_lt hk
    have hlt :=
      (ProbabilityTheory.descOrderStat_le_iff a hτ1 hτn
        (ProbabilityTheory.descOrderStat a τ)).mp le_rfl
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_lt hlt
  · rw [ProbabilityTheory.le_descOrderStat_iff _ hτ1 hτn]
    have hsub :
        {k : κ | ProbabilityTheory.descOrderStat a τ ≤ a k} ⊆
          {k : κ | f (ProbabilityTheory.descOrderStat a τ) ≤ f (a k)} :=
      fun _ hk ↦ hf hk
    exact (ProbabilityTheory.card_ge_descOrderStat_ge a hτ1 hτn).trans
      (Set.ncard_le_ncard hsub (Set.toFinite _))

/-- For `1 ≤ τ ≤ Fintype.card κ`, the `τ`-th largest relaxed conformity score equals `max 0` of
the `τ`-th largest unit-sphere conformity score. -/
theorem ForwardProblem.descOrderStat_relaxedConformityScore_eq_max_zero
    {κ : Type*} [Fintype κ] (θBar : EuclideanSpace ℝ (Fin d)) (xHat : κ → X) (u : κ → U)
    {τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card κ) :
    ProbabilityTheory.descOrderStat
        (fun k ↦ P.relaxedConformityScore θBar (xHat k) (u k)) τ =
      max 0
        (ProbabilityTheory.descOrderStat
          (fun k ↦ P.conformityScore θBar (xHat k) (u k)) τ) := by
  simp_rw [P.relaxedConformityScore_eq_max_zero]
  exact descOrderStat_comp_monotone (fun _ _ h ↦ max_le_max_left 0 h) _ hτ1 hτn

/-- When `0 < γ ≤ |κ| / (|κ| + 1)` and the `τ`-th largest unit-sphere conformity score is
nonnegative, the unit-ball relaxed calibration angle equals the exact unit-sphere calibration
angle. -/
theorem ForwardProblem.relaxedCalibAngle_eq_calibAngle_of_nonneg {κ : Type*} [Fintype κ]
    {θBar : EuclideanSpace ℝ (Fin d)} {xHat : κ → X} {u : κ → U} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ (Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) + 1))
    (hnonneg :
      0 ≤ ProbabilityTheory.descOrderStat
        (fun k ↦ P.conformityScore θBar (xHat k) (u k))
        (Nat.ceil (γ * ((Fintype.card κ : ℝ) + 1)))) :
    P.relaxedCalibAngle θBar xHat u γ = P.calibAngle θBar xHat u γ := by
  obtain ⟨hτ1, hτn⟩ := tau_bounds_of_pos_le hγ0 hγ1
  rw [P.relaxedCalibAngle_def, P.calibAngle_def,
    P.descOrderStat_relaxedConformityScore_eq_max_zero θBar xHat u hτ1 hτn,
    max_eq_right hnonneg]

/-- When `‖θBar‖ = 1`, all inverse feasible sets are nonempty, `0 < γ ≤ |κ| / (|κ| + 1)`, and
the `τ`-th largest unit-sphere conformity score is nonnegative, the unit-ball relaxed calibration
angle is optimal for the calibration problem. -/
theorem ForwardProblem.relaxedCalibAngle_isCalibOptimal_of_nonneg {κ : Type*} [Fintype κ]
    {θBar : EuclideanSpace ℝ (Fin d)} {xHat : κ → X} {u : κ → U} {γ : ℝ}
    (hθBar : ‖θBar‖ = 1) (hne : ∀ k, (P.invFeasSet (xHat k) (u k)).Nonempty)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ (Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) + 1))
    (hnonneg :
      0 ≤ ProbabilityTheory.descOrderStat
        (fun k ↦ P.conformityScore θBar (xHat k) (u k))
        (Nat.ceil (γ * ((Fintype.card κ : ℝ) + 1)))) :
    P.IsCalibOptimal θBar xHat u γ (P.relaxedCalibAngle θBar xHat u γ) := by
  rw [P.relaxedCalibAngle_eq_calibAngle_of_nonneg hγ0 hγ1 hnonneg]
  exact P.calibAngle_isCalibOptimal hθBar hne hγ0 hγ1

/-- For `1 ≤ τ ≤ Fintype.card κ` and nonempty inverse feasible sets, the `τ`-th largest
unit-sphere conformity score is nonnegative if and only if at least `τ` data points admit a unit
inverse-feasible parameter in the hemisphere `sphericalCap θBar (π / 2)`. -/
theorem ForwardProblem.nonneg_descOrderStat_conformityScore_iff_ncard {κ : Type*} [Fintype κ]
    {θBar : EuclideanSpace ℝ (Fin d)} {xHat : κ → X} {u : κ → U} {τ : ℕ}
    (hne : ∀ k, (P.invFeasSet (xHat k) (u k)).Nonempty)
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card κ) :
    0 ≤ ProbabilityTheory.descOrderStat
        (fun k ↦ P.conformityScore θBar (xHat k) (u k)) τ ↔
      τ ≤ ({k : κ | (P.invFeasSet (xHat k) (u k) ∩
        sphericalCap θBar (Real.pi / 2)).Nonempty} : Set κ).ncard := by
  rw [ProbabilityTheory.le_descOrderStat_iff _ hτ1 hτn 0]
  have hset :
      {k : κ | 0 ≤ P.conformityScore θBar (xHat k) (u k)} =
        {k : κ | (P.invFeasSet (xHat k) (u k) ∩
          sphericalCap θBar (Real.pi / 2)).Nonempty} := by
    ext k
    simp only [Set.mem_ofPred_eq]
    rw [P.inter_sphericalCap_nonempty_iff_cos_le_conformityScore (hne k), Real.cos_pi_div_two]
  rw [hset]

/-- Under `‖θBar‖ = 1`, nonempty inverse feasible sets, and `0 < γ ≤ |κ| / (|κ| + 1)`, the
`τ`-th largest unit-sphere conformity score is nonnegative if and only if the hemisphere angle
`π / 2` is feasible for calibration. -/
theorem ForwardProblem.nonneg_descOrderStat_conformityScore_iff_calibFeasible
    {κ : Type*} [Fintype κ]
    {θBar : EuclideanSpace ℝ (Fin d)} {xHat : κ → X} {u : κ → U} {γ : ℝ}
    (hθBar : ‖θBar‖ = 1) (hne : ∀ k, (P.invFeasSet (xHat k) (u k)).Nonempty)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ (Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) + 1)) :
    0 ≤ ProbabilityTheory.descOrderStat
        (fun k ↦ P.conformityScore θBar (xHat k) (u k))
        (Nat.ceil (γ * ((Fintype.card κ : ℝ) + 1))) ↔
      P.CalibFeasible θBar xHat u γ (Real.pi / 2) := by
  rw [P.calibFeasible_iff_calibAngle_le hθBar hne hγ0 hγ1, P.calibAngle_def]
  have hhalf : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  rw [Real.arccos_le_pi_div_two]
  exact (and_iff_left hhalf).symm

/-- When `0 < γ ≤ |κ| / (|κ| + 1)` and the `τ`-th largest unit-sphere conformity score is
strictly negative, the unit-ball relaxed calibration angle collapses to `π / 2`. -/
theorem ForwardProblem.relaxedCalibAngle_eq_pi_div_two_of_neg {κ : Type*} [Fintype κ]
    {θBar : EuclideanSpace ℝ (Fin d)} {xHat : κ → X} {u : κ → U} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ (Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) + 1))
    (hneg :
      ProbabilityTheory.descOrderStat
        (fun k ↦ P.conformityScore θBar (xHat k) (u k))
        (Nat.ceil (γ * ((Fintype.card κ : ℝ) + 1))) < 0) :
    P.relaxedCalibAngle θBar xHat u γ = Real.pi / 2 := by
  obtain ⟨hτ1, hτn⟩ := tau_bounds_of_pos_le hγ0 hγ1
  rw [P.relaxedCalibAngle_def,
    P.descOrderStat_relaxedConformityScore_eq_max_zero θBar xHat u hτ1 hτn,
    max_eq_left hneg.le, Real.arccos_zero]

/-- Whenever `‖θBar‖ = 1`, all inverse feasible sets are nonempty, `0 < γ ≤ |κ| / (|κ| + 1)`,
and the `τ`-th largest unit-sphere conformity score is strictly negative, the unit-ball relaxed
calibration angle is infeasible for the calibration problem. -/
theorem ForwardProblem.not_calibFeasible_relaxedCalibAngle_of_neg {κ : Type*} [Fintype κ]
    {θBar : EuclideanSpace ℝ (Fin d)} {xHat : κ → X} {u : κ → U} {γ : ℝ}
    (hθBar : ‖θBar‖ = 1) (hne : ∀ k, (P.invFeasSet (xHat k) (u k)).Nonempty)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ (Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) + 1))
    (hneg :
      ProbabilityTheory.descOrderStat
        (fun k ↦ P.conformityScore θBar (xHat k) (u k))
        (Nat.ceil (γ * ((Fintype.card κ : ℝ) + 1))) < 0) :
    ¬ P.CalibFeasible θBar xHat u γ (P.relaxedCalibAngle θBar xHat u γ) := by
  rw [P.relaxedCalibAngle_eq_pi_div_two_of_neg hγ0 hγ1 hneg,
    ← P.nonneg_descOrderStat_conformityScore_iff_calibFeasible hθBar hne hγ0 hγ1]
  exact not_le_of_gt hneg

end RelaxedCalibration

/-! ### Counterexample to the Literal Ball Relaxation and Upper Confidence Endpoint -/

section Counterexample

/-- One-dimensional linear forward optimization problem on `[0, 1]` with objective `θ 0 * x`. -/
def counterexampleProblem : ForwardProblem 1 ℝ Unit where
  basis _ x := x
  feasible _ := Set.Icc 0 1

lemma counterexampleProblem_def :
    counterexampleProblem =
      { basis := fun _ x ↦ x
        feasible := fun _ ↦ Set.Icc 0 1 } :=
  rfl

@[simp, grind =]
lemma counterexampleProblem_obj (θ : EuclideanSpace ℝ (Fin 1)) (x : ℝ) :
    counterexampleProblem.obj θ x = θ 0 * x := by
  rw [ForwardProblem.obj_def, Fin.sum_univ_one]
  rfl

@[simp, grind =]
lemma counterexampleProblem_feasible (u : Unit) :
    counterexampleProblem.feasible u = Set.Icc (0 : ℝ) 1 :=
  rfl

/-- The unit reference parameter `θBar = (1)` in `ℝ¹`. -/
def counterexampleThetaBar : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![1]

lemma counterexampleThetaBar_def : counterexampleThetaBar = WithLp.toLp 2 ![1] := rfl

@[simp, grind =]
lemma counterexampleThetaBar_apply_zero : counterexampleThetaBar 0 = 1 := rfl

/-- The unit reference parameter `counterexampleThetaBar` has Euclidean norm `1`. -/
lemma norm_counterexampleThetaBar : ‖counterexampleThetaBar‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp

private lemma euclideanSpace_fin_one_norm_eq_one_iff (θ : EuclideanSpace ℝ (Fin 1)) :
    ‖θ‖ = 1 ↔ θ 0 = 1 ∨ θ 0 = -1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp only [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  exact abs_eq zero_le_one

private lemma euclideanSpace_fin_one_eq_iff (θ θ' : EuclideanSpace ℝ (Fin 1)) :
    θ = θ' ↔ θ 0 = θ' 0 := by
  constructor
  · intro h
    rw [h]
  · intro h
    ext i
    fin_cases i
    exact h

/-- For `x = 1` in `counterexampleProblem`, the unique unit inverse-feasible parameter is
`(-1)`. -/
theorem counterexampleProblem_invFeasSet_one :
    counterexampleProblem.invFeasSet 1 () = {WithLp.toLp 2 ![-1]} := by
  ext θ
  rw [ForwardProblem.mem_invFeasSet_iff, ForwardProblem.mem_optSet_iff,
    euclideanSpace_fin_one_norm_eq_one_iff, Set.mem_singleton_iff,
    euclideanSpace_fin_one_eq_iff]
  constructor
  · rintro ⟨⟨_, hmin⟩, hnorm⟩
    have h0 := hmin 0 ⟨le_rfl, zero_le_one⟩
    simp only [counterexampleProblem_obj, mul_one, mul_zero] at h0
    rcases hnorm with h1 | hm1
    · linarith
    · exact hm1
  · intro h0
    have h0' : θ 0 = -1 := by simpa using h0
    refine ⟨⟨⟨zero_le_one, le_rfl⟩, fun y hy ↦ ?_⟩, Or.inr h0'⟩
    simp only [counterexampleProblem_obj, h0']
    linarith [hy.2]

/-- The 1-dimensional counterexample problem satisfies `HasBoundedInvFeasSet Set.univ 0`. -/
theorem counterexampleProblem_hasBoundedInvFeasSet :
    counterexampleProblem.HasBoundedInvFeasSet Set.univ 0 := by
  rw [ForwardProblem.hasBoundedInvFeasSet_iff]
  intro _ _ x _ θ hθ θ' hθ'
  rw [ForwardProblem.mem_invFeasSet_iff, ForwardProblem.mem_optSet_iff,
    euclideanSpace_fin_one_norm_eq_one_iff] at hθ hθ'
  have hθ0 : θ = θ' := by
    rw [euclideanSpace_fin_one_eq_iff]
    have hmin_0 := hθ.1.2 0 ⟨le_rfl, zero_le_one⟩
    have hmin_1 := hθ.1.2 1 ⟨zero_le_one, le_rfl⟩
    have hmin'_0 := hθ'.1.2 0 ⟨le_rfl, zero_le_one⟩
    have hmin'_1 := hθ'.1.2 1 ⟨zero_le_one, le_rfl⟩
    simp only [counterexampleProblem_obj, mul_zero, mul_one] at hmin_0 hmin_1 hmin'_0 hmin'_1
    rcases hθ.2 with h1 | hm1 <;> rcases hθ'.2 with h1' | hm1'
    · exact h1.trans h1'.symm
    · rw [h1] at hmin_0
      rw [hm1'] at hmin'_1
      linarith
    · rw [hm1] at hmin_1
      rw [h1'] at hmin'_0
      linarith
    · exact hm1.trans hm1'.symm
  rw [hθ0, sub_self, norm_zero]

/-- At `(x, u) = (1, ())`, the unit-sphere conformity score of `counterexampleProblem` with
respect to `counterexampleThetaBar` is `-1`. -/
theorem counterexampleProblem_conformityScore_one :
    counterexampleProblem.conformityScore counterexampleThetaBar 1 () = -1 := by
  rw [ForwardProblem.conformityScore_def, counterexampleProblem_invFeasSet_one,
    Set.image_singleton, csSup_singleton, PiLp.inner_apply, Fin.sum_univ_one]
  norm_num

/-- At `(x, u) = (1, ())`, the unit-ball relaxed conformity score of `counterexampleProblem`
with respect to `counterexampleThetaBar` is `0` (attained at `θ = 0`). -/
theorem counterexampleProblem_relaxedConformityScore_one :
    counterexampleProblem.relaxedConformityScore counterexampleThetaBar 1 () = 0 := by
  rw [counterexampleProblem.relaxedConformityScore_eq_max_zero,
    counterexampleProblem_conformityScore_one]
  norm_num

private lemma counterexampleProblem_descOrderStat_eq_neg_one :
    ProbabilityTheory.descOrderStat
      (fun _ : Fin 1 ↦ counterexampleProblem.conformityScore counterexampleThetaBar 1 ())
      (Nat.ceil ((1 / 2 : ℝ) * ((Fintype.card (Fin 1) : ℝ) + 1))) = -1 := by
  have hceil : Nat.ceil ((1 / 2 : ℝ) * ((Fintype.card (Fin 1) : ℝ) + 1)) = 1 := by
    norm_num
  rw [hceil, ProbabilityTheory.descOrderStat_one_eq_sup']
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun _ _ ↦ ?_
    rw [counterexampleProblem_conformityScore_one]
  · calc
      (-1 : ℝ) = counterexampleProblem.conformityScore counterexampleThetaBar 1 () :=
        counterexampleProblem_conformityScore_one.symm
      _ ≤ Finset.univ.sup' Finset.univ_nonempty _ :=
        Finset.le_sup'
          (fun _ : Fin 1 ↦ counterexampleProblem.conformityScore counterexampleThetaBar 1 ())
          (Finset.mem_univ (0 : Fin 1))

/-- With `N = 1`, `γ = 1 / 2`, `xHat _ = 1`, `u _ = ()`, the exact unit-sphere calibration angle
of `counterexampleProblem` is `Real.pi`. -/
theorem counterexampleProblem_calibAngle :
    counterexampleProblem.calibAngle counterexampleThetaBar
      (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ ()) (1 / 2) = Real.pi := by
  rw [ForwardProblem.calibAngle_def, counterexampleProblem_descOrderStat_eq_neg_one,
    Real.arccos_neg_one]

/-- `Real.pi` is optimal for calibration on `counterexampleProblem` at `N = 1`, `γ = 1 / 2`. -/
theorem counterexampleProblem_isCalibOptimal :
    counterexampleProblem.IsCalibOptimal counterexampleThetaBar
      (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ ()) (1 / 2) Real.pi := by
  rw [← counterexampleProblem_calibAngle]
  refine counterexampleProblem.calibAngle_isCalibOptimal norm_counterexampleThetaBar
    (fun _ ↦ ?_) (by norm_num) (by norm_num)
  rw [counterexampleProblem_invFeasSet_one]
  exact Set.singleton_nonempty _

/-- With `N = 1`, `γ = 1 / 2`, `xHat _ = 1`, `u _ = ()`, the unit-ball relaxed calibration angle
of `counterexampleProblem` is `Real.pi / 2`. -/
theorem counterexampleProblem_relaxedCalibAngle :
    counterexampleProblem.relaxedCalibAngle counterexampleThetaBar
      (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ ()) (1 / 2) = Real.pi / 2 := by
  refine counterexampleProblem.relaxedCalibAngle_eq_pi_div_two_of_neg (by norm_num) (by norm_num) ?_
  rw [counterexampleProblem_descOrderStat_eq_neg_one]
  norm_num

/-- The unit-ball relaxed calibration angle `Real.pi / 2` is infeasible for the calibration
problem on `counterexampleProblem` at `N = 1`, `γ = 1 / 2`. -/
theorem not_counterexampleProblem_calibFeasible_relaxed :
    ¬ counterexampleProblem.CalibFeasible counterexampleThetaBar
      (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ ()) (1 / 2)
      (counterexampleProblem.relaxedCalibAngle counterexampleThetaBar
        (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ ()) (1 / 2)) := by
  refine counterexampleProblem.not_calibFeasible_relaxedCalibAngle_of_neg
    norm_counterexampleThetaBar (fun _ ↦ ?_) (by norm_num) (by norm_num) ?_
  · rw [counterexampleProblem_invFeasSet_one]
    exact Set.singleton_nonempty _
  · rw [counterexampleProblem_descOrderStat_eq_neg_one]
    norm_num

/-- At `γ = 1`, the calibration problem on `counterexampleProblem` with `N = 1` is infeasible for
every half-angle `α : ℝ`. -/
theorem not_counterexampleProblem_calibFeasible_one (α : ℝ) :
    ¬ counterexampleProblem.CalibFeasible counterexampleThetaBar
      (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ ()) 1 α :=
  counterexampleProblem.not_calibFeasible_of_gt (by norm_num) α

/-- Bundled counterexample showing that on a genuine 1-dimensional linear forward problem on
`[0, 1]` satisfying bounded inverse feasibility (`η = 0`), unit reference parameter `‖θBar‖ = 1`,
nonempty inverse feasible sets, and `0 < γ ≤ N / (N + 1)` (`N = 1`, `γ = 1 / 2`), the unit-ball
relaxed calibration angle evaluates to `π / 2` and is infeasible for the calibration problem,
while `π` is uniquely optimal; moreover, calibration at `γ = 1` is infeasible for all `α`. -/
theorem exists_counterexample_relaxed_calibAngle_infeasible :
    ∃ (P : ForwardProblem 1 ℝ Unit) (θBar : EuclideanSpace ℝ (Fin 1))
      (xHat : Fin 1 → ℝ) (u : Fin 1 → Unit),
      ‖θBar‖ = 1 ∧
      P.HasBoundedInvFeasSet Set.univ 0 ∧
      (∀ k, P.invFeasSet (xHat k) (u k) = {WithLp.toLp 2 ![-1]}) ∧
      P.conformityScore θBar (xHat 0) (u 0) = -1 ∧
      P.relaxedConformityScore θBar (xHat 0) (u 0) = 0 ∧
      P.calibAngle θBar xHat u (1 / 2) = Real.pi ∧
      P.IsCalibOptimal θBar xHat u (1 / 2) Real.pi ∧
      P.relaxedCalibAngle θBar xHat u (1 / 2) = Real.pi / 2 ∧
      ¬ P.CalibFeasible θBar xHat u (1 / 2) (P.relaxedCalibAngle θBar xHat u (1 / 2)) ∧
      (∀ α : ℝ, ¬ P.CalibFeasible θBar xHat u 1 α) := by
  refine ⟨counterexampleProblem, counterexampleThetaBar, fun _ ↦ 1, fun _ ↦ (), ?_⟩
  refine ⟨norm_counterexampleThetaBar, counterexampleProblem_hasBoundedInvFeasSet,
    fun _ ↦ counterexampleProblem_invFeasSet_one, counterexampleProblem_conformityScore_one,
    counterexampleProblem_relaxedConformityScore_one, counterexampleProblem_calibAngle,
    counterexampleProblem_isCalibOptimal, counterexampleProblem_relaxedCalibAngle,
    not_counterexampleProblem_calibFeasible_relaxed, not_counterexampleProblem_calibFeasible_one⟩

end Counterexample

end Papers.arxiv_2402_01489
