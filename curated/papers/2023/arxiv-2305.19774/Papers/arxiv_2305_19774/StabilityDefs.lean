module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Evangelista, Elena Morotti, Elena
   Loli Piccolomini, James Nagy, "Ambiguity in solving imaging inverse problems with deep
   learning based operators", arXiv:2305.19774 (v1), https://arxiv.org/abs/2305.19774. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19774.Defs

/-!
# Stability Constants, `δ`-Stability, and `δ`-Stabilizer Definitions

This module defines the `δ`-stability constants, `δ`-stability predicates, and `δ`-stabilizer
notions of `arXiv:2305.19774v1` (Sections 2.4 and 4) on `EuclideanSpace ℝ (Fin n)`:

1. **Reconstructor stability (`reconstructors.tex`, Definitions 2.4–2.5, Eq. (6))**:
   `stabilityRatioSet`, `stabilityConstantEReal`, `stabilityConstant`, and `IsDeltaStable`
   (explicitly guarded against unbounded-ratio `Real.sSup` totalization via `BddAbove`).
2. **`δ`-stabilizers (`stabilizers.tex`, Definition 4.1, Eq. (11))**:
   `stabilizerResidual`, `HasStabilizerConstant` (including the `Metric.gammaLocalLipConst`
   equivalence `hasStabilizerConstant_iff_gammaLocalLipConst`), `IsDeltaStabilizerWith`,
   `IsDeltaStabilizer`, `stabilizedReconstructor`, `stabilizerRatioSet`,
   `stabilizerStabilityConstantEReal`, and `stabilizerStabilityConstant`.

## Main declarations

* `Papers.arxiv_2305_19774.stabilityRatioSet`, `Papers.arxiv_2305_19774.stabilityConstantEReal`,
  `Papers.arxiv_2305_19774.stabilityConstant`, `Papers.arxiv_2305_19774.IsDeltaStable`.
* `Papers.arxiv_2305_19774.stabilizerResidual`,
  `Papers.arxiv_2305_19774.HasStabilizerConstant`,
  `Papers.arxiv_2305_19774.hasStabilizerConstant_iff_gammaLocalLipConst`,
  `Papers.arxiv_2305_19774.IsDeltaStabilizerWith`,
  `Papers.arxiv_2305_19774.IsDeltaStabilizer`,
  `Papers.arxiv_2305_19774.stabilizedReconstructor`,
  `Papers.arxiv_2305_19774.stabilizerRatioSet`,
  `Papers.arxiv_2305_19774.stabilizerStabilityConstantEReal`,
  `Papers.arxiv_2305_19774.stabilizerStabilityConstant`.

## Source correspondence

* `reconstructors.tex`: Definitions 2.4–2.5, Eq. (6).
* `stabilizers.tex`: Definition 4.1, Eq. (11).
-/

public section

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace NNReal ENNReal

namespace Metric

/-- The `γ`-local Lipschitz constant of `f : α → β` centered at `x : α`:
`⨆ y ∈ Metric.closedBall x γ, edist (f y) (f x) / edist y x`. -/
def gammaLocalLipConst {α β : Type*} [MetricSpace α] [PseudoMetricSpace β]
    (f : α → β) (x : α) (γ : ℝ) : ℝ≥0∞ :=
  ⨆ y ∈ Metric.closedBall x γ, edist (f y) (f x) / edist y x

/-- Definitional formula for `Metric.gammaLocalLipConst`. -/
theorem gammaLocalLipConst_def {α β : Type*} [MetricSpace α] [PseudoMetricSpace β]
    (f : α → β) (x : α) (γ : ℝ) :
    gammaLocalLipConst f x γ =
      ⨆ y ∈ Metric.closedBall x γ, edist (f y) (f x) / edist y x := (rfl)

/-- `gammaLocalLipConst f x γ ≤ C` iff `edist (f y) (f x) ≤ C * edist y x` for every
`y ∈ Metric.closedBall x γ`. -/
theorem gammaLocalLipConst_le_iff {α β : Type*} [MetricSpace α] [PseudoMetricSpace β]
    {f : α → β} {x : α} {γ : ℝ} {C : ℝ≥0∞} :
    gammaLocalLipConst f x γ ≤ C ↔
      ∀ y ∈ Metric.closedBall x γ, edist (f y) (f x) ≤ C * edist y x := by
  simp only [gammaLocalLipConst, iSup_le_iff]
  refine forall₂_congr fun y _ ↦ ?_
  by_cases hyx : y = x
  · subst hyx; simp
  · have hne0 : edist y x ≠ 0 := edist_eq_zero.not.mpr hyx
    have hnetop : edist y x ≠ ⊤ := edist_ne_top y x
    exact ENNReal.div_le_iff hne0 hnetop

/-- Real-distance upper bound for `gammaLocalLipConst`: if `0 ≤ L` and
`dist (f y) (f x) ≤ L * dist y x` for all `y ∈ Metric.closedBall x γ`, then
`gammaLocalLipConst f x γ ≤ ENNReal.ofReal L`. -/
theorem gammaLocalLipConst_le_of_forall_dist_le {α β : Type*} [MetricSpace α] [PseudoMetricSpace β]
    {f : α → β} {x : α} {γ L : ℝ} (hL : 0 ≤ L)
    (h : ∀ y ∈ Metric.closedBall x γ, dist (f y) (f x) ≤ L * dist y x) :
    gammaLocalLipConst f x γ ≤ ENNReal.ofReal L := by
  rw [gammaLocalLipConst_le_iff]
  intro y hy
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hL]
  exact ENNReal.ofReal_le_ofReal (h y hy)

end Metric

namespace Papers.arxiv_2305_19774

/-! ### Section 2.4: Stability constant and `δ`-stability -/

section StabilityDefs

variable {n : ℕ}

/-- The set of noise-sensitivity difference quotients
`{(E_ψ(x^{gt}, K x^{gt} + e) - η) / ‖e‖ | x^{gt} ∈ X, 0 < ‖e‖ ≤ δ}`. -/
def stabilityRatioSet (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (η δ : ℝ) : Set ℝ :=
  {r | ∃ x_gt ∈ X, ∃ e : EuclideanSpace ℝ (Fin n),
    0 < ‖e‖ ∧ ‖e‖ ≤ δ ∧
      r = (reconstructingError ψ x_gt (noisyObservation K x_gt e) - η) / ‖e‖}

/-- Definitional formula for `stabilityRatioSet`. -/
theorem stabilityRatioSet_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (η δ : ℝ) :
    stabilityRatioSet X K ψ η δ =
      {r | ∃ x_gt ∈ X, ∃ e : EuclideanSpace ℝ (Fin n),
        0 < ‖e‖ ∧ ‖e‖ ≤ δ ∧
          r = (reconstructingError ψ x_gt (noisyObservation K x_gt e) - η) / ‖e‖} := (rfl)

@[simp, grind =]
theorem mem_stabilityRatioSet_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {η δ r : ℝ} :
    r ∈ stabilityRatioSet X K ψ η δ ↔
      ∃ x_gt ∈ X, ∃ e : EuclideanSpace ℝ (Fin n),
        0 < ‖e‖ ∧ ‖e‖ ≤ δ ∧
          r = (reconstructingError ψ x_gt (noisyObservation K x_gt e) - η) / ‖e‖ := Iff.rfl

/-- Extended-real `δ`-stability constant `C^δ_ψ ∈ [-∞, +∞]` avoiding real `sSup` totalization to
`0` when `stabilityRatioSet X K ψ η δ` is empty (`⊥`) or unbounded above (`⊤`). -/
def stabilityConstantEReal (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (η δ : ℝ) : EReal :=
  sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilityRatioSet X K ψ η δ)

/-- Definitional formula for `stabilityConstantEReal`. -/
theorem stabilityConstantEReal_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (η δ : ℝ) :
    stabilityConstantEReal X K ψ η δ =
      sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilityRatioSet X K ψ η δ) := (rfl)

/-- Real-valued `δ`-stability constant
`C^δ_ψ = \sup_{x^{gt} ∈ X, 0 < ‖e‖ ≤ δ} (E_ψ(x^{gt}, K x^{gt} + e) - η) / ‖e‖`
(returning `0` when empty or unbounded above). -/
def stabilityConstant (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (η δ : ℝ) : ℝ :=
  sSup (stabilityRatioSet X K ψ η δ)

/-- Definitional formula for `stabilityConstant`. -/
theorem stabilityConstant_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (η δ : ℝ) :
    stabilityConstant X K ψ η δ = sSup (stabilityRatioSet X K ψ η δ) := (rfl)

/-- A reconstructor `ψ` is *`δ`-stable* on `(X, K)` with accuracy `η` if its stability ratio set
is bounded above (excluding blow-up reconstructors where `Real.sSup` defaults to `0`) and
`C^δ_ψ ∈ [0, 1)`. -/
def IsDeltaStable (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (η δ : ℝ) : Prop :=
  BddAbove (stabilityRatioSet X K ψ η δ) ∧ stabilityConstant X K ψ η δ ∈ Set.Ico (0 : ℝ) 1

/-- Definitional unfolding of `IsDeltaStable`. -/
theorem isDeltaStable_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (η δ : ℝ) :
    IsDeltaStable X K ψ η δ ↔
      BddAbove (stabilityRatioSet X K ψ η δ) ∧
        stabilityConstant X K ψ η δ ∈ Set.Ico (0 : ℝ) 1 := Iff.rfl

@[simp, grind =]
theorem isDeltaStable_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {η δ : ℝ} :
    IsDeltaStable X K ψ η δ ↔
      BddAbove (stabilityRatioSet X K ψ η δ) ∧
        0 ≤ stabilityConstant X K ψ η δ ∧ stabilityConstant X K ψ η δ < 1 := Iff.rfl

end StabilityDefs

/-! ### Section 4: `δ`-stabilizers and stabilized reconstructors -/

section StabilizerDefs

variable {n : ℕ}

/-- The post-stabilizer perturbation `e' = φ(K x + e) - φ(K x)` satisfying
`φ(K x + e) = φ(K x) + e'`. -/
def stabilizerResidual
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x e : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  φ (noisyObservation K x e) - φ (K x)

/-- Definitional formula for `stabilizerResidual`. -/
theorem stabilizerResidual_def
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x e : EuclideanSpace ℝ (Fin n)) :
    stabilizerResidual φ K x e = φ (noisyObservation K x e) - φ (K x) := (rfl)

/-- Exact additive decomposition `φ(K x + e) = φ(K x) + e'`. -/
theorem apply_noisyObservation_eq_add_stabilizerResidual
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x e : EuclideanSpace ℝ (Fin n)) :
    φ (noisyObservation K x e) = φ (K x) + stabilizerResidual φ K x e :=
  (add_sub_cancel (φ (K x)) (φ (noisyObservation K x e))).symm

@[simp, grind =]
theorem stabilizerResidual_zero_noise
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    stabilizerResidual φ K x 0 = 0 := by
  simp [stabilizerResidual]

/-- A pre-processing map `φ : ℝ^n → ℝ^n` admits stabilizer bound `L^δ_φ = L ≥ 0` on `(X, K, δ)`
if for every `x ∈ X` and every `e ∈ ℝ^n` with `‖e‖ ≤ δ`, there exist `e' ∈ ℝ^n` and `l ∈ [0, L]`
such that `φ(K x + e) = φ(K x) + e'` and `‖e'‖ = l ‖e‖`. -/
def HasStabilizerConstant (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ x ∈ X, ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ ≤ δ →
    ∃ e' : EuclideanSpace ℝ (Fin n), ∃ l ∈ Set.Icc 0 L,
      φ (noisyObservation K x e) = φ (K x) + e' ∧ ‖e'‖ = l * ‖e‖

/-- Definitional unfolding of `HasStabilizerConstant`. -/
theorem hasStabilizerConstant_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    HasStabilizerConstant X K δ φ L ↔
      0 ≤ L ∧ ∀ x ∈ X, ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ ≤ δ →
        ∃ e' : EuclideanSpace ℝ (Fin n), ∃ l ∈ Set.Icc 0 L,
          φ (noisyObservation K x e) = φ (K x) + e' ∧ ‖e'‖ = l * ‖e‖ := Iff.rfl

/-- `HasStabilizerConstant X K δ φ L` is equivalent to `0 ≤ L` together with the local Lipschitz
bound `‖φ(K x + e) - φ(K x)‖ ≤ L ‖e‖` for all `x ∈ X` and `‖e‖ ≤ δ`. -/
@[simp, grind =]
theorem hasStabilizerConstant_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ} :
    HasStabilizerConstant X K δ φ L ↔
      0 ≤ L ∧ ∀ x ∈ X, ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ ≤ δ →
        ‖φ (noisyObservation K x e) - φ (K x)‖ ≤ L * ‖e‖ := by
  constructor
  · rintro ⟨hL, h⟩
    refine ⟨hL, fun x hx e he ↦ ?_⟩
    obtain ⟨e', l, ⟨_, hlL⟩, hφ, hnorm⟩ := h x hx e he
    have he' : e' = φ (noisyObservation K x e) - φ (K x) := eq_sub_of_add_eq' hφ.symm
    rw [← he', hnorm]
    exact mul_le_mul_of_nonneg_right hlL (norm_nonneg e)
  · rintro ⟨hL, h⟩
    refine ⟨hL, fun x hx e he ↦ ?_⟩
    refine ⟨stabilizerResidual φ K x e, ?_⟩
    by_cases he0 : e = 0
    · refine ⟨0, ⟨le_rfl, hL⟩, apply_noisyObservation_eq_add_stabilizerResidual φ K x e, ?_⟩
      simp [he0]
    · have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he0
      let l := ‖stabilizerResidual φ K x e‖ / ‖e‖
      refine ⟨l, ⟨div_nonneg (norm_nonneg _) he_pos.le, ?_⟩,
        apply_noisyObservation_eq_add_stabilizerResidual φ K x e,
        (div_mul_cancel₀ _ he_pos.ne').symm⟩
      rw [div_le_iff₀ he_pos]
      exact h x hx e he

/-- Characterization of `HasStabilizerConstant` in terms of `Metric.gammaLocalLipConst` centered
at `K x` for `x ∈ X`. -/
theorem hasStabilizerConstant_iff_gammaLocalLipConst
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ} :
    HasStabilizerConstant X K δ φ L ↔
      0 ≤ L ∧ ∀ x ∈ X, Metric.gammaLocalLipConst φ (K x) δ ≤ ENNReal.ofReal L := by
  rw [hasStabilizerConstant_iff]
  refine and_congr_right fun hL ↦ ?_
  constructor
  · intro h x hx
    refine Metric.gammaLocalLipConst_le_of_forall_dist_le hL fun y hy ↦ ?_
    have he : ‖y - K x‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hb := h x hx (y - K x) he
    have hy_obs : noisyObservation K x (y - K x) = y := by
      rw [noisyObservation_def, add_sub_cancel]
    rwa [hy_obs, ← dist_eq_norm] at hb
  · intro h x hx e he
    have hmem : noisyObservation K x e ∈ Metric.closedBall (K x) δ := by
      simpa [Metric.mem_closedBall, dist_eq_norm, noisyObservation_def] using he
    have hle := (Metric.gammaLocalLipConst_le_iff.mp (h x hx)) (noisyObservation K x e) hmem
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hL] at hle
    have hdist := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL dist_nonneg)).mp hle
    simpa [dist_eq_norm, noisyObservation_def] using hdist

/-- A map `φ : ℝ^n → ℝ^n` is a *`δ`-stabilizer with constant `L`* if `φ` is continuous,
`L ∈ [0, 1)`, and `HasStabilizerConstant X K δ φ L` holds. -/
structure IsDeltaStabilizerWith (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (L : ℝ) : Prop where
  /-- `φ` is continuous on `ℝ^n`. -/
  continuous_stabilizer : Continuous φ
  /-- The stabilizer constant `L` belongs to `[0, 1)`. -/
  constant_mem_Ico : L ∈ Set.Ico (0 : ℝ) 1
  /-- `φ` satisfies the local contraction condition with constant `L`. -/
  hasStabilizerConstant : HasStabilizerConstant X K δ φ L

@[simp, grind =]
theorem isDeltaStabilizerWith_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ} :
    IsDeltaStabilizerWith X K δ φ L ↔
      Continuous φ ∧ L ∈ Set.Ico (0 : ℝ) 1 ∧ HasStabilizerConstant X K δ φ L :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- A continuous function `φ : ℝ^n → ℝ^n` is a *`δ`-stabilizer* if there exists `L^δ_φ ∈ [0, 1)`
such that `IsDeltaStabilizerWith X K δ φ L^δ_φ`. -/
def IsDeltaStabilizer (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ L, IsDeltaStabilizerWith X K δ φ L

/-- Definitional unfolding of `IsDeltaStabilizer`. -/
theorem isDeltaStabilizer_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsDeltaStabilizer X K δ φ ↔ ∃ L, IsDeltaStabilizerWith X K δ φ L := Iff.rfl

@[simp, grind =]
theorem isDeltaStabilizer_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsDeltaStabilizer X K δ φ ↔ ∃ L, IsDeltaStabilizerWith X K δ φ L := Iff.rfl

/-- The stabilized reconstructor `ψ̄_θ = ψ_θ ∘ φ` obtained by pre-composing a reconstructor `ψ`
with a pre-processor `φ`. -/
def stabilizedReconstructor
    (ψ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  ψ ∘ φ

/-- Definitional formula for `stabilizedReconstructor`. -/
theorem stabilizedReconstructor_def
    (ψ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    stabilizedReconstructor ψ φ = ψ ∘ φ := (rfl)

@[simp, grind =]
theorem stabilizedReconstructor_apply
    (ψ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y_delta : EuclideanSpace ℝ (Fin n)) :
    stabilizedReconstructor ψ φ y_delta = ψ (φ y_delta) := (rfl)

/-- The set of difference quotients
`{‖φ(K x + e) - φ(K x)‖ / ‖e‖ | x ∈ X, 0 < ‖e‖ ≤ δ}` of a pre-processor `φ`. -/
def stabilizerRatioSet (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  {r | ∃ x ∈ X, ∃ e : EuclideanSpace ℝ (Fin n),
    0 < ‖e‖ ∧ ‖e‖ ≤ δ ∧ r = ‖φ (noisyObservation K x e) - φ (K x)‖ / ‖e‖}

/-- Definitional formula for `stabilizerRatioSet`. -/
theorem stabilizerRatioSet_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    stabilizerRatioSet X K δ φ =
      {r | ∃ x ∈ X, ∃ e : EuclideanSpace ℝ (Fin n),
        0 < ‖e‖ ∧ ‖e‖ ≤ δ ∧ r = ‖φ (noisyObservation K x e) - φ (K x)‖ / ‖e‖} := (rfl)

@[simp, grind =]
theorem mem_stabilizerRatioSet_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    r ∈ stabilizerRatioSet X K δ φ ↔
      ∃ x ∈ X, ∃ e : EuclideanSpace ℝ (Fin n),
        0 < ‖e‖ ∧ ‖e‖ ≤ δ ∧ r = ‖φ (noisyObservation K x e) - φ (K x)‖ / ‖e‖ := Iff.rfl

/-- Extended-real stability constant `C^δ_φ ∈ [-∞, +∞]` of a pre-processor `φ`, avoiding real
`sSup` totalization when `stabilizerRatioSet X K δ φ` is empty or unbounded above. -/
def stabilizerStabilityConstantEReal (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : EReal :=
  sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilizerRatioSet X K δ φ)

/-- Definitional formula for `stabilizerStabilityConstantEReal`. -/
theorem stabilizerStabilityConstantEReal_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    stabilizerStabilityConstantEReal X K δ φ =
      sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilizerRatioSet X K δ φ) := (rfl)

/-- Real-valued stability constant
`C^δ_φ = \sup_{x ∈ X, 0 < ‖e‖ ≤ δ} ‖φ(K x + e) - φ(K x)‖ / ‖e‖` of a pre-processor `φ`. -/
def stabilizerStabilityConstant (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup (stabilizerRatioSet X K δ φ)

/-- Definitional formula for `stabilizerStabilityConstant`. -/
theorem stabilizerStabilityConstant_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    stabilizerStabilityConstant X K δ φ = sSup (stabilizerRatioSet X K δ φ) := (rfl)

end StabilizerDefs

end Papers.arxiv_2305_19774
