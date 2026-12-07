module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Luthfi Shahab, Gabriella Alfa
   Indahsari, Imam Mukhlash, Hadi Susanto, "Hybrid Joint-Selective Optimization: Reduced-Space
   Levenberg-Marquardt Refinement of Low-Dimensional Parameters of Interest", arXiv:2609.37308,
   https://arxiv.org/abs/2609.37308. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

/-!
# Hybrid Joint-Selective Optimization (HJSO): Core Definitions

This module defines the parameter partition, reduced nonlinear least-squares objective,
Levenberg-Marquardt normal system, selective objective compatibility condition, and outer-cycle
recursion for Hybrid Joint-Selective Optimization (HJSO).

## Main declarations

- `ParamVec`: partitioned parameter space `ℝ^p × ℝ^q` with remaining block and POI block.
- `remBlock`, `poiBlock`, `recombineBlock`: projections and recombination of parameter blocks.
- `paramVecEquivSum`: canonical continuous linear equivalence `ParamVec p q ≃L[ℝ] ℝ^{p + q}`.
- `reducedLeastSquaresObj`: reduced nonlinear least-squares objective `Φ(r) = (1 / 2) ‖r‖₂²`.
- `lmNormalMatrix`, `lmRhs`, `IsLMStep`: damped Gauss-Newton / Levenberg-Marquardt linear system.
- `IsSelectiveCompatible`: compatibility `L(θ̄_r, θ_poi) = c Φ(r(θ̄_r, θ_poi)) + C` (`c > 0`).
- `foPhase`, `lmPhase`, `hjsoCycle`, `hjsoRun`: joint phase, selective phase, and outer cycles.

## Source correspondence

- `main.tex` (`arXiv:2609.37308`):
  - Equation `eq:parameter_partition` (lines 340-354): `ParamVec`, `remBlock`, `poiBlock`.
  - Equations `eq:fo_initialization`–`eq:fo_final_update` (lines 418-449): `foPhase`.
  - Equation `eq:reduced_problem` (lines 462-476): `reducedLeastSquaresObj`.
  - Equations `eq:lm_system`–`eq:lm_update` (lines 533-556): `lmNormalMatrix`, `lmRhs`, `IsLMStep`.
  - Equation `eq:reintegrate_parameter` (lines 602-610): `recombineBlock`.
  - Equation `eq:selective_objective_compatibility` (lines 649-655): `IsSelectiveCompatible`.
  - Algorithm `alg:hybrid_fo_lm` (lines 695-806): `hjsoCycle`, `hjsoRun`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37308

open scoped Matrix

/-- Partitioned parameter vector `(θ_r, θ_poi) ∈ ℝ^p × ℝ^q`, separating the high-dimensional
remaining parameter block `θ_r` from the low-dimensional parameters of interest `θ_poi`. -/
abbrev ParamVec (p q : ℕ) :=
  EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)

/-- The remaining parameter block `θ_r ∈ ℝ^p` of a partitioned parameter vector. -/
def remBlock {p q : ℕ} (θ : ParamVec p q) : EuclideanSpace ℝ (Fin p) :=
  θ.1

theorem remBlock_def {p q : ℕ} :
    (remBlock : ParamVec p q → EuclideanSpace ℝ (Fin p)) = Prod.fst := by
  unfold remBlock
  rfl

@[simp]
theorem remBlock_apply {p q : ℕ} (θr : EuclideanSpace ℝ (Fin p))
    (θpoi : EuclideanSpace ℝ (Fin q)) :
    remBlock (θr, θpoi) = θr := by
  unfold remBlock
  rfl

/-- The parameters-of-interest (POI) block `θ_poi ∈ ℝ^q` of a partitioned parameter vector. -/
def poiBlock {p q : ℕ} (θ : ParamVec p q) : EuclideanSpace ℝ (Fin q) :=
  θ.2

theorem poiBlock_def {p q : ℕ} :
    (poiBlock : ParamVec p q → EuclideanSpace ℝ (Fin q)) = Prod.snd := by
  unfold poiBlock
  rfl

@[simp]
theorem poiBlock_apply {p q : ℕ} (θr : EuclideanSpace ℝ (Fin p))
    (θpoi : EuclideanSpace ℝ (Fin q)) :
    poiBlock (θr, θpoi) = θpoi := by
  unfold poiBlock
  rfl

/-- Recombine a frozen remaining parameter block `θ̄_r` with refined POIs `θ_poi`. -/
def recombineBlock {p q : ℕ} (θr : EuclideanSpace ℝ (Fin p))
    (θpoi : EuclideanSpace ℝ (Fin q)) : ParamVec p q :=
  (θr, θpoi)

theorem recombineBlock_def {p q : ℕ} (θr : EuclideanSpace ℝ (Fin p))
    (θpoi : EuclideanSpace ℝ (Fin q)) :
    recombineBlock θr θpoi = (θr, θpoi) := by
  unfold recombineBlock
  rfl

@[simp]
theorem remBlock_recombineBlock {p q : ℕ} (θr : EuclideanSpace ℝ (Fin p))
    (θpoi : EuclideanSpace ℝ (Fin q)) :
    remBlock (recombineBlock θr θpoi) = θr := by
  unfold remBlock recombineBlock
  rfl

@[simp]
theorem poiBlock_recombineBlock {p q : ℕ} (θr : EuclideanSpace ℝ (Fin p))
    (θpoi : EuclideanSpace ℝ (Fin q)) :
    poiBlock (recombineBlock θr θpoi) = θpoi := by
  unfold poiBlock recombineBlock
  rfl

@[simp]
theorem recombineBlock_remBlock_poiBlock {p q : ℕ} (θ : ParamVec p q) :
    recombineBlock (remBlock θ) (poiBlock θ) = θ := by
  unfold recombineBlock remBlock poiBlock
  rfl

/-- Canonical continuous linear equivalence identifying `ParamVec p q` with `ℝ^{p + q}`. -/
noncomputable def paramVecEquivSum (p q : ℕ) :
    ParamVec p q ≃L[ℝ] EuclideanSpace ℝ (Fin (p + q)) :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := p) (m := q)).symm

theorem paramVecEquivSum_def (p q : ℕ) :
    paramVecEquivSum p q = (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := p) (m := q)).symm := by
  unfold paramVecEquivSum
  rfl

@[simp]
theorem paramVecEquivSum_symm_apply (p q : ℕ) (x : EuclideanSpace ℝ (Fin (p + q))) :
    (paramVecEquivSum p q).symm x = EuclideanSpace.finAddEquivProd x := by
  unfold paramVecEquivSum
  rfl

/-- Reduced nonlinear least-squares objective `Φ(r) = (1 / 2) ‖r‖₂²`. -/
noncomputable def reducedLeastSquaresObj {m : ℕ} (r : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ‖r‖ ^ 2

theorem reducedLeastSquaresObj_def {m : ℕ} :
    (reducedLeastSquaresObj : EuclideanSpace ℝ (Fin m) → ℝ) = fun r ↦ (1 / 2 : ℝ) * ‖r‖ ^ 2 := by
  unfold reducedLeastSquaresObj
  rfl

@[simp]
theorem reducedLeastSquaresObj_apply {m : ℕ} (r : EuclideanSpace ℝ (Fin m)) :
    reducedLeastSquaresObj r = (1 / 2 : ℝ) * ‖r‖ ^ 2 := by
  unfold reducedLeastSquaresObj
  rfl

theorem reducedLeastSquaresObj_nonneg {m : ℕ} (r : EuclideanSpace ℝ (Fin m)) :
    0 ≤ reducedLeastSquaresObj r := by
  rw [reducedLeastSquaresObj_apply]
  positivity

theorem reducedLeastSquaresObj_eq_zero_iff {m : ℕ} (r : EuclideanSpace ℝ (Fin m)) :
    reducedLeastSquaresObj r = 0 ↔ r = 0 := by
  rw [reducedLeastSquaresObj_apply]
  simp

/-- Damped Gauss-Newton / Levenberg-Marquardt normal matrix `Jᵀ J + μ I_q`. -/
def lmNormalMatrix {m q : ℕ} (J : Matrix (Fin m) (Fin q) ℝ) (μ : ℝ) :
    Matrix (Fin q) (Fin q) ℝ :=
  Jᵀ * J + μ • (1 : Matrix (Fin q) (Fin q) ℝ)

theorem lmNormalMatrix_def {m q : ℕ} (J : Matrix (Fin m) (Fin q) ℝ) (μ : ℝ) :
    lmNormalMatrix J μ = Jᵀ * J + μ • (1 : Matrix (Fin q) (Fin q) ℝ) := by
  unfold lmNormalMatrix
  rfl

@[simp]
theorem lmNormalMatrix_apply {m q : ℕ} (J : Matrix (Fin m) (Fin q) ℝ) (μ : ℝ) :
    lmNormalMatrix J μ = Jᵀ * J + μ • (1 : Matrix (Fin q) (Fin q) ℝ) := by
  unfold lmNormalMatrix
  rfl

/-- Right-hand side `Jᵀ r` of the Levenberg-Marquardt normal equations. -/
def lmRhs {m q : ℕ} (J : Matrix (Fin m) (Fin q) ℝ) (r : Fin m → ℝ) : Fin q → ℝ :=
  Jᵀ *ᵥ r

theorem lmRhs_def {m q : ℕ} (J : Matrix (Fin m) (Fin q) ℝ) (r : Fin m → ℝ) :
    lmRhs J r = Jᵀ *ᵥ r := by
  unfold lmRhs
  rfl

@[simp]
theorem lmRhs_apply {m q : ℕ} (J : Matrix (Fin m) (Fin q) ℝ) (r : Fin m → ℝ) :
    lmRhs J r = Jᵀ *ᵥ r := by
  unfold lmRhs
  rfl

/-- Relation characterizing a Levenberg-Marquardt step `θ_poi' = θ_poi - Δθ_poi` solving
`(Jᵀ J + μ I_q) Δθ_poi = Jᵀ r`. -/
def IsLMStep {m q : ℕ} (J : Matrix (Fin m) (Fin q) ℝ) (r : Fin m → ℝ) (μ : ℝ)
    (θpoi θpoiNext : EuclideanSpace ℝ (Fin q)) : Prop :=
  lmNormalMatrix J μ *ᵥ (θpoi.ofLp - θpoiNext.ofLp) = lmRhs J r

theorem isLMStep_def {m q : ℕ} (J : Matrix (Fin m) (Fin q) ℝ) (r : Fin m → ℝ) (μ : ℝ)
    (θpoi θpoiNext : EuclideanSpace ℝ (Fin q)) :
    IsLMStep J r μ θpoi θpoiNext ↔
      lmNormalMatrix J μ *ᵥ (θpoi.ofLp - θpoiNext.ofLp) = lmRhs J r := by
  unfold IsLMStep
  rfl

theorem isLMStep_iff_exists_delta {m q : ℕ} (J : Matrix (Fin m) (Fin q) ℝ) (r : Fin m → ℝ)
    (μ : ℝ) (θpoi θpoiNext : EuclideanSpace ℝ (Fin q)) :
    IsLMStep J r μ θpoi θpoiNext ↔
      ∃ Δθ : Fin q → ℝ, lmNormalMatrix J μ *ᵥ Δθ = lmRhs J r ∧
        θpoiNext.ofLp = θpoi.ofLp - Δθ := by
  constructor
  · intro h
    refine ⟨θpoi.ofLp - θpoiNext.ofLp, h, ?_⟩
    abel
  · rintro ⟨Δθ, hsys, hupd⟩
    have hdiff : θpoi.ofLp - θpoiNext.ofLp = Δθ := by
      rw [hupd]
      abel
    rw [isLMStep_def, hdiff]
    exact hsys

/-- Selective objective compatibility with frozen remaining parameters `θ̄_r`:
`L(θ̄_r, θ_poi) = c * Φ(r(θ̄_r, θ_poi)) + C` for some `c > 0` and `C ∈ ℝ` independent of `θ_poi`. -/
def IsSelectiveCompatible {p q m : ℕ} (L : ParamVec p q → ℝ)
    (r : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin m))
    (θrBar : EuclideanSpace ℝ (Fin p)) : Prop :=
  ∃ c C : ℝ, 0 < c ∧
    ∀ θpoi : EuclideanSpace ℝ (Fin q),
      L (recombineBlock θrBar θpoi) = c * reducedLeastSquaresObj (r θrBar θpoi) + C

theorem isSelectiveCompatible_def {p q m : ℕ} (L : ParamVec p q → ℝ)
    (r : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin m))
    (θrBar : EuclideanSpace ℝ (Fin p)) :
    IsSelectiveCompatible L r θrBar ↔
      ∃ c C : ℝ, 0 < c ∧
        ∀ θpoi : EuclideanSpace ℝ (Fin q),
          L (recombineBlock θrBar θpoi) = c * reducedLeastSquaresObj (r θrBar θpoi) + C := by
  unfold IsSelectiveCompatible
  rfl

/-- Joint first-order optimization phase running up to `tFO` iterations with optional early
termination predicate `stopFO`. -/
def foPhase {p q : ℕ} (foUpdate : ParamVec p q → ParamVec p q)
    (stopFO : ParamVec p q → Bool) : ℕ → ParamVec p q → ParamVec p q
  | 0, ϑ => ϑ
  | j + 1, ϑ =>
      let ϑNext := foUpdate ϑ
      if stopFO ϑNext then ϑNext else foPhase foUpdate stopFO j ϑNext

@[simp]
theorem foPhase_zero {p q : ℕ} (foUpdate : ParamVec p q → ParamVec p q)
    (stopFO : ParamVec p q → Bool) (ϑ : ParamVec p q) :
    foPhase foUpdate stopFO 0 ϑ = ϑ := by
  simp only [foPhase]

theorem foPhase_succ {p q : ℕ} (foUpdate : ParamVec p q → ParamVec p q)
    (stopFO : ParamVec p q → Bool) (j : ℕ) (ϑ : ParamVec p q) :
    foPhase foUpdate stopFO (j + 1) ϑ =
      let ϑNext := foUpdate ϑ
      if stopFO ϑNext then ϑNext else foPhase foUpdate stopFO j ϑNext := by
  simp only [foPhase]

/-- Selective Levenberg-Marquardt refinement phase on `θ_poi` with `θ̄_r` frozen, running up to
`tLM` iterations with optional early termination predicate `stopLM`. -/
def lmPhase {p q : ℕ}
    (lmUpdate : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (stopLM : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → Bool)
    (θrBar : EuclideanSpace ℝ (Fin p)) :
    ℕ → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)
  | 0, θpoi => θpoi
  | j + 1, θpoi =>
      let θpoiNext := lmUpdate θrBar θpoi
      if stopLM θrBar θpoiNext then θpoiNext else lmPhase lmUpdate stopLM θrBar j θpoiNext

@[simp]
theorem lmPhase_zero {p q : ℕ}
    (lmUpdate : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (stopLM : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → Bool)
    (θrBar : EuclideanSpace ℝ (Fin p)) (θpoi : EuclideanSpace ℝ (Fin q)) :
    lmPhase lmUpdate stopLM θrBar 0 θpoi = θpoi := by
  simp only [lmPhase]

theorem lmPhase_succ {p q : ℕ}
    (lmUpdate : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (stopLM : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → Bool)
    (θrBar : EuclideanSpace ℝ (Fin p)) (j : ℕ) (θpoi : EuclideanSpace ℝ (Fin q)) :
    lmPhase lmUpdate stopLM θrBar (j + 1) θpoi =
      let θpoiNext := lmUpdate θrBar θpoi
      if stopLM θrBar θpoiNext then θpoiNext else lmPhase lmUpdate stopLM θrBar j θpoiNext := by
  simp only [lmPhase]

/-- One outer cycle of Hybrid Joint-Selective Optimization (HJSO): joint first-order phase,
selective Levenberg-Marquardt POI refinement with `θ̄_r` frozen, and block recombination. -/
def hjsoCycle {p q : ℕ} (foUpdate : ParamVec p q → ParamVec p q)
    (stopFO : ParamVec p q → Bool)
    (lmUpdate : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (stopLM : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → Bool)
    (tFO tLM : ℕ) (θ : ParamVec p q) : ParamVec p q :=
  let θHalf := foPhase foUpdate stopFO tFO θ
  let θrBar := remBlock θHalf
  let θpoiSel := lmPhase lmUpdate stopLM θrBar tLM (poiBlock θHalf)
  recombineBlock θrBar θpoiSel

theorem hjsoCycle_def {p q : ℕ} (foUpdate : ParamVec p q → ParamVec p q)
    (stopFO : ParamVec p q → Bool)
    (lmUpdate : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (stopLM : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → Bool)
    (tFO tLM : ℕ) (θ : ParamVec p q) :
    hjsoCycle foUpdate stopFO lmUpdate stopLM tFO tLM θ =
      let θHalf := foPhase foUpdate stopFO tFO θ
      recombineBlock (remBlock θHalf)
        (lmPhase lmUpdate stopLM (remBlock θHalf) tLM (poiBlock θHalf)) := by
  unfold hjsoCycle
  rfl

/-- Complete `T`-cycle Hybrid Joint-Selective Optimization (HJSO) iteration. -/
def hjsoRun {p q : ℕ} (foUpdate : ParamVec p q → ParamVec p q)
    (stopFO : ParamVec p q → Bool)
    (lmUpdate : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (stopLM : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → Bool)
    (tFO tLM : ℕ) : ℕ → ParamVec p q → ParamVec p q
  | 0, θ₀ => θ₀
  | t + 1, θ₀ =>
      hjsoRun foUpdate stopFO lmUpdate stopLM tFO tLM t
        (hjsoCycle foUpdate stopFO lmUpdate stopLM tFO tLM θ₀)

@[simp]
theorem hjsoRun_zero {p q : ℕ} (foUpdate : ParamVec p q → ParamVec p q)
    (stopFO : ParamVec p q → Bool)
    (lmUpdate : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (stopLM : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → Bool)
    (tFO tLM : ℕ) (θ₀ : ParamVec p q) :
    hjsoRun foUpdate stopFO lmUpdate stopLM tFO tLM 0 θ₀ = θ₀ := by
  simp only [hjsoRun]

theorem hjsoRun_succ {p q : ℕ} (foUpdate : ParamVec p q → ParamVec p q)
    (stopFO : ParamVec p q → Bool)
    (lmUpdate : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (stopLM : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → Bool)
    (tFO tLM t : ℕ) (θ₀ : ParamVec p q) :
    hjsoRun foUpdate stopFO lmUpdate stopLM tFO tLM (t + 1) θ₀ =
      hjsoRun foUpdate stopFO lmUpdate stopLM tFO tLM t
        (hjsoCycle foUpdate stopFO lmUpdate stopLM tFO tLM θ₀) := by
  simp only [hjsoRun]

end Papers.arxiv_2609_37308
