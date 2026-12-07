module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Chouchoulis, Jochen Schütz,
   "Jacobian-free implicit MDRK methods for stiff systems of ODEs", arXiv:2302.02882 (v1),
   https://arxiv.org/abs/2302.02882v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.TaylorJet.Basic
public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredStencilOrder
public import Papers.arxiv_2302_02882.StiffJets

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof

/-!
# Centered Stencil Operators and Recursive Approximate Taylor Time Derivatives

This module formalizes Section 2.1 (up to Eq. (11)) of Chouchoulis and Schütz
(`arXiv:2302.02882v1`):

1. **Temporal grid, centered stencils, and Lemma 1** (`timeLevel`, `stageTimeLevel`,
   `centeredIndexStencil`, `seqStencilVec`, `trajStencilVec`, `centeredStencil_accuracy_at`,
   `centeredStencil_accuracy_trajStencilVec`): uniform grid $t^n = n\Delta t$, stage abscissae
   $t^{n,l} = t^n + c_l \Delta t$, locally centered $(2p+1)$-node stencils
   $\langle z \rangle = (z-p, \dots, z+p)^T$, and $\mathcal{O}(\Delta t^\omega)$ derivative
   accuracy ($\omega = 2p - 2\lfloor (k-1)/2 \rfloor$).
2. **Recursive approximate Taylor time derivatives** (`approxTimeDeriv`, `approxTaylorArg`,
   `approxShiftedFlux`, `scaledApproxTimeDeriv`): Baeza–Chouchoulis–Schütz recursive centered
   finite-difference approximations $\widetilde{y}^{(k)}$, denominator-free scaled operators
   $\widetilde{\Psi}_k$, exactness on continuous linear vector fields for $k - 1 \le 2p$,
   uniform closed-ball $\mathcal{O}(|\Delta t|^{2p+2})$ step-scaled error bounds on Banach spaces,
   and pointwise $\mathcal{O}(\Delta t^{r-k+1})$ asymptotic accuracy.

## Main declarations

* `timeLevel`, `stageTimeLevel`, `centeredIndexStencil`, `seqStencilVec`, `trajStencilVec`,
  `centeredStencil_accuracy_at`, `centeredStencil_accuracy_trajStencilVec`.
* `approxTimeDeriv`, `approxTaylorArg`, `approxShiftedFlux`, `scaledApproxTimeDeriv`,
  `smul_pow_pred_approxTimeDeriv_eq_scaled`, `smul_pow_approxTimeDeriv_eq_smul_scaled`.
* `approxTimeDeriv_clm`, `approxTimeDeriv_clm_eq_autonomousJet`.
* `approxTimeDeriv_uniform_closedBall_bound`, `approxTimeDeriv_sub_autonomousJet_isBigO`,
  `approxTimeDeriv_sub_autonomousJet_isBigO_of_le`.

## Source correspondence

* `arXiv:2302.02882v1`, `sec_mdrk.tex` (, ,
  , Definition 2, Lemma 1 ):
  Section 1 declarations.
* `arXiv:2302.02882v1`, `sec_mdrk.tex` and `sec_DerSol.tex`: Section 2 declarations.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_02882

open Asymptotics Filter Finset NumericalAnalysis Set
open scoped ContDiff Nat Topology

/-! ### 1. Temporal Grid, Centered Stencil Indexing, and Lemma 1 -/

section TemporalGridAndStencil

/-- Temporal grid level `t^n = n * Δt` for integer step index `n : ℤ`. -/
def timeLevel (Δt : ℝ) (n : ℤ) : ℝ := (n : ℝ) * Δt

theorem timeLevel_def (Δt : ℝ) : timeLevel Δt = fun n : ℤ ↦ (n : ℝ) * Δt := rfl

@[simp, grind =]
theorem timeLevel_apply (Δt : ℝ) (n : ℤ) : timeLevel Δt n = (n : ℝ) * Δt := rfl

theorem timeLevel_zero (Δt : ℝ) : timeLevel Δt 0 = 0 := by simp [timeLevel_apply]

theorem timeLevel_natCast (Δt : ℝ) (n : ℕ) : timeLevel Δt (n : ℤ) = (n : ℝ) * Δt := by
  simp [timeLevel_apply]

/-- Stage time level `t^{n,l} = t^n + c_l * Δt` associated with abscissa `c`. -/
def stageTimeLevel (Δt : ℝ) (n : ℤ) (c : ℝ) : ℝ := timeLevel Δt n + c * Δt

theorem stageTimeLevel_def (Δt : ℝ) (n : ℤ) (c : ℝ) :
    stageTimeLevel Δt n c = timeLevel Δt n + c * Δt := rfl

@[simp, grind =]
theorem stageTimeLevel_apply (Δt : ℝ) (n : ℤ) (c : ℝ) :
    stageTimeLevel Δt n c = (n : ℝ) * Δt + c * Δt := rfl

/-- Locally centered `(2 * p + 1)`-node index stencil `⟨z⟩ = (z - p, ..., z + p)`. -/
def centeredIndexStencil (p : ℕ) (z : ℤ) (j : Fin (2 * p + 1)) : ℤ := z - (p : ℤ) + (j : ℤ)

theorem centeredIndexStencil_def (p : ℕ) (z : ℤ) :
    centeredIndexStencil p z = fun j : Fin (2 * p + 1) ↦ z - (p : ℤ) + (j : ℤ) := rfl

@[simp, grind =]
theorem centeredIndexStencil_apply (p : ℕ) (z : ℤ) (j : Fin (2 * p + 1)) :
    centeredIndexStencil p z j = z - (p : ℤ) + (j : ℤ) := rfl

/-- Leftmost index of `centeredIndexStencil p z` is `z - p`. -/
theorem centeredIndexStencil_zero (p : ℕ) (z : ℤ) : centeredIndexStencil p z 0 = z - (p : ℤ) := by
  simp

/-- Central index of `centeredIndexStencil p z` is `z`. -/
theorem centeredIndexStencil_center (p : ℕ) (z : ℤ) :
    centeredIndexStencil p z (centeredCenter p) = z := by
  simp [centeredIndexStencil_apply, val_centeredCenter]

/-- Rightmost index of `centeredIndexStencil p z` is `z + p`. -/
theorem centeredIndexStencil_last (p : ℕ) (z : ℤ) :
    centeredIndexStencil p z ⟨2 * p, by omega⟩ = z + (p : ℤ) := by
  simp only [centeredIndexStencil_apply]; omega

/-- Real-valued offset of `centeredIndexStencil p z j` from `z` equals `centeredNodes p j`. -/
theorem centeredIndexStencil_sub_eq_centeredNodes (p : ℕ) (z : ℤ) (j : Fin (2 * p + 1)) :
    (centeredIndexStencil p z j : ℝ) - (z : ℝ) = centeredNodes p j := by
  simp only [centeredIndexStencil_apply, centeredNodes_apply, Int.cast_add, Int.cast_sub,
    Int.cast_natCast]; ring

/-- Time-level shift along the centered index stencil:
`timeLevel Δt (centeredIndexStencil p n j) = timeLevel Δt n + centeredNodes p j * Δt`. -/
theorem timeLevel_centeredIndexStencil (p : ℕ) (Δt : ℝ) (n : ℤ) (j : Fin (2 * p + 1)) :
    timeLevel Δt (centeredIndexStencil p n j) = timeLevel Δt n + centeredNodes p j * Δt := by
  simp only [timeLevel_apply, centeredIndexStencil_apply, centeredNodes_apply, Int.cast_add,
    Int.cast_sub, Int.cast_natCast]; ring

/-- Discrete stencil evaluation vector `y^{⟨n⟩} = (y^{n-p}, ..., y^{n+p})`. -/
def seqStencilVec {E : Type*} (p : ℕ) (ySeq : ℤ → E) (n : ℤ) (j : Fin (2 * p + 1)) : E :=
  ySeq (centeredIndexStencil p n j)

theorem seqStencilVec_def {E : Type*} (p : ℕ) (ySeq : ℤ → E) (n : ℤ) :
    seqStencilVec p ySeq n = fun j : Fin (2 * p + 1) ↦ ySeq (centeredIndexStencil p n j) := rfl

@[simp, grind =]
theorem seqStencilVec_apply {E : Type*} (p : ℕ) (ySeq : ℤ → E) (n : ℤ) (j : Fin (2 * p + 1)) :
    seqStencilVec p ySeq n j = ySeq (centeredIndexStencil p n j) := rfl

/-- Trajectory stencil evaluation vector `y(t^{⟨n⟩}) = (y(t^{n-p}), ..., y(t^{n+p}))`. -/
def trajStencilVec {E : Type*} (p : ℕ) (y : ℝ → E) (Δt : ℝ) (n : ℤ) (j : Fin (2 * p + 1)) : E :=
  y (timeLevel Δt (centeredIndexStencil p n j))

theorem trajStencilVec_def {E : Type*} (p : ℕ) (y : ℝ → E) (Δt : ℝ) (n : ℤ) :
    trajStencilVec p y Δt n = fun j : Fin (2 * p + 1) ↦
      y (timeLevel Δt (centeredIndexStencil p n j)) := rfl

@[simp, grind =]
theorem trajStencilVec_apply {E : Type*} (p : ℕ) (y : ℝ → E) (Δt : ℝ) (n : ℤ)
    (j : Fin (2 * p + 1)) :
    trajStencilVec p y Δt n j = y (timeLevel Δt (centeredIndexStencil p n j)) := rfl

/-- `trajStencilVec p y Δt n` equals `j ↦ y(t^n + (j - p) * Δt)`. -/
theorem trajStencilVec_eq_shift {E : Type*} (p : ℕ) (y : ℝ → E) (Δt : ℝ) (n : ℤ) :
    trajStencilVec p y Δt n = fun j : Fin (2 * p + 1) ↦
      y (timeLevel Δt n + centeredNodes p j * Δt) := by
  ext j; rw [trajStencilVec_apply, timeLevel_centeredIndexStencil]

/-- For `1 ≤ k`, `(k + 1) / 2 ≤ p`, and `y : ℝ → E` being `C^{k + ω}` at `t₀`
(`ω = centeredAccuracyOrder p k`), `P^{(k)}(j ↦ y(t₀ + (j - p) Δt)) - y^{(k)}(t₀) = O(Δt^ω)`
(Carrillo–Parés; Zorío et al.). -/
theorem centeredStencil_accuracy_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p k : ℕ} (hk1 : 1 ≤ k) (hkp : (k + 1) / 2 ≤ p) {y : ℝ → E} {t₀ : ℝ}
    (hy : ContDiffAt ℝ (k + centeredAccuracyOrder p k : ℕ) y t₀) :
    (fun Δt : ℝ ↦ centeredStencilDeriv p k Δt (fun j ↦ y (t₀ + centeredNodes p j * Δt)) -
      iteratedDeriv k y t₀) =O[𝓝[≠] (0 : ℝ)] fun Δt : ℝ ↦ Δt ^ centeredAccuracyOrder p k :=
  centeredStencilDeriv_sub_iteratedDeriv_isBigO_of_div_le hk1 hkp hy

/-- Trajectory-stencil accuracy bridge: evaluating `P^{(k)}` on `trajStencilVec` centered at `t₀`
reproduces `y^{(k)}(t₀)` up to `O(Δt^ω)` as `Δt → 0`. -/
theorem centeredStencil_accuracy_trajStencilVec {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p k : ℕ} (hk1 : 1 ≤ k) (hkp : (k + 1) / 2 ≤ p) {y : ℝ → E} {t₀ : ℝ}
    (hy : ContDiffAt ℝ (k + centeredAccuracyOrder p k : ℕ) y t₀) :
    (fun Δt : ℝ ↦ centeredStencilDeriv p k Δt (trajStencilVec p (fun s ↦ y (t₀ + s)) Δt 0) -
      iteratedDeriv k y t₀) =O[𝓝[≠] (0 : ℝ)] fun Δt : ℝ ↦ Δt ^ centeredAccuracyOrder p k := by
  refine (centeredStencil_accuracy_at hk1 hkp hy).congr' (Eventually.of_forall fun Δt ↦ ?_)
    EventuallyEq.rfl
  have hEq : trajStencilVec p (fun s ↦ y (t₀ + s)) Δt 0 =
      fun j ↦ y (t₀ + centeredNodes p j * Δt) := by
    ext j
    rw [trajStencilVec_apply, timeLevel_centeredIndexStencil, timeLevel_zero, zero_add]
  dsimp only
  rw [hEq]
end TemporalGridAndStencil

/-! ### 2. Recursive Approximate Taylor Time Derivatives -/

section ApproximateDerivatives

section AlgebraicApprox

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma sum_Icc_one_eq_sum_fin {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → α) :
    ∑ i ∈ Finset.Icc 1 m, f i = ∑ i : Fin m, f (i.1 + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ f (n + 1))]
  refine Finset.sum_bij (fun i _ ↦ i - 1)
    (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
    (fun a ha b hb hab ↦ by rw [Finset.mem_Icc] at ha hb; omega)
    (fun n hn ↦ ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega,
      by rw [Finset.mem_range] at hn; omega⟩, Nat.add_sub_cancel n 1⟩)
    fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [Nat.sub_add_cancel hi.1]

/-- Recursive approximate Taylor time derivatives computed from centered finite differences of
flux evaluations along local Taylor reconstructions. -/
noncomputable def approxTimeDeriv (p : ℕ) (Φ : E → E) (Δt : ℝ) : ℕ → E → E
  | 0 => fun y ↦ y
  | 1 => fun y ↦ Φ y
  | m + 2 => fun y ↦ centeredStencilDeriv p (m + 1) Δt (fun j ↦
      Φ (y + ∑ i : Fin (m + 1),
        (((centeredNodes p j * Δt) ^ (i.1 + 1)) / ((i.1 + 1).factorial : ℝ)) •
          approxTimeDeriv p Φ Δt (i.1 + 1) y))
termination_by k => k

@[simp, grind =] theorem approxTimeDeriv_zero (p : ℕ) (Φ : E → E) (Δt : ℝ) (y : E) :
    approxTimeDeriv p Φ Δt 0 y = y := by rw [approxTimeDeriv]

@[simp, grind =] theorem approxTimeDeriv_one (p : ℕ) (Φ : E → E) (Δt : ℝ) (y : E) :
    approxTimeDeriv p Φ Δt 1 y = Φ y := by rw [approxTimeDeriv]

/-- Local degree-`m` approximate Taylor argument
`y + ∑_{i=1}^m ((centeredNodes p j * Δt)^i / i!) • approxTimeDeriv p Φ Δt i y`. -/
noncomputable def approxTaylorArg (p : ℕ) (Φ : E → E) (Δt : ℝ) (m : ℕ) (y : E)
    (j : Fin (2 * p + 1)) : E :=
  y + ∑ i ∈ Finset.Icc 1 m,
    (((centeredNodes p j * Δt) ^ i) / (i.factorial : ℝ)) • approxTimeDeriv p Φ Δt i y

theorem approxTaylorArg_def (p : ℕ) (Φ : E → E) (Δt : ℝ) (m : ℕ) (y : E) :
    approxTaylorArg p Φ Δt m y = fun j ↦ y + ∑ i ∈ Finset.Icc 1 m,
      (((centeredNodes p j * Δt) ^ i) / (i.factorial : ℝ)) • approxTimeDeriv p Φ Δt i y := rfl

@[simp, grind =] theorem approxTaylorArg_apply (p : ℕ) (Φ : E → E) (Δt : ℝ) (m : ℕ) (y : E)
    (j : Fin (2 * p + 1)) :
    approxTaylorArg p Φ Δt m y j = y + ∑ i ∈ Finset.Icc 1 m,
      (((centeredNodes p j * Δt) ^ i) / (i.factorial : ℝ)) • approxTimeDeriv p Φ Δt i y := rfl

/-- Shifted approximate flux stencil `j ↦ Φ (approxTaylorArg p Φ Δt m y j)`. -/
noncomputable def approxShiftedFlux (p : ℕ) (Φ : E → E) (Δt : ℝ) (m : ℕ) (y : E)
    (j : Fin (2 * p + 1)) : E :=
  Φ (approxTaylorArg p Φ Δt m y j)

theorem approxShiftedFlux_def (p : ℕ) (Φ : E → E) (Δt : ℝ) (m : ℕ) (y : E) :
    approxShiftedFlux p Φ Δt m y = fun j ↦ Φ (approxTaylorArg p Φ Δt m y j) := rfl

@[simp, grind =] theorem approxShiftedFlux_apply (p : ℕ) (Φ : E → E) (Δt : ℝ) (m : ℕ) (y : E)
    (j : Fin (2 * p + 1)) :
    approxShiftedFlux p Φ Δt m y j = Φ (approxTaylorArg p Φ Δt m y j) := rfl

/-- Recursive unfolding of `approxTimeDeriv p Φ Δt (m + 2)` via `approxShiftedFlux`. -/
@[simp, grind =] theorem approxTimeDeriv_add_two (p : ℕ) (Φ : E → E) (Δt : ℝ) (m : ℕ) (y : E) :
    approxTimeDeriv p Φ Δt (m + 2) y =
      centeredStencilDeriv p (m + 1) Δt (approxShiftedFlux p Φ Δt (m + 1) y) := by
  rw [approxTimeDeriv]
  refine congrArg (centeredStencilDeriv p (m + 1) Δt) (funext fun j ↦ ?_)
  rw [approxShiftedFlux_apply, approxTaylorArg_apply, sum_Icc_one_eq_sum_fin]

/-- Unfolding of `approxTimeDeriv p Φ Δt k` for any `2 ≤ k`. -/
theorem approxTimeDeriv_of_two_le (p : ℕ) (Φ : E → E) (Δt : ℝ) {k : ℕ} (hk : 2 ≤ k) (y : E) :
    approxTimeDeriv p Φ Δt k y =
      centeredStencilDeriv p (k - 1) Δt (approxShiftedFlux p Φ Δt (k - 1) y) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp

/-- Denominator-free scaled approximate jet equal to `Δt^{k-1} • approxTimeDeriv p Φ Δt k`
for `Δt ≠ 0` and `k ≥ 1`. -/
noncomputable def scaledApproxTimeDeriv (p : ℕ) (Φ : E → E) (Δt : ℝ) : ℕ → E → E
  | 0 => fun y ↦ y
  | 1 => fun y ↦ Φ y
  | m + 2 => fun y ↦ ∑ j : Fin (2 * p + 1), centeredDiffWeight p (m + 1) j •
      Φ (y + Δt • ∑ i : Fin (m + 1),
        (((centeredNodes p j) ^ (i.1 + 1)) / ((i.1 + 1).factorial : ℝ)) •
          scaledApproxTimeDeriv p Φ Δt (i.1 + 1) y)
termination_by k => k

@[simp, grind =] theorem scaledApproxTimeDeriv_zero (p : ℕ) (Φ : E → E) (Δt : ℝ) (y : E) :
    scaledApproxTimeDeriv p Φ Δt 0 y = y := by rw [scaledApproxTimeDeriv]

@[simp, grind =] theorem scaledApproxTimeDeriv_one (p : ℕ) (Φ : E → E) (Δt : ℝ) (y : E) :
    scaledApproxTimeDeriv p Φ Δt 1 y = Φ y := by rw [scaledApproxTimeDeriv]

/-- Recursive unfolding of `scaledApproxTimeDeriv p Φ Δt (m + 2)`. -/
theorem scaledApproxTimeDeriv_add_two (p : ℕ) (Φ : E → E) (Δt : ℝ) (m : ℕ) (y : E) :
    scaledApproxTimeDeriv p Φ Δt (m + 2) y =
      ∑ j : Fin (2 * p + 1), centeredDiffWeight p (m + 1) j •
        Φ (y + Δt • ∑ i ∈ Finset.Icc 1 (m + 1),
          (((centeredNodes p j) ^ i) / (i.factorial : ℝ)) • scaledApproxTimeDeriv p Φ Δt i y) := by
  rw [scaledApproxTimeDeriv]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [sum_Icc_one_eq_sum_fin]

/-- At `Δt = 0`, `scaledApproxTimeDeriv p Φ 0 k y = 0` for all `2 ≤ k`. -/
theorem scaledApproxTimeDeriv_zero_step (p : ℕ) (Φ : E → E) {k : ℕ} (hk : 2 ≤ k) (y : E) :
    scaledApproxTimeDeriv p Φ 0 k y = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [scaledApproxTimeDeriv_add_two]
  simp only [zero_smul, add_zero, ← Finset.sum_smul,
    sum_centeredDiffWeight_eq_zero_of_pos (Nat.succ_pos m), zero_smul]

/-- **Exact rescaling relation** between `approxTimeDeriv` and `scaledApproxTimeDeriv`:
for `Δt ≠ 0` and `1 ≤ k`, `Δt ^ (k - 1) • approxTimeDeriv p Φ Δt k y =
scaledApproxTimeDeriv p Φ Δt k y`. -/
theorem smul_pow_pred_approxTimeDeriv_eq_scaled (p : ℕ) (Φ : E → E) {Δt : ℝ} (hΔt : Δt ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) (y : E) :
    Δt ^ (k - 1) • approxTimeDeriv p Φ Δt k y = scaledApproxTimeDeriv p Φ Δt k y := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 => simp
    | m + 2 =>
      rw [show m + 2 - 1 = m + 1 from rfl, approxTimeDeriv_add_two, centeredStencilDeriv_apply,
        smul_smul, mul_inv_cancel₀ (pow_ne_zero (m + 1) hΔt), one_smul,
        scaledApproxTimeDeriv_add_two]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 2; rw [approxShiftedFlux_apply, approxTaylorArg_apply]; congr 2; rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [← ih i (by omega) hi.1, smul_smul, smul_smul, mul_pow]
      congr 1
      have hpow : Δt ^ i = Δt * Δt ^ (i - 1) := by
        cases i with
        | zero => omega
        | succ i' => rw [Nat.add_sub_cancel, pow_succ']
      rw [hpow]; ring

/-- Step-multiplied rescaling relation: for `Δt ≠ 0` and `1 ≤ k`,
`Δt ^ k • approxTimeDeriv p Φ Δt k y = Δt • scaledApproxTimeDeriv p Φ Δt k y`. -/
theorem smul_pow_approxTimeDeriv_eq_smul_scaled (p : ℕ) (Φ : E → E) {Δt : ℝ} (hΔt : Δt ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) (y : E) :
    Δt ^ k • approxTimeDeriv p Φ Δt k y = Δt • scaledApproxTimeDeriv p Φ Δt k y := by
  have hpow : Δt ^ k = Δt * Δt ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ k' => rw [Nat.add_sub_cancel, pow_succ']
  rw [hpow, mul_smul, smul_pow_pred_approxTimeDeriv_eq_scaled p Φ hΔt hk y]

end AlgebraicApprox

section LinearExactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Exactness on continuous linear vector fields**: for any `A : E →L[ℝ] E`, `1 ≤ k`,
`k - 1 ≤ 2 * p`, and `Δt ≠ 0`, the approximate Taylor derivative equals `(A ^ k) y`. -/
theorem approxTimeDeriv_clm (p : ℕ) (A : E →L[ℝ] E) {Δt : ℝ} (hΔt : Δt ≠ 0) {k : ℕ}
    (hk1 : 1 ≤ k) (hkp : k - 1 ≤ 2 * p) (y : E) :
    approxTimeDeriv p (fun z ↦ A z) Δt k y = (A ^ k) y := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 => simp
    | m + 2 =>
      rw [approxTimeDeriv_add_two]
      have harg : approxShiftedFlux p (fun z ↦ A z) Δt (m + 1) y =
          fun j ↦ ∑ i ∈ Finset.range ((m + 1) + 1),
            (((0 : ℝ) + centeredNodes p j * Δt) - (0 : ℝ)) ^ i •
              ((i.factorial : ℝ)⁻¹ • A ((A ^ i) y)) := by
        ext j
        rw [approxShiftedFlux_apply, approxTaylorArg_apply, map_add, map_sum,
          Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos (m + 1))]
        simp only [zero_add, sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
          one_smul]
        congr 1; rw [show Finset.Ico 1 (m + 1 + 1) = Finset.Icc 1 (m + 1) by ext i; simp]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [ih i (by rw [Finset.mem_Icc] at hi; omega) (Finset.mem_Icc.mp hi).1
          (by rw [Finset.mem_Icc] at hi; omega), map_smul, smul_smul, div_eq_mul_inv]
      have hlt : m + 1 < (m + 1) + centeredAccuracyOrder p (m + 1) := by
        have h1 := one_le_centeredAccuracyOrder (p := p) (k := m + 1) (Nat.succ_pos m) (by omega)
        omega
      rw [harg, centeredStencilDeriv_sum_pow_smul (Nat.succ_pos m) (by omega) hlt hΔt 0]
      simp only [le_refl, ↓reduceIte, smul_smul,
        mul_inv_cancel₀ (by positivity : ((m + 1).factorial : ℝ) ≠ 0), one_smul]
      rw [pow_succ' A (m + 1)]; rfl

/-- Bridge combining `approxTimeDeriv_clm` with `ODE.autonomousJet_clm`. -/
theorem approxTimeDeriv_clm_eq_autonomousJet (p : ℕ) (A : E →L[ℝ] E) {Δt : ℝ} (hΔt : Δt ≠ 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hkp : k - 1 ≤ 2 * p) (y : E) :
    approxTimeDeriv p (fun z ↦ A z) Δt k y = ODE.autonomousJet (fun z ↦ A z) k y := by
  rw [approxTimeDeriv_clm p A hΔt hk1 hkp y, ODE.autonomousJet_clm]

end LinearExactness

section BanachApproximationAccuracy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma abs_centeredNodes_le_add_one (p : ℕ) (j : Fin (2 * p + 1)) :
    |centeredNodes p j| ≤ (p : ℝ) + 1 := by
  rw [centeredNodes_apply, abs_le]
  have hj : (j : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j.2
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j.1]

private lemma inf'_pos_fin {n : ℕ} (f : Fin (n + 1) → ℝ) (hf : ∀ i, 0 < f i) :
    0 < Finset.univ.inf' Finset.univ_nonempty f := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f; rw [hi]; exact hf i

private lemma iteratedDeriv_autonomousTaylorStep_zero (Φ : E → E) (m : ℕ) (u : E) :
    ∀ j ≤ m, iteratedDeriv j (ODE.autonomousTaylorStep Φ m u) 0 = ODE.autonomousJet Φ j u := by
  intro j hjm
  have hfun : ODE.autonomousTaylorStep Φ m u =
      fun t : ℝ ↦ ∑ n ∈ Finset.range (m + 1),
        (t ^ n) • ((n.factorial : ℝ)⁻¹ • ODE.autonomousJet Φ n u) := by
    ext t; rw [ODE.autonomousTaylorStep_def]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [smul_smul, div_eq_mul_inv]
  rw [hfun, show iteratedDeriv j (fun t : ℝ ↦ ∑ n ∈ Finset.range (m + 1),
      (t ^ n) • ((n.factorial : ℝ)⁻¹ • ODE.autonomousJet Φ n u)) 0 =
    ∑ n ∈ Finset.range (m + 1),
      iteratedDeriv j (fun t : ℝ ↦ (t ^ n) • ((n.factorial : ℝ)⁻¹ • ODE.autonomousJet Φ n u)) 0 by
    simpa only [iteratedDerivWithin_univ, id_eq] using
      iteratedDerivWithin_fun_sum (Set.mem_univ (0 : ℝ)) uniqueDiffOn_univ fun n _ ↦
        (((contDiff_id.pow n).smul_const
          ((n.factorial : ℝ)⁻¹ • ODE.autonomousJet Φ n u)).contDiffAt
            (n := (j : ℕ∞ω))).contDiffWithinAt]
  have hterm : ∀ n ∈ Finset.range (m + 1),
      iteratedDeriv j (fun t : ℝ ↦ (t ^ n) • ((n.factorial : ℝ)⁻¹ • ODE.autonomousJet Φ n u)) 0 =
        if j = n then ODE.autonomousJet Φ n u else 0 := fun n _ ↦ by
    have h := iteratedDerivWithin_smul_const (Set.mem_univ (0 : ℝ)) uniqueDiffOn_univ
      ((contDiff_id.pow n).contDiffAt (n := (j : ℕ∞ω))).contDiffWithinAt
      ((n.factorial : ℝ)⁻¹ • ODE.autonomousJet Φ n u)
    rw [iteratedDerivWithin_univ, iteratedDerivWithin_univ] at h
    dsimp only [id_eq] at h
    rw [h, iteratedDeriv_fun_pow_zero]
    split_ifs with hjn
    · subst hjn
      rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)), one_smul]
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single j]
  · simp
  · intro n _ hnj; simp [hnj.symm]
  · intro hj; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjm)) hj

private lemma iteratedDeriv_comp_autonomousTaylorStep_zero [CompleteSpace E]
    {Φ : E → E} {m : ℕ} (hΦ : ContDiff ℝ (max 1 m : ℕ) Φ) (u : E) :
    iteratedDeriv m (fun t : ℝ ↦ Φ (ODE.autonomousTaylorStep Φ m u t)) 0 =
      ODE.autonomousJet Φ (m + 1) u := by
  have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by exact_mod_cast le_max_left 1 m)
  have hΦm : ContDiff ℝ (m : ℕ∞ω) Φ := hΦ.of_le (by exact_mod_cast le_max_right 1 m)
  obtain ⟨ε, hε, a, r, L, K, hr, hPL⟩ := IsPicardLindelof.of_contDiffAt_one hΦ1.contDiffAt
  obtain ⟨α, hα0, hα_deriv⟩ :=
    (hPL 0).exists_eq_forall_mem_Icc_hasDerivWithinAt (Metric.mem_closedBall_self hr.le)
  have hopen : IsOpen (Ioo (-ε) ε) := isOpen_Ioo
  have h0_mem : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hα_sol : ∀ t ∈ Ioo (-ε) ε, HasDerivAt α (Φ (α t)) t := fun t ht ↦
    (hα_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivAt
      (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
  have hα_cd : ContDiffAt ℝ (m : ℕ∞ω) α 0 :=
    ((ODE.contDiffOn_of_hasDerivAt_autonomous hopen hα_sol hΦm).contDiffAt
      (hopen.mem_nhds h0_mem)).of_le (by exact_mod_cast Nat.le_succ m)
  have hP_cd : ContDiffAt ℝ (m : ℕ∞ω) (ODE.autonomousTaylorStep Φ m u) 0 := by
    have hcd : ContDiff ℝ (m : ℕ∞ω) (ODE.autonomousTaylorStep Φ m u) := by
      rw [show ODE.autonomousTaylorStep Φ m u = fun t ↦ ∑ n ∈ Finset.range (m + 1),
        (t ^ n / (n.factorial : ℝ)) • ODE.autonomousJet Φ n u from
          funext (ODE.autonomousTaylorStep_def Φ m u)]
      exact ContDiff.sum fun n _ ↦ ((contDiff_id.pow n).div_const _).smul_const _
    exact hcd.contDiffAt
  have hjet : ∀ j ≤ m, iteratedDeriv j (ODE.autonomousTaylorStep Φ m u) 0 = iteratedDeriv j α 0 :=
    fun j hjm ↦ by
      rw [iteratedDeriv_autonomousTaylorStep_zero Φ m u j hjm,
        ODE.iteratedDeriv_eq_autonomousJet_on hopen hα_sol hΦm
          (by exact_mod_cast (Nat.sub_le j 1).trans hjm) h0_mem, hα0]
  have hcomp := TaylorJet.iteratedDeriv_comp_eq_of_eq_jet hP_cd hα_cd hjet
    (hΦm.contDiffAt (x := ODE.autonomousTaylorStep Φ m u 0)) m le_rfl
  rw [Function.comp_def] at hcomp; rw [hcomp, ← hα0]
  exact iteratedDeriv_comp_flux_eq_autonomousJet hopen hα_sol hΦm h0_mem

private lemma norm_iteratedDeriv_autonomousTaylorStep_le (Φ : E → E) (m : ℕ) (u : E)
    {M t : ℝ} (hM : ∀ n ≤ m, ‖ODE.autonomousJet Φ n u‖ ≤ M) (hM0 : 0 ≤ M) (ht : |t| ≤ 1) (i : ℕ) :
    ‖iteratedDeriv i (ODE.autonomousTaylorStep Φ m u) t‖ ≤
      (m + 1 : ℝ) * (m.factorial : ℝ) * M := by
  have hfun : ODE.autonomousTaylorStep Φ m u =
      fun s : ℝ ↦ ∑ n ∈ Finset.range (m + 1),
        (s ^ n) • ((n.factorial : ℝ)⁻¹ • ODE.autonomousJet Φ n u) := by
    ext s; rw [ODE.autonomousTaylorStep_def]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [smul_smul, div_eq_mul_inv]
  rw [hfun, show iteratedDeriv i (fun s : ℝ ↦ ∑ n ∈ Finset.range (m + 1),
      (s ^ n) • ((n.factorial : ℝ)⁻¹ • ODE.autonomousJet Φ n u)) t =
    ∑ n ∈ Finset.range (m + 1),
      iteratedDeriv i (fun s : ℝ ↦ (s ^ n) • ((n.factorial : ℝ)⁻¹ • ODE.autonomousJet Φ n u)) t by
    simpa only [iteratedDerivWithin_univ, id_eq] using
      iteratedDerivWithin_fun_sum (Set.mem_univ t) uniqueDiffOn_univ fun n _ ↦
        (((contDiff_id.pow n).smul_const
          ((n.factorial : ℝ)⁻¹ • ODE.autonomousJet Φ n u)).contDiffAt
            (n := (i : ℕ∞ω))).contDiffWithinAt]
  refine (norm_sum_le _ _).trans ?_
  calc
    (∑ n ∈ Finset.range (m + 1), _) ≤ ∑ _n ∈ Finset.range (m + 1), (m.factorial : ℝ) * M := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have h := iteratedDerivWithin_smul_const (Set.mem_univ t) uniqueDiffOn_univ
        ((contDiff_id.pow n).contDiffAt (n := (i : ℕ∞ω))).contDiffWithinAt
        ((n.factorial : ℝ)⁻¹ • ODE.autonomousJet Φ n u)
      rw [iteratedDerivWithin_univ, iteratedDerivWithin_univ] at h
      dsimp only [id_eq] at h
      rw [h, iteratedDeriv_pow, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul, Nat.abs_cast, abs_pow, abs_inv, Nat.abs_cast]
      have hdesc : (n.descFactorial i : ℝ) ≤ (n.factorial : ℝ) := by
        by_cases hi : i ≤ n
        · exact_mod_cast Nat.descFactorial_eq_div hi ▸ Nat.div_le_self n.factorial (n - i).factorial
        · rw [Nat.descFactorial_of_lt (by omega)]; exact_mod_cast Nat.zero_le _
      have hinv : (n.factorial : ℝ)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (by positivity)]; exact_mod_cast Nat.factorial_pos n
      calc
        (n.descFactorial i : ℝ) * |t| ^ (n - i) * ((n.factorial : ℝ)⁻¹ * ‖ODE.autonomousJet Φ n u‖)
            ≤ (n.factorial : ℝ) * 1 * (1 * M) := by
              gcongr
              · exact pow_le_one₀ (abs_nonneg t) ht
              · exact hM n hnm
        _ = (n.factorial : ℝ) * M := by ring
        _ ≤ (m.factorial : ℝ) * M :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hnm) hM0
    _ = (m + 1 : ℝ) * (m.factorial : ℝ) * M := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- Integral-remainder Taylor error bound on a Banach space `E`: if `f : ℝ → E` is `C^{N+1}` and
`‖iteratedDeriv (N + 1) f s‖ ≤ K` on `Set.uIcc 0 t`, then
`‖f t - taylorWithinEval f N univ 0 t‖ ≤ K * |t| ^ (N + 1) / (N + 1)!`. -/
theorem norm_sub_taylorWithinEval_univ_le [CompleteSpace E] {f : ℝ → E} {N : ℕ} {K t : ℝ}
    (hf : ContDiff ℝ ((N + 1 : ℕ) : ℕ∞ω) f)
    (hK : ∀ s ∈ Set.uIcc (0 : ℝ) t, ‖iteratedDeriv (N + 1) f s‖ ≤ K) :
    ‖f t - taylorWithinEval f N univ 0 t‖ ≤ K * |t| ^ (N + 1) / ((N + 1).factorial : ℝ) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have hu : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) t) := uniqueDiffOn_uIcc ht.symm
  have hiter : ∀ m ≤ N + 1, ∀ s ∈ Set.uIcc (0 : ℝ) t,
      iteratedDerivWithin m f (Set.uIcc (0 : ℝ) t) s = iteratedDeriv m f s := fun m hm s hs ↦
    iteratedDerivWithin_eq_iteratedDeriv hu (hf.contDiffAt.of_le (by exact_mod_cast hm)) hs
  have hpoly : taylorWithinEval f N (Set.uIcc (0 : ℝ) t) 0 t = taylorWithinEval f N univ 0 t := by
    rw [taylor_within_apply, taylor_within_apply]
    exact Finset.sum_congr rfl fun n hn ↦ by
      rw [hiter n (by have := Finset.mem_range.mp hn; omega) 0 left_mem_uIcc,
        iteratedDerivWithin_univ]
  have hrem := taylor_integral_remainder (f := f) (x := t) (x₀ := 0) (n := N) hf.contDiffOn
  rw [hpoly] at hrem; rw [hrem]
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := by positivity
  have hN1_ne : (N + 1 : ℝ) ≠ 0 := by positivity
  have hint_pow : ∀ c : ℝ, ∫ u in (0 : ℝ)..c, u ^ N = c ^ (N + 1) / (N + 1 : ℝ) := fun c ↦ by
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) c,
        HasDerivAt (fun s : ℝ ↦ s ^ (N + 1) / (N + 1 : ℝ)) (u ^ N) u := fun u _ ↦ by
      convert (hasDerivAt_pow (N + 1) u).div_const (N + 1 : ℝ) using 1
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]; field_simp [hN1_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_pow N).intervalIntegrable 0 c)]; simp
  rcases le_or_gt 0 t with ht0 | ht0
  · refine (intervalIntegral.norm_integral_le_of_norm_le ht0
      (g := fun s ↦ K / (N.factorial : ℝ) * (t - s) ^ N)
      (Eventually.of_forall fun s hs ↦ by
        have hmem : s ∈ Set.uIcc (0 : ℝ) t := by rw [Set.uIcc_of_le ht0]; exact ⟨hs.1.le, hs.2⟩
        have hnn : 0 ≤ t - s := sub_nonneg.mpr hs.2
        rw [hiter (N + 1) le_rfl s hmem, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (pow_nonneg hnn N) hfac_pos.le)]
        exact (mul_le_mul_of_nonneg_left (hK s hmem) (div_nonneg (pow_nonneg hnn N)
          hfac_pos.le)).trans_eq (by ring))
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow N)).intervalIntegrable
        _ _)).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ u ^ N) t, sub_self, sub_zero, hint_pow, abs_of_nonneg ht0, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp [hfac_pos.ne', hN1_ne]
  · rw [intervalIntegral.integral_symm, norm_neg]
    refine (intervalIntegral.norm_integral_le_of_norm_le ht0.le
      (g := fun s ↦ K / (N.factorial : ℝ) * (s - t) ^ N)
      (Eventually.of_forall fun s hs ↦ by
        have hmem : s ∈ Set.uIcc (0 : ℝ) t := by rw [Set.uIcc_of_ge ht0.le]; exact ⟨hs.1.le, hs.2⟩
        have hnn : 0 ≤ s - t := sub_nonneg.mpr hs.1.le
        rw [hiter (N + 1) le_rfl s hmem, norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
          abs_of_pos hfac_pos, abs_sub_comm, abs_of_nonneg hnn]
        exact (mul_le_mul_of_nonneg_left (hK s hmem) (div_nonneg (pow_nonneg hnn N)
          hfac_pos.le)).trans_eq (by ring))
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow N)).intervalIntegrable
        _ _)).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
      (fun u : ℝ ↦ u ^ N) t, sub_self, zero_sub, hint_pow, abs_of_neg ht0, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp [hfac_pos.ne', hN1_ne]

/-- **Uniform closed-ball accuracy bound for `approxTimeDeriv`**: on a Banach space `E`, if
`Φ : E → E` is `C^{max(2p + 2, k)}`, then for every `y₀ : E` and `1 ≤ k`, there exist `R > 0`,
`h₀ > 0`, and `C ≥ 0` such that for all `u ∈ closedBall y₀ R` and `0 < |Δt| ≤ h₀`,
`‖Δt ^ k • (approxTimeDeriv p Φ Δt k u - ODE.autonomousJet Φ k u)‖ ≤ C * |Δt| ^ (2 * p + 2)`. -/
theorem approxTimeDeriv_uniform_closedBall_bound [CompleteSpace E] (p : ℕ) {Φ : E → E} {k : ℕ}
    (hk1 : 1 ≤ k) (hΦ : ContDiff ℝ (max (2 * p + 2) k : ℕ) Φ) (y₀ : E) :
    ∃ R > 0, ∃ h₀ > 0, ∃ C ≥ 0, ∀ u ∈ Metric.closedBall y₀ R, ∀ Δt : ℝ,
      Δt ≠ 0 → |Δt| ≤ h₀ →
      ‖Δt ^ k • (approxTimeDeriv p Φ Δt k u - ODE.autonomousJet Φ k u)‖ ≤
        C * |Δt| ^ (2 * p + 2) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 => exact ⟨1, zero_lt_one, 1, zero_lt_one, 0, le_rfl, fun u _ Δt _ _ ↦ by simp⟩
    | m + 2 =>
      by_cases hmp : 2 * p < m + 1
      · have hΦ_m2 : ContDiff ℝ ((m + 2 : ℕ) : ℕ∞ω) Φ :=
          hΦ.of_le (by exact_mod_cast le_max_right (2 * p + 2) (m + 2))
        have hjet_cd : ContDiff ℝ 1 (ODE.autonomousJet Φ (m + 2)) :=
          ODE.contDiff_autonomousJet hΦ_m2 (by exact_mod_cast (by omega : 1 + (m + 2) ≤ m + 2 + 1))
        obtain ⟨R, hR, hbd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
          ((hjet_cd.continuous.norm.continuousAt (x := y₀)).eventually
            (ge_mem_nhds (lt_add_one ‖ODE.autonomousJet Φ (m + 2) y₀‖)))
        refine ⟨R, hR, 1, zero_lt_one, ‖ODE.autonomousJet Φ (m + 2) y₀‖ + 1, by positivity,
          fun u hu Δt _ hΔt1 ↦ ?_⟩
        rw [approxTimeDeriv_add_two, centeredStencilDeriv_eq_zero_of_lt hmp, zero_sub, smul_neg,
          norm_neg, norm_smul, Real.norm_eq_abs, abs_pow, mul_comm]
        exact mul_le_mul (hbd hu) (pow_le_pow_of_le_one (abs_nonneg Δt) hΔt1 (by omega))
          (pow_nonneg (abs_nonneg Δt) _) (by positivity)
      · push Not at hmp
        have hΦ_2p2 : ContDiff ℝ ((2 * p + 2 : ℕ) : ℕ∞ω) Φ :=
          hΦ.of_le (by exact_mod_cast le_max_left (2 * p + 2) (m + 2))
        have hΦ1 : ContDiff ℝ 1 Φ := hΦ_2p2.of_le (by exact_mod_cast (by omega : 1 ≤ 2 * p + 2))
        have hIH_all : ∀ i : Fin (m + 1),
            ∃ R > 0, ∃ h₀ > 0, ∃ C ≥ 0, ∀ u ∈ Metric.closedBall y₀ R, ∀ Δt : ℝ,
              Δt ≠ 0 → |Δt| ≤ h₀ →
              ‖Δt ^ (i.1 + 1) • (approxTimeDeriv p Φ Δt (i.1 + 1) u -
                ODE.autonomousJet Φ (i.1 + 1) u)‖ ≤ C * |Δt| ^ (2 * p + 2) := fun i ↦
          ih (i.1 + 1) (by omega) (Nat.succ_pos i.1)
            (hΦ.of_le (by exact_mod_cast (by omega : max (2 * p + 2) (i.1 + 1) ≤
              max (2 * p + 2) (m + 2))))
        choose R_i hR_i h_i hh_i C_i hC_i hbd_i using hIH_all
        obtain ⟨R_Φ, hR_Φ, hΦ_ball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
          (Filter.iInter_mem.mpr fun l : Fin (2 * p + 3) ↦
            ((hΦ_2p2.continuous_iteratedFDeriv
              (by exact_mod_cast Nat.lt_succ_iff.mp l.2)).norm.continuousAt (x := y₀)).eventually
              (ge_mem_nhds (lt_add_one _)))
        let L_Φ : ℝ := ‖iteratedFDeriv ℝ 1 Φ y₀‖ + 1
        have hΦ_lip : ∀ z₁ ∈ Metric.closedBall y₀ R_Φ, ∀ z₂ ∈ Metric.closedBall y₀ R_Φ,
            ‖Φ z₁ - Φ z₂‖ ≤ L_Φ * ‖z₁ - z₂‖ := fun z₁ hz₁ z₂ hz₂ ↦
          (convex_closedBall y₀ R_Φ).norm_image_sub_le_of_norm_fderiv_le
            (fun w _ ↦ hΦ1.differentiable one_ne_zero w) (fun w hw ↦ by
              have h1 : ‖iteratedFDeriv ℝ 1 Φ w‖ ≤ L_Φ :=
                (Set.mem_iInter.mp (hΦ_ball hw)) ⟨1, by omega⟩
              rwa [norm_iteratedFDeriv_one] at h1) hz₂ hz₁
        obtain ⟨R_J, hR_J, hJ_ball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
          (Filter.iInter_mem.mpr fun n : Fin (m + 2) ↦ by
            have hcd : ContDiff ℝ (0 : ℕ∞ω) (ODE.autonomousJet Φ n.1) :=
              ODE.contDiff_autonomousJet hΦ_2p2
                (by exact_mod_cast (by omega : (0 : ℕ) + n.1 ≤ (2 * p + 2) + 1))
            exact (hcd.continuous.norm.continuousAt (x := y₀)).eventually
              (ge_mem_nhds (lt_add_one _)))
        let M_J : ℝ := ∑ n : Fin (m + 2), (‖ODE.autonomousJet Φ n.1 y₀‖ + 1)
        have hM_J_nn : 0 ≤ M_J := Finset.sum_nonneg fun _ _ ↦ by positivity
        have hM_J_bd : ∀ u ∈ Metric.closedBall y₀ R_J, ∀ n ≤ m + 1,
            ‖ODE.autonomousJet Φ n u‖ ≤ M_J := fun u hu n hn ↦ by
          let idx : Fin (m + 2) := ⟨n, Nat.lt_succ_of_le hn⟩
          exact ((Set.mem_iInter.mp (hJ_ball hu)) idx).trans
            (Finset.single_le_sum (f := fun j : Fin (m + 2) ↦ ‖ODE.autonomousJet Φ j.1 y₀‖ + 1)
              (fun _ _ ↦ by positivity) (Finset.mem_univ idx))
        let R : ℝ := min (R_Φ / 2) (min R_J (Finset.univ.inf' Finset.univ_nonempty R_i))
        have hR_pos : 0 < R := lt_min (half_pos hR_Φ) (lt_min hR_J (inf'_pos_fin R_i hR_i))
        let C_sum : ℝ := ∑ i : Fin (m + 1), C_i i
        have hC_sum_nn : 0 ≤ C_sum := Finset.sum_nonneg fun i _ ↦ hC_i i
        let P_rad : ℝ := (p : ℝ) + 1
        let M_tail : ℝ := (m + 1 : ℝ) * (M_J + C_sum) + 1
        let h₀ : ℝ := min (1 / P_rad)
          (min (Finset.univ.inf' Finset.univ_nonempty h_i) (min 1 (R_Φ / (2 * P_rad * M_tail))))
        have hh₀_pos : 0 < h₀ := lt_min (by positivity)
          (lt_min (inf'_pos_fin h_i hh_i) (lt_min zero_lt_one (div_pos hR_Φ (by positivity))))
        set N := (m + 1) + centeredAccuracyOrder p (m + 1)
        have hacc1 : 1 ≤ centeredAccuracyOrder p (m + 1) :=
          one_le_centeredAccuracyOrder (Nat.succ_pos m) hmp
        have hN_le : N ≤ 2 * p + 2 := by
          rw [show N = (m + 1) + centeredAccuracyOrder p (m + 1) from rfl,
            add_centeredAccuracyOrder_eq (Nat.succ_pos m) hmp]; split_ifs <;> omega
        have hN_ge : 2 * p + 2 ≤ N + 1 := by
          have h := two_mul_add_two_le_add_one_add_centeredAccuracyOrder (p := p) (k := m + 1)
            (Nat.succ_pos m) hmp
          dsimp only [N]; omega
        let B_Φ : ℝ := ∑ l : Fin (2 * p + 3), (‖iteratedFDeriv ℝ l.1 Φ y₀‖ + 1)
        let D_P : ℝ := max 1 ((((m + 1 : ℕ) : ℝ) + 1) * ((m + 1).factorial : ℝ) * M_J)
        let K_N : ℝ := (N.factorial : ℝ) * B_Φ * D_P ^ N
        let W_p : ℝ := ∑ j : Fin (2 * p + 1), |centeredDiffWeight p (m + 1) j|
        let W_pow : ℝ := ∑ j : Fin (2 * p + 1),
          |centeredDiffWeight p (m + 1) j| * |centeredNodes p j| ^ N
        let C₁ : ℝ := W_pow * (K_N / (N.factorial : ℝ))
        let C₂ : ℝ := W_p * (L_Φ * (C_sum * P_rad ^ (m + 1)))
        have hB_Φ_nn : 0 ≤ B_Φ := Finset.sum_nonneg fun _ _ ↦ by positivity
        have hW_p_nn : 0 ≤ W_p := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hW_pow_nn : 0 ≤ W_pow := Finset.sum_nonneg fun _ _ ↦ by positivity
        refine ⟨R, hR_pos, h₀, hh₀_pos, C₁ + C₂, by positivity, fun u hu Δt hΔt hΔt_le ↦ ?_⟩
        have hu_RΦ : ‖u - y₀‖ ≤ R_Φ / 2 := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using
            Metric.closedBall_subset_closedBall (min_le_left _ _) hu
        have hu_RJ : u ∈ Metric.closedBall y₀ R_J :=
          Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _)) hu
        have hu_Ri : ∀ i : Fin (m + 1), u ∈ Metric.closedBall y₀ (R_i i) := fun i ↦
          Metric.closedBall_subset_closedBall ((min_le_right _ _).trans
            ((min_le_right _ _).trans (Finset.inf'_le R_i (Finset.mem_univ i)))) hu
        have hΔt_hi : ∀ i : Fin (m + 1), |Δt| ≤ h_i i := fun i ↦
          hΔt_le.trans ((min_le_right _ _).trans
            ((min_le_left _ _).trans (Finset.inf'_le h_i (Finset.mem_univ i))))
        have hΔt_1 : |Δt| ≤ 1 :=
          hΔt_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        have hΔt_P : |Δt| * P_rad ≤ 1 :=
          (le_div_iff₀ (by positivity : (0 : ℝ) < P_rad)).mp (hΔt_le.trans (min_le_left _ _))
        have hΔt_RΦ : |Δt| * P_rad * M_tail ≤ R_Φ / 2 := by
          have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * P_rad * M_tail)).mp
            (hΔt_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
          linarith
        let P_u : ℝ → E := ODE.autonomousTaylorStep Φ (m + 1) u
        let g_u : ℝ → E := Φ ∘ P_u
        have hP_cd : ContDiff ℝ ((2 * p + 2 : ℕ) : ℕ∞ω) P_u := by
          rw [show P_u = fun t ↦ ∑ n ∈ Finset.range ((m + 1) + 1),
            (t ^ n / (n.factorial : ℝ)) • ODE.autonomousJet Φ n u from
              funext (ODE.autonomousTaylorStep_def Φ (m + 1) u)]
          exact ContDiff.sum fun n _ ↦ ((contDiff_id.pow n).div_const _).smul contDiff_const
        have hP_sub : ∀ s : ℝ, P_u s - u = ∑ n ∈ Finset.Icc 1 (m + 1),
            (s ^ n / (n.factorial : ℝ)) • ODE.autonomousJet Φ n u := fun s ↦ by
          dsimp only [P_u]; rw [ODE.autonomousTaylorStep_def, Finset.range_eq_Ico,
            Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos (m + 1))]
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
            ODE.autonomousJet_zero, add_sub_cancel_left]
          rw [show Finset.Ico 1 (m + 1 + 1) = Finset.Icc 1 (m + 1) by ext n; simp]
        have hP_dist : ∀ s : ℝ, |s| ≤ 1 → ‖P_u s - u‖ ≤ |s| * ((m + 1 : ℝ) * M_J) := fun s hs1 ↦ by
          rw [hP_sub s]; refine (norm_sum_le _ _).trans ?_
          calc
            (∑ n ∈ Finset.Icc 1 (m + 1), _) ≤ ∑ _n ∈ Finset.Icc 1 (m + 1), |s| * M_J := by
              refine Finset.sum_le_sum fun n hn ↦ ?_
              rw [Finset.mem_Icc] at hn
              rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
              have hdiv : |s| ^ n / (n.factorial : ℝ) ≤ |s| :=
                (div_le_self (pow_nonneg (abs_nonneg s) n)
                  (by exact_mod_cast Nat.factorial_pos n)).trans
                    (pow_le_of_le_one (abs_nonneg s) hs1 (by omega))
              exact mul_le_mul hdiv (hM_J_bd u hu_RJ n hn.2) (norm_nonneg _) (abs_nonneg s)
            _ = |s| * ((m + 1 : ℝ) * M_J) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
        have hP_mem : ∀ s : ℝ, |s| ≤ |Δt| * P_rad → P_u s ∈ Metric.closedBall y₀ R_Φ := by
          intro s hs; rw [Metric.mem_closedBall, dist_eq_norm]
          have htri : ‖P_u s - y₀‖ ≤ ‖P_u s - u‖ + ‖u - y₀‖ := by
            simpa only [sub_add_sub_cancel] using norm_add_le (P_u s - u) (u - y₀)
          have hle_tail : (m + 1 : ℝ) * M_J ≤ M_tail := by
            dsimp only [M_tail]; nlinarith [hC_sum_nn]
          have h1 : |s| * ((m + 1 : ℝ) * M_J) ≤ (|Δt| * P_rad) * M_tail :=
            mul_le_mul hs hle_tail (by positivity) (by positivity)
          linarith [hP_dist s (hs.trans hΔt_P)]
        have hg_N_bd : ∀ s : ℝ, |s| ≤ |Δt| * P_rad → ‖iteratedDeriv N g_u s‖ ≤ K_N := fun s hs ↦ by
          rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ)]
          refine norm_iteratedFDeriv_comp_le hΦ_2p2 hP_cd (by exact_mod_cast hN_le) s
            (C := B_Φ) (D := D_P) (fun l hl ↦ ?_) (fun l hl1 _ ↦ ?_)
          · let idx : Fin (2 * p + 3) := ⟨l, by omega⟩
            exact ((Set.mem_iInter.mp (hΦ_ball (hP_mem s hs))) idx).trans
              (Finset.single_le_sum (f := fun i : Fin (2 * p + 3) ↦ ‖iteratedFDeriv ℝ i.1 Φ y₀‖ + 1)
                (fun _ _ ↦ by positivity) (Finset.mem_univ idx))
          · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ)]
            have hD1 : (1 : ℝ) ≤ D_P := le_max_left 1 _
            have hD2 : ((((m + 1 : ℕ) : ℝ) + 1) * ((m + 1).factorial : ℝ) * M_J) ≤ D_P :=
              le_max_right 1 _
            have hl_ne : l ≠ 0 := by rintro rfl; norm_num at hl1
            exact (norm_iteratedDeriv_autonomousTaylorStep_le Φ (m + 1) u
              (hM_J_bd u hu_RJ) hM_J_nn (hs.trans hΔt_P) l).trans
              (hD2.trans (le_self_pow₀ hD1 hl_ne))
        have hcancel : ∀ v : Fin (2 * p + 1) → E,
            Δt ^ (m + 2) • centeredStencilDeriv p (m + 1) Δt v =
              Δt • ∑ j : Fin (2 * p + 1), centeredDiffWeight p (m + 1) j • v j := fun v ↦ by
          rw [centeredStencilDeriv_apply, smul_smul, pow_succ' Δt (m + 1), mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero (m + 1) hΔt), mul_one]
        -- Bound 1: truncation error of `P^{(m+1)}` on exact Taylor-flux composition `g_u`
        have hT1 : ‖Δt ^ (m + 2) • (centeredStencilDeriv p (m + 1) Δt
            (fun j ↦ g_u (centeredNodes p j * Δt)) - ODE.autonomousJet Φ (m + 2) u)‖ ≤
            C₁ * |Δt| ^ (2 * p + 2) := by
          set T_vec : Fin (2 * p + 1) → E := fun j ↦
            taylorWithinEval g_u (N - 1) univ 0 (centeredNodes p j * Δt)
          set R_vec : Fin (2 * p + 1) → E := fun j ↦ g_u (centeredNodes p j * Δt) - T_vec j
          have hT_exact : centeredStencilDeriv p (m + 1) Δt T_vec = iteratedDeriv (m + 1) g_u 0 :=
            by
              have hT_eq : T_vec = fun j ↦ ∑ n ∈ Finset.range ((N - 1) + 1),
                  (((0 : ℝ) + centeredNodes p j * Δt) - (0 : ℝ)) ^ n •
                    ((n.factorial : ℝ)⁻¹ • iteratedDeriv n g_u 0) := by
                ext j; dsimp only [T_vec]; rw [taylor_within_apply]
                exact Finset.sum_congr rfl fun n _ ↦ by
                  rw [iteratedDerivWithin_univ, zero_add, sub_zero, smul_smul, mul_comm]
              have hlt_N : N - 1 < (m + 1) + centeredAccuracyOrder p (m + 1) := by
                dsimp only [N]; omega
              rw [hT_eq, centeredStencilDeriv_sum_pow_smul (Nat.succ_pos m) hmp hlt_N hΔt 0]
              have hle_m : m + 1 ≤ N - 1 := by omega
              simp only [hle_m, ↓reduceIte, smul_smul,
                mul_inv_cancel₀ (by positivity : ((m + 1).factorial : ℝ) ≠ 0), one_smul]
          have hsplit : (fun j ↦ g_u (centeredNodes p j * Δt)) = T_vec + R_vec := by
            ext j; simp only [Pi.add_apply, T_vec, R_vec]; abel
          have hg_d0 : iteratedDeriv (m + 1) g_u 0 = ODE.autonomousJet Φ (m + 2) u :=
            iteratedDeriv_comp_autonomousTaylorStep_zero
              (hΦ_2p2.of_le (by exact_mod_cast (by omega : max 1 (m + 1) ≤ 2 * p + 2))) u
          rw [hsplit, centeredStencilDeriv_add, hT_exact, hg_d0, add_sub_cancel_left,
            hcancel R_vec, norm_smul, Real.norm_eq_abs]
          have hg_cd : ContDiff ℝ ((N : ℕ) : ℕ∞ω) g_u :=
            (hΦ_2p2.of_le (by exact_mod_cast hN_le)).comp (hP_cd.of_le (by exact_mod_cast hN_le))
          have hR_bd : ∀ j : Fin (2 * p + 1),
              ‖R_vec j‖ ≤ K_N * |centeredNodes p j * Δt| ^ N / (N.factorial : ℝ) := fun j ↦ by
            have hN_eq : (N - 1) + 1 = N := by omega
            have hbd := norm_sub_taylorWithinEval_univ_le (N := N - 1) (K := K_N)
              (t := centeredNodes p j * Δt) (by simpa only [hN_eq] using hg_cd) fun s hs ↦ by
                rw [hN_eq]
                have hs_le : |s| ≤ |centeredNodes p j * Δt| := by
                  rcases le_or_gt 0 (centeredNodes p j * Δt) with h0 | h0
                  · rw [Set.uIcc_of_le h0] at hs
                    rw [abs_of_nonneg hs.1, abs_of_nonneg h0]; exact hs.2
                  · rw [Set.uIcc_of_ge h0.le] at hs
                    rw [abs_of_nonpos hs.2, abs_of_neg h0]; linarith [hs.1]
                refine hg_N_bd s (hs_le.trans ?_)
                rw [abs_mul, mul_comm]
                exact mul_le_mul_of_nonneg_left (abs_centeredNodes_le_add_one p j) (abs_nonneg Δt)
            simpa only [hN_eq] using hbd
          have hsum_bd : ‖∑ j : Fin (2 * p + 1), centeredDiffWeight p (m + 1) j • R_vec j‖ ≤
              C₁ * |Δt| ^ N := by
            refine (norm_sum_le _ _).trans ?_
            calc
              (∑ j : Fin (2 * p + 1), _) ≤ ∑ j : Fin (2 * p + 1), |centeredDiffWeight p (m + 1) j| *
                  (K_N * (|centeredNodes p j| ^ N * |Δt| ^ N) / (N.factorial : ℝ)) :=
                Finset.sum_le_sum fun j _ ↦ by
                  rw [norm_smul, Real.norm_eq_abs]
                  exact mul_le_mul_of_nonneg_left
                    (by simpa only [abs_mul, mul_pow] using hR_bd j) (abs_nonneg _)
              _ = C₁ * |Δt| ^ N := by
                  dsimp only [C₁, W_pow]; rw [Finset.sum_mul, Finset.sum_mul]
                  exact Finset.sum_congr rfl fun j _ ↦ by ring
          calc
            |Δt| * ‖∑ j : Fin (2 * p + 1), centeredDiffWeight p (m + 1) j • R_vec j‖
                ≤ |Δt| * (C₁ * |Δt| ^ N) := mul_le_mul_of_nonneg_left hsum_bd (abs_nonneg Δt)
            _ = C₁ * |Δt| ^ (N + 1) := by rw [pow_succ']; ring
            _ ≤ C₁ * |Δt| ^ (2 * p + 2) := mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one (abs_nonneg Δt) hΔt_1 hN_ge) (by positivity)
        -- Bound 2: stability of `P^{(m+1)}` under lower-order jet errors from IH
        have hT2 : ‖Δt ^ (m + 2) • (approxTimeDeriv p Φ Δt (m + 2) u -
            centeredStencilDeriv p (m + 1) Δt (fun j ↦ g_u (centeredNodes p j * Δt)))‖ ≤
            C₂ * |Δt| ^ (2 * p + 2) := by
          rw [approxTimeDeriv_add_two, ← centeredStencilDeriv_sub, hcancel, norm_smul,
            Real.norm_eq_abs]
          have harg_diff : ∀ j : Fin (2 * p + 1),
              ‖approxTaylorArg p Φ Δt (m + 1) u j - P_u (centeredNodes p j * Δt)‖ ≤
                C_sum * P_rad ^ (m + 1) * |Δt| ^ (2 * p + 2) := fun j ↦ by
            have hP_eq : P_u (centeredNodes p j * Δt) = u + (P_u (centeredNodes p j * Δt) - u) := by
              abel
            rw [hP_eq, hP_sub, approxTaylorArg_apply, add_sub_add_left_eq_sub,
              ← Finset.sum_sub_distrib]
            refine (norm_sum_le _ _).trans ?_; rw [sum_Icc_one_eq_sum_fin]
            calc
              (∑ i : Fin (m + 1), _) ≤ ∑ i : Fin (m + 1), C_i i * P_rad ^ (m + 1) *
                  |Δt| ^ (2 * p + 2) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_; rw [← smul_sub]
                have hrew : (((centeredNodes p j * Δt) ^ (i.1 + 1)) / ((i.1 + 1).factorial : ℝ)) •
                      (approxTimeDeriv p Φ Δt (i.1 + 1) u - ODE.autonomousJet Φ (i.1 + 1) u) =
                    ((centeredNodes p j) ^ (i.1 + 1) / ((i.1 + 1).factorial : ℝ)) •
                      (Δt ^ (i.1 + 1) • (approxTimeDeriv p Φ Δt (i.1 + 1) u -
                        ODE.autonomousJet Φ (i.1 + 1) u)) := by
                  rw [smul_smul, mul_pow]; congr 1; ring
                rw [hrew, norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
                have hP_ge1 : 1 ≤ P_rad := by
                  dsimp only [P_rad]; linarith [Nat.cast_nonneg (α := ℝ) p]
                have hnode_pow : |centeredNodes p j| ^ (i.1 + 1) / ((i.1 + 1).factorial : ℝ) ≤
                    P_rad ^ (m + 1) :=
                  (div_le_self (pow_nonneg (abs_nonneg _) _)
                    (by exact_mod_cast Nat.factorial_pos (i.1 + 1))).trans
                    ((pow_le_pow_left₀ (abs_nonneg _) (abs_centeredNodes_le_add_one p j) _).trans
                      (pow_le_pow_right₀ hP_ge1 (by omega)))
                exact (mul_le_mul hnode_pow (hbd_i i u (hu_Ri i) Δt hΔt (hΔt_hi i))
                  (norm_nonneg _) (by positivity)).trans_eq (by ring)
              _ = C_sum * P_rad ^ (m + 1) * |Δt| ^ (2 * p + 2) := by
                dsimp only [C_sum]; rw [Finset.sum_mul, Finset.sum_mul]
          have harg_mem : ∀ j : Fin (2 * p + 1),
              approxTaylorArg p Φ Δt (m + 1) u j ∈ Metric.closedBall y₀ R_Φ := fun j ↦ by
            have hs_le : |centeredNodes p j * Δt| ≤ |Δt| * P_rad := by
              rw [abs_mul, mul_comm]
              exact mul_le_mul_of_nonneg_left (abs_centeredNodes_le_add_one p j) (abs_nonneg Δt)
            have hP_bd : ‖P_u (centeredNodes p j * Δt) - u‖ ≤ |Δt| * P_rad * ((m + 1 : ℝ) * M_J) :=
              (hP_dist _ (hs_le.trans hΔt_P)).trans
                (mul_le_mul_of_nonneg_right hs_le (by positivity))
            have hpow_le : P_rad ^ (m + 1) * |Δt| ^ (2 * p + 2) ≤ |Δt| * P_rad := by
              have hsp : |Δt| ^ (2 * p + 2) = |Δt| ^ (m + 1) * |Δt| ^ (2 * p + 2 - (m + 1)) := by
                rw [← pow_add, Nat.add_sub_cancel' (by omega)]
              have hprod : P_rad ^ (m + 1) * |Δt| ^ (m + 1) ≤ 1 := by
                rw [← mul_pow, mul_comm]; exact pow_le_one₀ (by positivity) hΔt_P
              calc
                P_rad ^ (m + 1) * |Δt| ^ (2 * p + 2)
                    = (P_rad ^ (m + 1) * |Δt| ^ (m + 1)) * |Δt| ^ (2 * p + 2 - (m + 1)) := by
                      rw [hsp]; ring
                _ ≤ 1 * |Δt| := mul_le_mul hprod
                    (pow_le_of_le_one (abs_nonneg Δt) hΔt_1 (by omega))
                    (pow_nonneg (abs_nonneg Δt) _) zero_le_one
                _ = |Δt| := one_mul _
                _ ≤ |Δt| * P_rad := le_mul_of_one_le_right (abs_nonneg Δt)
                    (by dsimp only [P_rad]; linarith [Nat.cast_nonneg (α := ℝ) p])
            have hdiff_le : ‖approxTaylorArg p Φ Δt (m + 1) u j - P_u (centeredNodes p j * Δt)‖ ≤
                |Δt| * P_rad * C_sum :=
              (harg_diff j).trans (by
                calc
                  C_sum * P_rad ^ (m + 1) * |Δt| ^ (2 * p + 2)
                      = C_sum * (P_rad ^ (m + 1) * |Δt| ^ (2 * p + 2)) := by ring
                  _ ≤ C_sum * (|Δt| * P_rad) := mul_le_mul_of_nonneg_left hpow_le hC_sum_nn
                  _ = |Δt| * P_rad * C_sum := by ring)
            rw [Metric.mem_closedBall, dist_eq_norm]
            have htri : ‖approxTaylorArg p Φ Δt (m + 1) u j - y₀‖ ≤
                ‖approxTaylorArg p Φ Δt (m + 1) u j - P_u (centeredNodes p j * Δt)‖ +
                  ‖P_u (centeredNodes p j * Δt) - u‖ + ‖u - y₀‖ := by
              have h1 : approxTaylorArg p Φ Δt (m + 1) u j - y₀ =
                  (approxTaylorArg p Φ Δt (m + 1) u j - P_u (centeredNodes p j * Δt)) +
                    (P_u (centeredNodes p j * Δt) - u) + (u - y₀) := by abel
              rw [h1]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
            have hle : C_sum + (m + 1 : ℝ) * M_J ≤ M_tail := by
              dsimp only [M_tail]
              have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_pos m
              nlinarith [hC_sum_nn]
            have hP_nn : 0 ≤ |Δt| * P_rad := mul_nonneg (abs_nonneg Δt) (by positivity)
            have hsum_le : |Δt| * P_rad * C_sum + |Δt| * P_rad * ((m + 1 : ℝ) * M_J) ≤
                |Δt| * P_rad * M_tail := by nlinarith
            linarith
          have hsum_bd : ‖∑ j : Fin (2 * p + 1), centeredDiffWeight p (m + 1) j •
              (approxShiftedFlux p Φ Δt (m + 1) u j - g_u (centeredNodes p j * Δt))‖ ≤
              C₂ * |Δt| ^ (2 * p + 2) := by
            refine (norm_sum_le _ _).trans ?_
            calc
              (∑ j : Fin (2 * p + 1), _) ≤ ∑ j : Fin (2 * p + 1), |centeredDiffWeight p (m + 1) j| *
                  (L_Φ * (C_sum * P_rad ^ (m + 1)) * |Δt| ^ (2 * p + 2)) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [norm_smul, Real.norm_eq_abs]
                refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                have hs_le : |centeredNodes p j * Δt| ≤ |Δt| * P_rad := by
                  rw [abs_mul, mul_comm]
                  exact mul_le_mul_of_nonneg_left (abs_centeredNodes_le_add_one p j) (abs_nonneg Δt)
                exact ((hΦ_lip _ (harg_mem j) _ (hP_mem _ hs_le)).trans
                  (mul_le_mul_of_nonneg_left (harg_diff j) (by positivity))).trans_eq (by ring)
              _ = C₂ * |Δt| ^ (2 * p + 2) := by dsimp only [C₂, W_p]; rw [← Finset.sum_mul]; ring
          exact (mul_le_mul hΔt_1 hsum_bd (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hcomb : Δt ^ (m + 2) • (approxTimeDeriv p Φ Δt (m + 2) u -
              ODE.autonomousJet Φ (m + 2) u) =
            Δt ^ (m + 2) • (approxTimeDeriv p Φ Δt (m + 2) u -
              centeredStencilDeriv p (m + 1) Δt (fun j ↦ g_u (centeredNodes p j * Δt))) +
            Δt ^ (m + 2) • (centeredStencilDeriv p (m + 1) Δt
              (fun j ↦ g_u (centeredNodes p j * Δt)) - ODE.autonomousJet Φ (m + 2) u) := by
          rw [← smul_add, sub_add_sub_cancel]
        rw [hcomb]; exact (norm_add_le _ _).trans (by linarith)

/-- **Pointwise asymptotic accuracy of `approxTimeDeriv`**: for `1 ≤ k ≤ 2 * p + 2` and
`ContDiff ℝ (2 * p + 2 : ℕ) Φ`, `approxTimeDeriv p Φ Δt k y - J_k(Φ)(y) = O(Δt^{2p + 2 - k})`. -/
theorem approxTimeDeriv_sub_autonomousJet_isBigO [CompleteSpace E] (p : ℕ) {Φ : E → E} {k : ℕ}
    (hk1 : 1 ≤ k) (hkp : k ≤ 2 * p + 2) (hΦ : ContDiff ℝ (2 * p + 2 : ℕ) Φ) (y : E) :
    (fun Δt : ℝ ↦ approxTimeDeriv p Φ Δt k y - ODE.autonomousJet Φ k y) =O[𝓝[≠] (0 : ℝ)]
      fun Δt : ℝ ↦ Δt ^ (2 * p + 2 - k) := by
  have hΦ' : ContDiff ℝ (max (2 * p + 2) k : ℕ) Φ := by rwa [max_eq_left hkp]
  obtain ⟨R, hR, h₀, hh₀, C, _, hbd⟩ := approxTimeDeriv_uniform_closedBall_bound p hk1 hΦ' y
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) hh₀),
    self_mem_nhdsWithin] with Δt hΔt_ball (hΔt_ne : Δt ≠ 0)
  have hstep := hbd y (Metric.mem_closedBall_self hR.le) Δt hΔt_ne
    (by simpa [Real.dist_eq] using hΔt_ball)
  rw [norm_smul, Real.norm_eq_abs, abs_pow] at hstep
  rw [Real.norm_eq_abs, abs_pow]
  refine le_of_mul_le_mul_left (hstep.trans_eq ?_) (pow_pos (abs_pos.mpr hΔt_ne) k)
  rw [← mul_left_comm, ← pow_add, Nat.add_sub_cancel' hkp]

/-- Order `r - k + 1` accuracy of `approxTimeDeriv`: whenever `1 ≤ k ≤ r` and `r ≤ 2 * p + 1`,
`approxTimeDeriv p Φ Δt k y - ODE.autonomousJet Φ k y = O(Δt^{r - k + 1})` as `Δt → 0`. -/
theorem approxTimeDeriv_sub_autonomousJet_isBigO_of_le [CompleteSpace E] (p : ℕ) {Φ : E → E}
    {k r : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) (hrp : r ≤ 2 * p + 1)
    (hΦ : ContDiff ℝ (2 * p + 2 : ℕ) Φ) (y : E) :
    (fun Δt : ℝ ↦ approxTimeDeriv p Φ Δt k y - ODE.autonomousJet Φ k y) =O[𝓝[≠] (0 : ℝ)]
      fun Δt : ℝ ↦ Δt ^ (r - k + 1) := by
  refine (approxTimeDeriv_sub_autonomousJet_isBigO p hk1 (by omega) hΦ y).trans ?_
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one)] with Δt hΔt
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
  exact pow_le_pow_of_le_one (abs_nonneg Δt) (by simpa [Real.dist_eq] using hΔt) (by omega)

end BanachApproximationAccuracy

end ApproximateDerivatives

end Papers.arxiv_2302_02882
