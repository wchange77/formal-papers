module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine P. Leeman, Shuyu Zhan, Melanie N.
   Zeilinger, Glen Chou, "VISION-SLS: Safe Perception-Based Control from Learned Visual
   Representations via System Level Synthesis", arXiv:2604.24894 (v1),
   https://arxiv.org/abs/2604.24894. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24894.Defs
public import Papers.arxiv_2604_24894.SystemLevelParam
public import Papers.arxiv_2604_24894.RobustConstraints
public import Papers.arxiv_2604_24894.RiccatiFeasibility
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonlinear Output-Feedback SLS Synthesis, Calibration, SCP Step, and Benchmarks

Formalizes the finite-horizon nonlinear output-feedback System Level Synthesis (SLS) feasibility
problem (`eq:nonlinear_of_sls`), causal affine feedback policy equivalence (`eq:affine`),
convex polynomial perception-error calibration (`sec:method_error_bound`, `eq:optimal_polynomial`),
Sequential Convex Programming (SCP) double-Riccati subproblem feasibility (`sec:method_scp_alg`,
Algorithm 1), Appendix C benchmark dynamics and learned reduced observation maps
(`app:cost_function`–`app:hardware`), and a coupled 2D nonlinear non-vacuity witness for
`arXiv:2604.24894v1`.

## Main declarations

- `IsTwiceContDiffDynamics`, `isTwiceContDiffDynamics_iff`, `IsNonlinearSLSFeasible`,
  `isNonlinearSLSFeasible_iff`, `nonlinear_of_sls_feasible_safe`: $C^2$ dynamics assumption
  (Assumption 2), feasibility, and closed-loop safety guarantee for `eq:nonlinear_of_sls`.
- `evalCausalAffinePolicy`, `evalCausalAffinePolicy_def`, `evalCausalAffinePolicy_eq_stacked`:
  causal affine output-feedback law (`eq:affine`) and stacked-gain equivalence.
- `calibrationPolynomialLoss_nonneg`, `calibrationPolynomialLoss_nonneg_of_feasible`,
  `perceptionErrorBound_of_scalarEnvelope`: polynomial perception-error calibration
  (`eq:optimal_polynomial`).
- `linearizedLTVSystem`, `scp_subproblem_doubleRiccati_feasible`, `scp_iterate_nonlinear_safe`:
  linearized LTV subproblem assembly and Algorithm 1 double-Riccati feasibility
  (`sec:method_scp_alg`).
- `eulerStep`, `boxSafeSet`, `inSafeSet_boxSafeSet_iff`, `lightDarkDynamics`,
  `lightDarkObsBound`, `dubinsCarDynamics`, `parkingLotCr`, `quadrotor10DDynamics`,
  `quadrotorCr`, `turtlebot5DDynamics`, `turtlebotCr`, `nonlinearTrajectoryCost`,
  `fullNonlinearSLSCost`: Appendix C benchmark systems and cost
  (`app:cost_function`–`app:hardware`).
- `exists_nontrivial_nonlinear_sls_feasible`: 2D nonlinear non-vacuity witness with nonzero gain.

## Source correspondence

`main_arxiv.tex`, Section III (Assumption 2, L330–332), Section V
(`eq:affine`, `eq:nonlinear_of_sls`, `sec:method_error_bound`, `eq:optimal_polynomial`, L526,
L698–786), Section VI (`sec:method_scp_alg`, Algorithm 1, L873–888), and Appendix C
(`app:cost_function`–`app:hardware`, L1331–1524).
Source discrepancies: None in this file.
-/

namespace Papers.arxiv_2604_24894

open Matrix BigOperators

public section

section NonlinearSLSSynthesis

/-- Assumption 2 (L330–332): the nonlinear dynamics $f : \mathbb{R}^{n_x} \times \mathbb{R}^{n_u}
\to \mathbb{R}^{n_x}$ are twice continuously differentiable ($C^2$). -/
def IsTwiceContDiffDynamics {nx nu nr : Type*} [Fintype nx] [Fintype nu]
    (nl : NonlinearControlSystem nx nu nr) : Prop :=
  ContDiff ℝ 2 (fun p : (nx → ℝ) × (nu → ℝ) ↦ nl.f p.1 p.2)

/-- Unfolding characterization of `IsTwiceContDiffDynamics`. -/
theorem isTwiceContDiffDynamics_iff {nx nu nr : Type*} [Fintype nx] [Fintype nu]
    (nl : NonlinearControlSystem nx nu nr) :
    IsTwiceContDiffDynamics nl ↔
      ContDiff ℝ 2 (fun p : (nx → ℝ) × (nu → ℝ) ↦ nl.f p.1 p.2) := by
  exact Iff.rfl

/-- Feasibility of the finite-horizon nonlinear output-feedback SLS synthesis problem
(`eq:nonlinear_of_sls`, L698–720). -/
def IsNonlinearSLSFeasible {T : ℕ} {nx nu ny nc : Type*}
    [Fintype nx] [Fintype nu] [Fintype ny] [DecidableEq nx]
    (nl : NonlinearControlSystem nx nu ny) (sys : LTVSystemData T nx nu ny)
    (S : PolytopicSafeSet nx nu nc) (Ξ : Matrix nx nx ℝ)
    (σ : ℝ → (nx → ℝ) → (nu → ℝ) → ℝ) (Υ : (nx → ℝ) → ℝ → Matrix ny ny ℝ)
    (z : Fin (T + 1) → nx → ℝ) (v : Fin T → nu → ℝ) (τ : Fin T → ℝ)
    (Φ : SLSResponse T nx nu ny) : Prop :=
  IsNominalTrajectory nl z v ∧ (∀ k : Fin T, sys.C k = nl.Cr) ∧
    IsCausalSLSResponse Φ ∧ SatisfiesSLPConstraints sys Φ ∧
    nonlinearTightenedSafeSatisfied S Φ Ξ σ Υ z v τ ∧
    nonlinearTightenedTubeSatisfied Φ Ξ σ Υ z v τ

/-- Equivalence unfolding `IsNonlinearSLSFeasible`. -/
@[simp, grind =]
theorem isNonlinearSLSFeasible_iff {T : ℕ} {nx nu ny nc : Type*}
    [Fintype nx] [Fintype nu] [Fintype ny] [DecidableEq nx]
    (nl : NonlinearControlSystem nx nu ny) (sys : LTVSystemData T nx nu ny)
    (S : PolytopicSafeSet nx nu nc) (Ξ : Matrix nx nx ℝ)
    (σ : ℝ → (nx → ℝ) → (nu → ℝ) → ℝ) (Υ : (nx → ℝ) → ℝ → Matrix ny ny ℝ)
    (z : Fin (T + 1) → nx → ℝ) (v : Fin T → nu → ℝ) (τ : Fin T → ℝ)
    (Φ : SLSResponse T nx nu ny) :
    IsNonlinearSLSFeasible nl sys S Ξ σ Υ z v τ Φ ↔
      (IsNominalTrajectory nl z v ∧ (∀ k : Fin T, sys.C k = nl.Cr) ∧
        IsCausalSLSResponse Φ ∧ SatisfiesSLPConstraints sys Φ ∧
        nonlinearTightenedSafeSatisfied S Φ Ξ σ Υ z v τ ∧
        nonlinearTightenedTubeSatisfied Φ Ξ σ Υ z v τ) := by rw [IsNonlinearSLSFeasible]

/-- Closed-loop tube invariance and safety of any feasible solution to `eq:nonlinear_of_sls`
(L728). -/
theorem nonlinear_of_sls_feasible_safe
    {T : ℕ} {nx nu ny nc : Type*} [Fintype nx] [Fintype nu] [Fintype ny] [DecidableEq nx]
    (nl : NonlinearControlSystem nx nu ny) (sys : LTVSystemData T nx nu ny)
    (S : PolytopicSafeSet nx nu nc) (Ξ : Matrix nx nx ℝ)
    (σ : ℝ → (nx → ℝ) → (nu → ℝ) → ℝ) (Υ : (nx → ℝ) → ℝ → Matrix ny ny ℝ)
    {z : Fin (T + 1) → nx → ℝ} {v : Fin T → nu → ℝ} {τ : Fin T → ℝ} {Φ : SLSResponse T nx nu ny}
    (hFeas : IsNonlinearSLSFeasible nl sys S Ξ σ Υ z v τ Φ)
    (hLin : LinearizationErrorBound nl sys.A sys.B σ z v τ)
    (hPerc : PerceptionErrorBound nl Υ z τ)
    {w0 : nx → ℝ} {w : Fin T → nx → ℝ} {e : Fin T → ny → ℝ}
    (hNoise : CalibratedNoise T nx ny w0 w e) :
    ∃! traj : (Fin (T + 1) → nx → ℝ) × (Fin T → nu → ℝ) × (Fin T → ny → ℝ),
      IsNonlinearClosedLoopTrajectory nl Φ Ξ z v w0 w e traj.1 traj.2.1 traj.2.2 ∧
        ∀ k : Fin T,
          linfNormLe (traj.1 k.castSucc - z k.castSucc) (τ k) ∧
          linfNormLe (traj.2.1 k - v k) (τ k) ∧
          inSafeSet S (traj.1 k.castSucc) (traj.2.1 k) := by
  rcases (isNonlinearSLSFeasible_iff nl sys S Ξ σ Υ z v τ Φ).mp hFeas with
    ⟨hNom, hC, hCausal, hSLP, hSafe, hTube⟩
  obtain ⟨⟨x, u, y⟩, hTraj, hUniq⟩ :=
    existsUnique_nonlinearClosedLoopTrajectory nl sys Φ hCausal hSLP Ξ z v w0 w e
  exact ⟨(x, u, y), ⟨hTraj, robust_constraint_nonlinear nl sys S Φ Ξ σ Υ z v τ
    hC hCausal hSLP hNom hLin hPerc hSafe hTube hNoise hTraj⟩, fun traj' h' ↦ hUniq traj' h'.1⟩

end NonlinearSLSSynthesis

section CausalAffinePolicy

/-- Causal affine time-varying output-feedback control law (`eq:affine`, L526), where `y j`
denotes the one-step delayed reduced measurement $y_{j+1}^r$. -/
def evalCausalAffinePolicy {T : ℕ} {nx nu ny : Type*} [Fintype nx] [Fintype ny]
    (Cr : Matrix ny nx ℝ) (v : Fin T → nu → ℝ)
    (K0 : Fin T → Matrix nu nx ℝ) (K : Fin T → Fin T → Matrix nu ny ℝ)
    (z : Fin (T + 1) → nx → ℝ) (x0 : nx → ℝ) (y : Fin T → ny → ℝ) (k : Fin T) : nu → ℝ :=
  v k + K0 k *ᵥ (x0 - z 0) +
    ∑ j : Fin k.1, K k ⟨j.1, Nat.lt_trans j.2 k.2⟩ *ᵥ
      (y ⟨j.1, Nat.lt_trans j.2 k.2⟩ - Cr *ᵥ z ⟨j.1, Nat.lt_succ_of_lt (Nat.lt_trans j.2 k.2)⟩)

/-- Definitional expansion of `evalCausalAffinePolicy`. -/
theorem evalCausalAffinePolicy_def {T : ℕ} {nx nu ny : Type*} [Fintype nx] [Fintype ny]
    (Cr : Matrix ny nx ℝ) (v : Fin T → nu → ℝ)
    (K0 : Fin T → Matrix nu nx ℝ) (K : Fin T → Fin T → Matrix nu ny ℝ)
    (z : Fin (T + 1) → nx → ℝ) (x0 : nx → ℝ) (y : Fin T → ny → ℝ) (k : Fin T) :
    evalCausalAffinePolicy Cr v K0 K z x0 y k =
      v k + K0 k *ᵥ (x0 - z 0) +
        ∑ j : Fin k.1, K k ⟨j.1, Nat.lt_trans j.2 k.2⟩ *ᵥ
          (y ⟨j.1, Nat.lt_trans j.2 k.2⟩ -
            Cr *ᵥ z ⟨j.1, Nat.lt_succ_of_lt (Nat.lt_trans j.2 k.2)⟩) := by
  rw [evalCausalAffinePolicy]

/-- Agreement between `evalCausalAffinePolicy` (with $K^0_k = 0$) and stacked strictly block lower
triangular gain evaluation (`eq:affine`, L526). -/
theorem evalCausalAffinePolicy_eq_stacked {T : ℕ} {nx nu ny : Type*} [Fintype nx] [Fintype ny]
    (Cr : Matrix ny nx ℝ) (v : Fin T → nu → ℝ)
    (K : Matrix (Fin T × nu) (Fin T × ny) ℝ) (hK : IsStrictBlockLowerTri K)
    (z : Fin (T + 1) → nx → ℝ) (x0 : nx → ℝ) (y : Fin T → ny → ℝ) (k : Fin T) :
    evalCausalAffinePolicy Cr v (fun _ ↦ 0) (blkGet K) z x0 y k =
      v k + vecGet (K *ᵥ vecOf (fun j ↦ y j - Cr *ᵥ z j.castSucc)) k := by
  rw [evalCausalAffinePolicy_def, Matrix.zero_mulVec, add_zero, vecGet_mulVec]; congr 1
  let e : Fin (k.1 + (T - k.1)) ≃ Fin T := finCongr (by omega)
  let g : Fin T → nu → ℝ :=
    fun j ↦ blkGet K k j *ᵥ vecGet (vecOf fun r ↦ y r - Cr *ᵥ z r.castSucc) j
  change ∑ j : Fin k.1, g ⟨j.1, Nat.lt_trans j.2 k.2⟩ = ∑ j : Fin T, g j
  rw [← Equiv.sum_comp e g, Fin.sum_univ_add]
  have hTail : ∑ r : Fin (T - k.1), g (e (Fin.natAdd k.1 r)) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_; dsimp only [g]
    rw [hK k (e (Fin.natAdd k.1 r)) (by change k.1 ≤ k.1 + r.1; omega), Matrix.zero_mulVec]
  rw [hTail, add_zero]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [g]; rw [vecGet_vecOf]
  have hIdx : e (Fin.castAdd (T - k.1) j) = ⟨j.1, Nat.lt_trans j.2 k.2⟩ := Fin.ext rfl
  rw [hIdx]; rfl

end CausalAffinePolicy

section PerceptionCalibration

private lemma calibrationPolynomialLoss_eq {nx : Type*} {N M : ℕ}
    (m : (nx → ℝ) → (Fin M → ℝ)) (xData : Fin N → nx → ℝ)
    (γ μ : ℝ) (β : Fin M → ℝ) (ξ : Fin N → ℝ) :
    calibrationPolynomialLoss m xData γ μ β ξ =
      (∑ i : Fin N, ∑ p : Fin M, β p * m (xData i) p) +
        γ * (∑ p : Fin M, (β p) ^ 2) + μ * (∑ i : Fin N, ξ i) := rfl

/-- Nonnegativity of `calibrationPolynomialLoss` when $\gamma \ge 0$, $\mu \ge 0$,
$\xi_i \ge 0$, and $\beta^\top m(x_i) \ge 0$ (`eq:optimal_polynomial`, L774–776). -/
theorem calibrationPolynomialLoss_nonneg {nx : Type*} {N M : ℕ}
    (m : (nx → ℝ) → (Fin M → ℝ)) (xData : Fin N → nx → ℝ)
    {γ μ : ℝ} {β : Fin M → ℝ} {ξ : Fin N → ℝ}
    (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hξ : ∀ i : Fin N, 0 ≤ ξ i)
    (hPred : ∀ i : Fin N, 0 ≤ ∑ p : Fin M, β p * m (xData i) p) :
    0 ≤ calibrationPolynomialLoss m xData γ μ β ξ := by
  rw [calibrationPolynomialLoss_eq]
  have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hPred i
  have h2 := mul_nonneg hγ (Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) ↦ sq_nonneg (β p))
  have h3 := mul_nonneg hμ (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hξ i)
  linarith

/-- Nonnegativity of `calibrationPolynomialLoss` for any feasible point `(β, ξ)` of
`eq:optimal_polynomial` (L774–780) with $\xi_i \le r_i$. -/
theorem calibrationPolynomialLoss_nonneg_of_feasible {nx : Type*} {N M : ℕ}
    (m : (nx → ℝ) → (Fin M → ℝ)) (xData : Fin N → nx → ℝ) (r : Fin N → ℝ)
    {γ μ : ℝ} {β : Fin M → ℝ} {ξ : Fin N → ℝ}
    (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hξ : ∀ i : Fin N, 0 ≤ ξ i) (hSlack : ∀ i : Fin N, ξ i ≤ r i)
    (hFeas : ∀ i : Fin N, r i - ξ i ≤ ∑ p : Fin M, β p * m (xData i) p) :
    0 ≤ calibrationPolynomialLoss m xData γ μ β ξ :=
  calibrationPolynomialLoss_nonneg m xData hγ hμ hξ fun i ↦ by
    have := hSlack i; have := hFeas i; linarith

private lemma exists_unitLinfBall_smul_one_eq {α : Type*} [Fintype α] [DecidableEq α]
    (r : α → ℝ) (s : ℝ) (hs : 0 ≤ s) (hr : linfNormLe r s) :
    ∃ eHat ∈ unitLinfBall α, r = (s • (1 : Matrix α α ℝ)) *ᵥ eHat := by
  by_cases hs0 : s = 0
  · refine ⟨0, fun _ ↦ by simp, ?_⟩
    ext a; have ha : r a = 0 := abs_nonpos_iff.mp ((hr a).trans_eq hs0); simp [hs0, ha]
  · refine ⟨fun a ↦ r a / s, fun a ↦ ?_, ?_⟩
    · rw [abs_div, abs_of_nonneg hs]
      exact (div_le_one (lt_of_le_of_ne hs (Ne.symm hs0))).mpr (hr a)
    · ext a; simp [Matrix.smul_mulVec, Matrix.one_mulVec, mul_div_cancel₀ _ hs0]

/-- Certification of `PerceptionErrorBound` from a nonnegative scalar envelope $b(x)$ via
$\Upsilon(x, \tau) = b(x) I_{n_y}$ (`sec:method_error_bound`, `eq:optimal_polynomial`–L786). -/
theorem perceptionErrorBound_of_scalarEnvelope
    {T : ℕ} {nx nu ny : Type*} [Fintype ny] [DecidableEq ny]
    (nl : NonlinearControlSystem nx nu ny) (b : (nx → ℝ) → ℝ)
    (z : Fin (T + 1) → nx → ℝ) (τ : Fin T → ℝ)
    (hbNonneg : ∀ k : Fin T, 0 ≤ b (z k.castSucc))
    (hb : ∀ (k : Fin T) (Δx : nx → ℝ) (Δu : nu → ℝ) (e : ny → ℝ),
      linfNormLe Δx (τ k) → linfNormLe Δu (τ k) → e ∈ unitLinfBall ny →
      linfNormLe (nl.Fr (z k.castSucc + Δx) *ᵥ e) (b (z k.castSucc))) :
    PerceptionErrorBound nl (fun x _ ↦ b x • (1 : Matrix ny ny ℝ)) z τ :=
  fun k Δx Δu e hΔx hΔu he ↦ exists_unitLinfBall_smul_one_eq
    (nl.Fr (z k.castSucc + Δx) *ᵥ e) (b (z k.castSucc)) (hbNonneg k) (hb k Δx Δu e hΔx hΔu he)

end PerceptionCalibration

section SCPSubproblem

/-- Linearized LTV error model around `(z, v)` and `τ` (`sec:method_sls`,
`eq:linearized_dynamics`, `sec:method_scp_alg`, Algorithm 1 Step 1). -/
def linearizedLTVSystem {T : ℕ} {nx nu ny : Type*} [DecidableEq nx]
    (nl : NonlinearControlSystem nx nu ny) (A : (nx → ℝ) → (nu → ℝ) → Matrix nx nx ℝ)
    (B : (nx → ℝ) → (nu → ℝ) → Matrix nx nu ℝ) (Ξ : Matrix nx nx ℝ)
    (σ : ℝ → (nx → ℝ) → (nu → ℝ) → ℝ) (Υ : (nx → ℝ) → ℝ → Matrix ny ny ℝ)
    (z : Fin (T + 1) → nx → ℝ) (v : Fin T → nu → ℝ) (τ : Fin T → ℝ) :
    LTVSystemData T nx nu ny where
  A := fun k ↦ A (z k.castSucc) (v k)
  B := fun k ↦ B (z k.castSucc) (v k)
  C := fun _ ↦ nl.Cr
  Ξ := Ξ
  E := fun k ↦ σ (τ k) (z k.castSucc) (v k) • (1 : Matrix nx nx ℝ)
  F := fun k ↦ Υ (z k.castSucc) (τ k)

section Accessors
variable {T : ℕ} {nx nu ny : Type*} [DecidableEq nx]
    (nl : NonlinearControlSystem nx nu ny) (A : (nx → ℝ) → (nu → ℝ) → Matrix nx nx ℝ)
    (B : (nx → ℝ) → (nu → ℝ) → Matrix nx nu ℝ) (Ξ : Matrix nx nx ℝ)
    (σ : ℝ → (nx → ℝ) → (nu → ℝ) → ℝ) (Υ : (nx → ℝ) → ℝ → Matrix ny ny ℝ)
    (z : Fin (T + 1) → nx → ℝ) (v : Fin T → nu → ℝ) (τ : Fin T → ℝ)

@[simp] lemma linearizedLTVSystem_A (k : Fin T) :
    (linearizedLTVSystem nl A B Ξ σ Υ z v τ).A k = A (z k.castSucc) (v k) := by
  rw [linearizedLTVSystem]
@[simp] lemma linearizedLTVSystem_B (k : Fin T) :
    (linearizedLTVSystem nl A B Ξ σ Υ z v τ).B k = B (z k.castSucc) (v k) := by
  rw [linearizedLTVSystem]
@[simp] lemma linearizedLTVSystem_C (k : Fin T) :
    (linearizedLTVSystem nl A B Ξ σ Υ z v τ).C k = nl.Cr := by rw [linearizedLTVSystem]
@[simp] lemma linearizedLTVSystem_Ξ :
    (linearizedLTVSystem nl A B Ξ σ Υ z v τ).Ξ = Ξ := by rw [linearizedLTVSystem]
@[simp] lemma linearizedLTVSystem_E (k : Fin T) :
    (linearizedLTVSystem nl A B Ξ σ Υ z v τ).E k =
      σ (τ k) (z k.castSucc) (v k) • (1 : Matrix nx nx ℝ) := by rw [linearizedLTVSystem]
@[simp] lemma linearizedLTVSystem_F (k : Fin T) :
    (linearizedLTVSystem nl A B Ξ σ Υ z v τ).F k = Υ (z k.castSucc) (τ k) := by
  rw [linearizedLTVSystem]
end Accessors

/-- Double-Riccati feasibility at every SCP subproblem iteration (`sec:method_scp_alg`,
Algorithm 1 Steps 2b–2d, L880–882). -/
theorem scp_subproblem_doubleRiccati_feasible
    {T : ℕ} {nx nu ny : Type*} [Fintype nx] [Fintype nu] [Fintype ny]
    [DecidableEq nx] [DecidableEq nu] [DecidableEq ny]
    (nl : NonlinearControlSystem nx nu ny) (A : (nx → ℝ) → (nu → ℝ) → Matrix nx nx ℝ)
    (B : (nx → ℝ) → (nu → ℝ) → Matrix nx nu ℝ) (Ξ : Matrix nx nx ℝ)
    (σ : ℝ → (nx → ℝ) → (nu → ℝ) → ℝ) (Υ : (nx → ℝ) → ℝ → Matrix ny ny ℝ)
    (z : Fin (T + 1) → nx → ℝ) (v : Fin T → nu → ℝ) (τ : Fin T → ℝ)
    (Q P : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) :
    let sys := linearizedLTVSystem nl A B Ξ σ Υ z v τ
    let Φ := doubleRiccatiSLSResponse sys Q P R
    IsCausalSLSResponse Φ ∧ SatisfiesSLPConstraints sys Φ := by
  intro sys Φ
  exact ⟨isCausalSLSResponse_doubleRiccatiSLSResponse sys Q P R,
    satisfiesSLPConstraints_doubleRiccatiSLSResponse sys Q P R⟩

/-- End-to-end feasibility and closed-loop safety of an SCP iterate (`sec:method_scp_alg`,
Algorithm 1 Steps 2b–2e). -/
theorem scp_iterate_nonlinear_safe
    {T : ℕ} {nx nu ny nc : Type*} [Fintype nx] [Fintype nu] [Fintype ny]
    [DecidableEq nx] [DecidableEq nu] [DecidableEq ny]
    (nl : NonlinearControlSystem nx nu ny) (S : PolytopicSafeSet nx nu nc)
    (A : (nx → ℝ) → (nu → ℝ) → Matrix nx nx ℝ) (B : (nx → ℝ) → (nu → ℝ) → Matrix nx nu ℝ)
    (Ξ : Matrix nx nx ℝ) (σ : ℝ → (nx → ℝ) → (nu → ℝ) → ℝ)
    (Υ : (nx → ℝ) → ℝ → Matrix ny ny ℝ) (Q P : Matrix nx nx ℝ) (R : Matrix nu nu ℝ)
    {z : Fin (T + 1) → nx → ℝ} {v : Fin T → nu → ℝ} {τ : Fin T → ℝ}
    (hNom : IsNominalTrajectory nl z v)
    (hLin : LinearizationErrorBound nl (fun k ↦ A (z k.castSucc) (v k))
      (fun k ↦ B (z k.castSucc) (v k)) σ z v τ)
    (hPerc : PerceptionErrorBound nl Υ z τ)
    (hSafe : nonlinearTightenedSafeSatisfied S
      (doubleRiccatiSLSResponse (linearizedLTVSystem nl A B Ξ σ Υ z v τ) Q P R) Ξ σ Υ z v τ)
    (hTube : nonlinearTightenedTubeSatisfied
      (doubleRiccatiSLSResponse (linearizedLTVSystem nl A B Ξ σ Υ z v τ) Q P R) Ξ σ Υ z v τ)
    {w0 : nx → ℝ} {w : Fin T → nx → ℝ} {e : Fin T → ny → ℝ}
    (hNoise : CalibratedNoise T nx ny w0 w e) :
    let sys := linearizedLTVSystem nl A B Ξ σ Υ z v τ
    let Φ := doubleRiccatiSLSResponse sys Q P R
    IsNonlinearSLSFeasible nl sys S Ξ σ Υ z v τ Φ ∧
      ∃! traj : (Fin (T + 1) → nx → ℝ) × (Fin T → nu → ℝ) × (Fin T → ny → ℝ),
        IsNonlinearClosedLoopTrajectory nl Φ Ξ z v w0 w e traj.1 traj.2.1 traj.2.2 ∧
          ∀ k : Fin T,
            linfNormLe (traj.1 k.castSucc - z k.castSucc) (τ k) ∧
            linfNormLe (traj.2.1 k - v k) (τ k) ∧
            inSafeSet S (traj.1 k.castSucc) (traj.2.1 k) := by
  intro sys Φ
  obtain ⟨hCausal, hSLP⟩ := scp_subproblem_doubleRiccati_feasible nl A B Ξ σ Υ z v τ Q P R
  have hFeas : IsNonlinearSLSFeasible nl sys S Ξ σ Υ z v τ Φ :=
    (isNonlinearSLSFeasible_iff nl sys S Ξ σ Υ z v τ Φ).mpr
      ⟨hNom, fun _ ↦ linearizedLTVSystem_C _ _ _ _ _ _ _ _ _ _, hCausal, hSLP, hSafe, hTube⟩
  exact ⟨hFeas, nonlinear_of_sls_feasible_safe nl sys S Ξ σ Υ hFeas hLin hPerc hNoise⟩

end SCPSubproblem

section AppendixCBenchmarks

/-- Forward-Euler discretization $x_{k+1} = x_k + \Delta t \, f(x_k, u_k)$
(`app:light_dark`–`app:hardware`). -/
def eulerStep {nx nu : Type*} (f : (nx → ℝ) → (nu → ℝ) → (nx → ℝ)) (dt : ℝ)
    (x : nx → ℝ) (u : nu → ℝ) : nx → ℝ := fun i ↦ x i + dt * f x u i

/-- Polytopic representation of coordinatewise box constraints
$x_{\mathrm{lo}} \le x \le x_{\mathrm{hi}}$, $u_{\mathrm{lo}} \le u \le u_{\mathrm{hi}}$. -/
def boxSafeSet {nx nu : Type*} [DecidableEq nx] [DecidableEq nu]
    (xLo xHi : nx → ℝ) (uLo uHi : nu → ℝ) :
    PolytopicSafeSet nx nu ((nx ⊕ nx) ⊕ (nu ⊕ nu)) where
  cx := fun
    | Sum.inl (Sum.inl a) => Pi.single a 1 | Sum.inl (Sum.inr a) => Pi.single a (-1)
    | Sum.inr _ => 0
  cu := fun
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl a) => Pi.single a 1 | Sum.inr (Sum.inr a) => Pi.single a (-1)
  b := fun
    | Sum.inl (Sum.inl a) => -xHi a | Sum.inl (Sum.inr a) => xLo a
    | Sum.inr (Sum.inl a) => -uHi a | Sum.inr (Sum.inr a) => uLo a

private lemma sum_pi_single_mul {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (c : ℝ) (w : α → ℝ) : (∑ j, (Pi.single a c : α → ℝ) j * w j) = c * w a := by
  simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Membership in `boxSafeSet` is equivalent to coordinatewise upper and lower bounds. -/
theorem inSafeSet_boxSafeSet_iff {nx nu : Type*}
    [Fintype nx] [Fintype nu] [DecidableEq nx] [DecidableEq nu]
    (xLo xHi : nx → ℝ) (uLo uHi : nu → ℝ) (x : nx → ℝ) (u : nu → ℝ) :
    inSafeSet (boxSafeSet xLo xHi uLo uHi) x u ↔
      (∀ a, xLo a ≤ x a ∧ x a ≤ xHi a) ∧ (∀ a, uLo a ≤ u a ∧ u a ≤ uHi a) := by
  rw [inSafeSet_def]; constructor
  · intro h
    refine ⟨fun a ↦ ⟨?_, ?_⟩, fun a ↦ ⟨?_, ?_⟩⟩
    · have h1 := h (Sum.inl (Sum.inr a)); simp only [boxSafeSet, sum_pi_single_mul,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h1; linarith
    · have h1 := h (Sum.inl (Sum.inl a)); simp only [boxSafeSet, sum_pi_single_mul,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h1; linarith
    · have h1 := h (Sum.inr (Sum.inr a)); simp only [boxSafeSet, sum_pi_single_mul,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at h1; linarith
    · have h1 := h (Sum.inr (Sum.inl a)); simp only [boxSafeSet, sum_pi_single_mul,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at h1; linarith
  · rintro ⟨hx, hu⟩ ((a | a) | (a | a)) <;>
      simp only [boxSafeSet, sum_pi_single_mul, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero, zero_add]
    · linarith [(hx a).2]
    · linarith [(hx a).1]
    · linarith [(hu a).2]
    · linarith [(hu a).1]

/-- Light-Dark 2D single-integrator vector field (`app:light_dark`, L1365–1371). -/
def lightDarkDynamics (_ : Fin 2 → ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ := u

/-- Light-Dark observation noise bound $F(x) = 0.02 (p_x - 2)^2$ (`app:light_dark`, L1374). -/
def lightDarkObsBound (x : Fin 2 → ℝ) : ℝ := 0.02 * (x 0 - 2) ^ 2

/-- 4D Dubins' car vector field (`app:parking_lot`, `eq:dynamics_dubins`, L1379–1385). -/
noncomputable def dubinsCarDynamics (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) : Fin 4 → ℝ
  | 0 => x 3 * Real.cos (x 2) | 1 => x 3 * Real.sin (x 2) | 2 => u 0 | 3 => u 1

/-- Learned $3 \times 4$ reduced observation matrix $C^r$ (`app:parking_lot`, L1393–1397). -/
def parkingLotCr : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun
    | 0, 0 => 0.976 | 0, 1 => 0.132 | 0, 2 => -0.172 | 0, 3 => 0
    | 1, 0 => -0.216 | 1, 1 => 0.668 | 1, 2 => -0.712 | 1, 3 => 0
    | 2, 0 => 0.0209 | 2, 1 => 0.733 | 2, 2 => 0.680 | 2, 3 => 0

/-- 10D 3D quadrotor vector field (`app:quad`, `eq:dynamics_quad`, L1404–1410). -/
noncomputable def quadrotor10DDynamics (g : ℝ) (x : Fin 10 → ℝ) (u : Fin 3 → ℝ) : Fin 10 → ℝ
  | 0 => x 3 | 1 => x 4 | 2 => x 5
  | 3 => g * Real.tan (x 6) - 3 * x 3 | 4 => g * Real.tan (x 7) - 3 * x 4 | 5 => u 2 - g - x 5
  | 6 => -10 * x 6 + x 8 | 7 => -10 * x 7 + x 9
  | 8 => -10 * x 6 + 50 * u 0 | 9 => -10 * x 7 + 50 * u 1

/-- Learned $5 \times 10$ reduced observation matrix $C^r$ (`app:quad`, L1428–1434). -/
def quadrotorCr : Matrix (Fin 5) (Fin 10) ℝ :=
  Matrix.of fun
    | 0, 0 => 0.34 | 0, 1 => -0.78 | 0, 2 => 0.15 | 0, 6 => -0.27 | 0, 7 => -0.42
    | 1, 0 => -0.47 | 1, 1 => -0.62 | 1, 2 => -0.22 | 1, 6 => 0.24 | 1, 7 => 0.53
    | 2, 0 => 0.78 | 2, 1 => -0.04 | 2, 2 => -0.33 | 2, 6 => 0.42 | 2, 7 => 0.32
    | 3, 0 => 0.07 | 3, 1 => -0.05 | 3, 2 => 0.89 | 3, 6 => 0.40 | 3, 7 => 0.20
    | 4, 0 => 0.21 | 4, 1 => 0.04 | 4, 2 => 0.18 | 4, 6 => -0.72 | 4, 7 => 0.63
    | _, _ => 0

/-- 5D modified Dubins' car (TurtleBot) vector field (`app:hardware`, L1500–1506). -/
noncomputable def turtlebot5DDynamics (x : Fin 5 → ℝ) (u : Fin 2 → ℝ) : Fin 5 → ℝ
  | 0 => x 3 * Real.cos (x 2) | 1 => x 3 * Real.sin (x 2) | 2 => x 4 | 3 => u 0 | 4 => u 1

/-- Learned $3 \times 5$ reduced observation matrix $C^r$ (`app:hardware`, L1517–1521). -/
def turtlebotCr : Matrix (Fin 3) (Fin 5) ℝ :=
  Matrix.of fun
    | 0, 0 => -0.184 | 0, 1 => 0.008 | 0, 2 => -0.983
    | 1, 0 => -0.435 | 1, 1 => 0.443 | 1, 2 => 0.784
    | 2, 0 => 0.610 | 2, 1 => -0.193 | 2, 2 => -0.768 | _, _ => 0

/-- Nominal trajectory quadratic tracking objective $J_{\mathrm{traj}}(\mathbf{z}, \mathbf{v})$
(`app:cost_function`, `eq:full_trajectory_cost`, L1336–1337). -/
def nonlinearTrajectoryCost {T : ℕ} {nx nu : Type*} [Fintype nx] [Fintype nu]
    (Qbar Pbar : Matrix nx nx ℝ) (Rbar : Matrix nu nu ℝ)
    (xg : nx → ℝ) (z : Fin (T + 1) → nx → ℝ) (v : Fin T → nu → ℝ) : ℝ :=
  (∑ k : Fin T, ((z k.castSucc - xg) ⬝ᵥ (Qbar *ᵥ (z k.castSucc - xg)) + v k ⬝ᵥ (Rbar *ᵥ v k))) +
    (z (Fin.last T) - xg) ⬝ᵥ (Pbar *ᵥ (z (Fin.last T) - xg))

/-- Full nonlinear output-feedback SLS synthesis cost (`app:cost_function`,
`eq:full_nonlinear_of_sls_cost`, L1334–1361). -/
def fullNonlinearSLSCost {T : ℕ} {nx nu ny : Type*}
    [Fintype nx] [Fintype nu] [Fintype ny] [DecidableEq nx]
    (nl : NonlinearControlSystem nx nu ny) (A : (nx → ℝ) → (nu → ℝ) → Matrix nx nx ℝ)
    (B : (nx → ℝ) → (nu → ℝ) → Matrix nx nu ℝ) (Ξ : Matrix nx nx ℝ)
    (σ : ℝ → (nx → ℝ) → (nu → ℝ) → ℝ) (Υ : (nx → ℝ) → ℝ → Matrix ny ny ℝ)
    (Qbar Pbar Q P : Matrix nx nx ℝ) (Rbar R : Matrix nu nu ℝ)
    (xg : nx → ℝ) (z : Fin (T + 1) → nx → ℝ) (v : Fin T → nu → ℝ) (τ : Fin T → ℝ)
    (Φ : SLSResponse T nx nu ny) : ℝ :=
  nonlinearTrajectoryCost Qbar Pbar Rbar xg z v +
    lqgObjectiveCost (linearizedLTVSystem nl A B Ξ σ Υ z v τ) Q P R Φ

end AppendixCBenchmarks

section JointNonVacuityWitness

private noncomputable def sc2 (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := c • 1
private lemma sc2_zero : sc2 0 = 0 := zero_smul _ _
private lemma sc2_one : sc2 1 = 1 := one_smul _ _
private lemma sc2_add (a b : ℝ) : sc2 a + sc2 b = sc2 (a + b) := (add_smul a b _).symm
private lemma sc2_sub (a b : ℝ) : sc2 a - sc2 b = sc2 (a - b) := (sub_smul a b _).symm
private lemma sc2_neg (a : ℝ) : -sc2 a = sc2 (-a) := (neg_smul a _).symm
private lemma sc2_mul (a b : ℝ) : sc2 a * sc2 b = sc2 (a * b) := by
  dsimp only [sc2]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one]
private lemma sc2_transpose (a : ℝ) : (sc2 a)ᵀ = sc2 a := by
  dsimp only [sc2]; rw [Matrix.transpose_smul, Matrix.transpose_one]
private lemma sc2_inv {a : ℝ} (ha : a ≠ 0) : (sc2 a)⁻¹ = sc2 a⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_; rw [sc2_mul, mul_inv_cancel₀ ha, sc2_one]

private noncomputable def witnessNL : NonlinearControlSystem (Fin 2) (Fin 2) (Fin 2) where
  f := fun x u i ↦ match i with | 0 => x 0 + u 0 + (1 / 10 : ℝ) * (x 0) ^ 2 | 1 => x 1 + u 1
  E := fun _ ↦ sc2 (1 / 20)
  Cr := sc2 1
  Fr := fun x ↦ sc2 ((1 / 10 : ℝ) + (1 / 20 : ℝ) * (x 0) ^ 2)

private noncomputable def witnessJacX (x : Fin 2 → ℝ) (_ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ (if i = j then 1 else 0) + (if i = 0 ∧ j = 0 then (1 / 5 : ℝ) * x 0 else 0)
private noncomputable def witnessJacU (_ : Fin 2 → ℝ) (_ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  sc2 1
private noncomputable def witnessΞ : Matrix (Fin 2) (Fin 2) ℝ := sc2 (1 / 10)
private noncomputable def witnessSigma (r : ℝ) (_ : Fin 2 → ℝ) (_ : Fin 2 → ℝ) : ℝ :=
  (1 / 10 : ℝ) * r ^ 2 + (1 / 20 : ℝ)
private noncomputable def witnessEnv (x : Fin 2 → ℝ) : ℝ := (1 / 8 : ℝ) + (1 / 20 : ℝ) * (x 0) ^ 2
private noncomputable def witnessUps (x : Fin 2 → ℝ) (_ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  sc2 (witnessEnv x)
private def witnessZ : Fin 3 → Fin 2 → ℝ := fun _ _ ↦ 0
private def witnessV : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
private noncomputable def witnessTau : Fin 2 → ℝ := fun _ ↦ 1 / 2
private def witnessSafeSet :
    PolytopicSafeSet (Fin 2) (Fin 2) ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) :=
  boxSafeSet (fun _ ↦ -2) (fun _ ↦ 2) (fun _ ↦ -2) (fun _ ↦ 2)
private noncomputable def witnessSys : LTVSystemData 2 (Fin 2) (Fin 2) (Fin 2) :=
  linearizedLTVSystem witnessNL witnessJacX witnessJacU witnessΞ witnessSigma witnessUps
    witnessZ witnessV witnessTau
private noncomputable def witnessK : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  lqrBackGainK witnessSys (sc2 1) (sc2 1) (sc2 1)
private noncomputable def witnessL : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := kalmanPredGainL witnessSys
private noncomputable def witnessPhi : SLSResponse 2 (Fin 2) (Fin 2) (Fin 2) :=
  doubleRiccatiSLSResponse witnessSys (sc2 1) (sc2 1) (sc2 1)

private lemma witnessSys_A (k : Fin 2) : witnessSys.A k = sc2 1 := by
  dsimp only [witnessSys]; rw [linearizedLTVSystem_A, sc2_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessJacX, witnessZ]
private lemma witnessSys_B (k : Fin 2) : witnessSys.B k = sc2 1 := by
  dsimp only [witnessSys]; rw [linearizedLTVSystem_B]; rfl
private lemma witnessSys_C (k : Fin 2) : witnessSys.C k = sc2 1 := by
  dsimp only [witnessSys]; rw [linearizedLTVSystem_C]; rfl
private lemma witnessSys_Ξ : witnessSys.Ξ = sc2 (1 / 10) := by
  dsimp only [witnessSys]; rw [linearizedLTVSystem_Ξ]; rfl
private lemma witnessSys_E (k : Fin 2) : witnessSys.E k = sc2 (3 / 40) := by
  dsimp only [witnessSys]; rw [linearizedLTVSystem_E, ← sc2]
  exact congrArg sc2 (by dsimp only [witnessSigma, witnessTau, witnessZ, witnessV]; norm_num)
private lemma witnessSys_F (k : Fin 2) : witnessSys.F k = sc2 (1 / 8) := by
  dsimp only [witnessSys]; rw [linearizedLTVSystem_F]
  exact congrArg sc2 (by dsimp only [witnessEnv, witnessZ]; norm_num)

private noncomputable def kVal (k : Fin 2) : ℝ := match k.1 with | 0 => -(3 / 5) | _ => -(1 / 2)
private noncomputable def bxVal (r s : Fin 3) : ℝ :=
  match r.1, s.1 with
  | 0, 0 => 1 | 1, 0 => 2 / 5 | 1, 1 => 1 | 2, 0 => 1 / 5 | 2, 1 => 1 / 2 | 2, 2 => 1 | _, _ => 0
private noncomputable def hxVal (r s : Fin 3) : ℝ :=
  match r.1, s.1 with
  | 0, 0 => 1 | 1, 0 => 25 / 41 | 1, 1 => 1
  | 2, 0 => 25625 / 73554 | 2, 1 => 1025 / 1794 | 2, 2 => 1 | _, _ => 0
private noncomputable def hyVal (r : Fin 3) (s : Fin 2) : ℝ :=
  match r.1, s.1 with
  | 1, 0 => -(16 / 41) | 2, 0 => -(200 / 897) | 2, 1 => -(769 / 1794) | _, _ => 0

private lemma blkGet_mul_fin3 {m n : ℕ}
    (A : Matrix (Fin m × Fin 2) (Fin 3 × Fin 2) ℝ)
    (B : Matrix (Fin 3 × Fin 2) (Fin n × Fin 2) ℝ) (i : Fin m) (j : Fin n) :
    blkGet (A * B) i j =
      blkGet A i 0 * blkGet B 0 j + blkGet A i 1 * blkGet B 1 j + blkGet A i 2 * blkGet B 2 j := by
  rw [blkGet_mul, Fin.sum_univ_three, add_assoc]

private lemma witness_tables :
    (∀ k : Fin 2, witnessK k = sc2 (kVal k)) ∧
    (∀ r s : Fin 3, blkGet (ctrlStateResp witnessSys witnessK) r s = sc2 (bxVal r s)) ∧
    (∀ r s : Fin 3, blkGet (obsStateResp witnessSys witnessL) r s = sc2 (hxVal r s)) ∧
    (∀ (r : Fin 3) (s : Fin 2),
      blkGet (obsMeasResp witnessSys witnessL) r s = sc2 (hyVal r s)) := by
  have hS2 : lqrBackRiccatiS witnessSys (sc2 1) (sc2 1) (sc2 1) (1 : Fin 2).succ = sc2 1 :=
    lqrBackRiccatiS_last _ _ _ _
  have hK1 : witnessK 1 = sc2 (-(1 / 2)) := by
    dsimp only [witnessK]; rw [lqrBackGainK_eq_paper, hS2, witnessSys_A, witnessSys_B]
    simp only [sc2_transpose, sc2_mul, sc2_add, sc2_inv (by norm_num : (1 + 1 * 1 * 1 : ℝ) ≠ 0),
      sc2_neg]; exact congrArg sc2 (by norm_num)
  have hS1 : lqrBackRiccatiS witnessSys (sc2 1) (sc2 1) (sc2 1) (0 : Fin 2).succ = sc2 (3 / 2) := by
    rw [show (0 : Fin 2).succ = (1 : Fin 2).castSucc from rfl, lqrBackRiccatiS_castSucc_eq_paper,
      hS2, show lqrBackGainK witnessSys (sc2 1) (sc2 1) (sc2 1) 1 = witnessK 1 from rfl,
      hK1, witnessSys_A, witnessSys_B]; simp only [sc2_transpose, sc2_mul, sc2_add]
    exact congrArg sc2 (by norm_num)
  have hK0 : witnessK 0 = sc2 (-(3 / 5)) := by
    dsimp only [witnessK]; rw [lqrBackGainK_eq_paper, hS1, witnessSys_A, witnessSys_B]
    simp only [sc2_transpose, sc2_mul, sc2_add,
      sc2_inv (by norm_num : (1 + 1 * (3 / 2) * 1 : ℝ) ≠ 0), sc2_neg]
    exact congrArg sc2 (by norm_num)
  have hP0 : kalmanPredCov witnessSys (0 : Fin 2).castSucc = sc2 (1 / 100) := by
    rw [show (0 : Fin 2).castSucc = 0 from rfl, kalmanPredCov_zero, witnessSys_Ξ,
      sc2_transpose, sc2_mul]; exact congrArg sc2 (by norm_num)
  have hL0 : witnessL 0 = sc2 (-(16 / 41)) := by
    dsimp only [witnessL]; rw [kalmanPredGainL_def, hP0, witnessSys_F, witnessSys_C, witnessSys_A]
    simp only [sc2_transpose, sc2_mul, sc2_add,
      sc2_inv (by norm_num : (1 / 8 * (1 / 8) + 1 * (1 / 100) * 1 : ℝ) ≠ 0), sc2_neg]
    exact congrArg sc2 (by norm_num)
  have hP1 : kalmanPredCov witnessSys (1 : Fin 2).castSucc = sc2 (769 / 65600) := by
    rw [show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl, kalmanPredCov_succ_eq_paper, hP0,
      show kalmanPredGainL witnessSys 0 = witnessL 0 from rfl, hL0, witnessSys_E, witnessSys_A,
      witnessSys_C]; simp only [sc2_transpose, sc2_mul, sc2_add]; exact congrArg sc2 (by norm_num)
  have hL1 : witnessL 1 = sc2 (-(769 / 1794)) := by
    dsimp only [witnessL]; rw [kalmanPredGainL_def, hP1, witnessSys_F, witnessSys_C, witnessSys_A]
    simp only [sc2_transpose, sc2_mul, sc2_add,
      sc2_inv (by norm_num : (1 / 8 * (1 / 8) + 1 * (769 / 65600) * 1 : ℝ) ≠ 0), sc2_neg]
    exact congrArg sc2 (by norm_num)
  have hbx_d : ∀ r : Fin 3, blkGet (ctrlStateResp witnessSys witnessK) r r = sc2 1 :=
    fun r ↦ (blkGet_ctrlStateResp_self _ _ r).trans sc2_one.symm
  have hhx_d : ∀ r : Fin 3, blkGet (obsStateResp witnessSys witnessL) r r = sc2 1 :=
    fun r ↦ (blkGet_obsStateResp_self _ _ r).trans sc2_one.symm
  have hbx10 : blkGet (ctrlStateResp witnessSys witnessK) 1 0 = sc2 (2 / 5) := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
      blkGet_ctrlStateResp_succ witnessSys witnessK (k := 0) (j := 0) le_rfl,
      show (0 : Fin 2).castSucc = 0 from rfl, hbx_d 0, witnessSys_A, witnessSys_B, hK0]
    simp only [sc2_mul, sc2_add]; exact congrArg sc2 (by norm_num)
  have hbx21 : blkGet (ctrlStateResp witnessSys witnessK) 2 1 = sc2 (1 / 2) := by
    rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
      blkGet_ctrlStateResp_succ witnessSys witnessK (k := 1) (j := 1) le_rfl,
      show (1 : Fin 2).castSucc = 1 from rfl, hbx_d 1, witnessSys_A, witnessSys_B, hK1]
    simp only [sc2_mul, sc2_add]; exact congrArg sc2 (by norm_num)
  have hbx20 : blkGet (ctrlStateResp witnessSys witnessK) 2 0 = sc2 (1 / 5) := by
    rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
      blkGet_ctrlStateResp_succ witnessSys witnessK (k := 1) (j := 0) (by decide),
      show (1 : Fin 2).castSucc = 1 from rfl, witnessSys_A, witnessSys_B, hK1, hbx10]
    simp only [sc2_mul, sc2_add]; exact congrArg sc2 (by norm_num)
  have hhy10 : blkGet (obsMeasResp witnessSys witnessL) 1 0 = sc2 (-(16 / 41)) := by
    rw [blkGet_obsMeasResp_of_lt witnessSys witnessL (k := 1) (j := 0) (by decide),
      show (0 : Fin 2).succ = 1 from rfl, hhx_d 1, hL0, sc2_transpose, sc2_mul]
    exact congrArg sc2 (by norm_num)
  have hhx10 : blkGet (obsStateResp witnessSys witnessL) 1 0 = sc2 (25 / 41) := by
    rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
      blkGet_obsStateResp_castSucc_of_lt witnessSys witnessL (k := 1) (j := 0) (by decide),
      show (0 : Fin 2).succ = 1 from rfl, hhx_d 1, witnessSys_A, witnessSys_C, hhy10]
    simp only [sc2_mul, sc2_add]; exact congrArg sc2 (by norm_num)
  have hhy21 : blkGet (obsMeasResp witnessSys witnessL) 2 1 = sc2 (-(769 / 1794)) := by
    rw [blkGet_obsMeasResp_of_lt witnessSys witnessL (k := 2) (j := 1) (by decide),
      show (1 : Fin 2).succ = 2 from rfl, hhx_d 2, hL1, sc2_transpose, sc2_mul]
    exact congrArg sc2 (by norm_num)
  have hhx21 : blkGet (obsStateResp witnessSys witnessL) 2 1 = sc2 (1025 / 1794) := by
    rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
      blkGet_obsStateResp_castSucc_of_lt witnessSys witnessL (k := 2) (j := 1) (by decide),
      show (1 : Fin 2).succ = 2 from rfl, hhx_d 2, witnessSys_A, witnessSys_C, hhy21]
    simp only [sc2_mul, sc2_add]; exact congrArg sc2 (by norm_num)
  have hhy20 : blkGet (obsMeasResp witnessSys witnessL) 2 0 = sc2 (-(200 / 897)) := by
    rw [blkGet_obsMeasResp_of_lt witnessSys witnessL (k := 2) (j := 0) (by decide),
      show (0 : Fin 2).succ = 1 from rfl, hhx21, hL0, sc2_transpose, sc2_mul]
    exact congrArg sc2 (by norm_num)
  have hhx20 : blkGet (obsStateResp witnessSys witnessL) 2 0 = sc2 (25625 / 73554) := by
    rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
      blkGet_obsStateResp_castSucc_of_lt witnessSys witnessL (k := 2) (j := 0) (by decide),
      show (0 : Fin 2).succ = 1 from rfl, hhx21, witnessSys_A, witnessSys_C, hhy20]
    simp only [sc2_mul, sc2_add]; exact congrArg sc2 (by norm_num)
  refine ⟨fun k ↦ ?_, fun r s ↦ ?_, fun r s ↦ ?_, fun r s ↦ ?_⟩
  · fin_cases k <;> simp [kVal, hK0, hK1]
  · fin_cases r <;> fin_cases s <;>
      simp [bxVal, hbx_d, hbx10, hbx21, hbx20, blkGet_ctrlStateResp_of_lt, ← sc2_zero]
  · fin_cases r <;> fin_cases s <;>
      simp [hxVal, hhx_d, hhx10, hhx21, hhx20, blkGet_obsStateResp_of_lt, ← sc2_zero]
  · fin_cases r <;> fin_cases s <;>
      simp [hyVal, hhy10, hhy21, hhy20, blkGet_obsMeasResp_of_le, ← sc2_zero]

private lemma witness_phi_blocks_bounded :
    (∀ (k : Fin 2) (j : Fin 3), ∃ c : ℝ, |c| ≤ 1 ∧ blkGet witnessPhi.Φxw k.castSucc j = sc2 c) ∧
    (∀ (k : Fin 2) (j : Fin 3), ∃ c : ℝ, |c| ≤ 1 ∧ blkGet witnessPhi.Φuw k j = sc2 c) ∧
    (∀ (k : Fin 2) (j : Fin 2), ∃ c : ℝ, |c| ≤ 1 ∧ blkGet witnessPhi.Φxe k.castSucc j = sc2 c) ∧
    (∀ (k : Fin 2) (j : Fin 2), ∃ c : ℝ, |c| ≤ 1 ∧ blkGet witnessPhi.Φue k j = sc2 c) ∧
    blkGet witnessPhi.Φxe 1 0 = 0 ∧ blkGet witnessPhi.Φue 1 0 = sc2 (-(8 / 41)) := by
  obtain ⟨hK, hbx, hhx, hhy⟩ := witness_tables; dsimp only [witnessK, witnessL] at hK hbx hhx hhy
  have hM : ∀ r s : Fin 3, blkGet (stateTransitionOp witnessSys) r s =
      sc2 ((if r = s then (1 : ℝ) else 0) - (if r.1 = s.1 + 1 then 1 else 0)) := by
    intro r s; rw [blkGet_stateTransitionOp, ← sc2_one, ← sc2_zero, ← sc2_sub]
    congr 2; · split_ifs <;> rfl
    · by_cases h : r.1 = s.1 + 1 <;> simp [h, witnessSys_A, sc2_one]
  have hxe_eq : ∀ k j : Fin 2, blkGet witnessPhi.Φxe k.castSucc j =
      sc2 (hyVal k.castSucc j - (bxVal k.castSucc 0 * hyVal 0 j +
        bxVal k.castSucc 1 * (hyVal 1 j - hyVal 0 j) +
        bxVal k.castSucc 2 * (hyVal 2 j - hyVal 1 j))) := by
    intro k j; dsimp only [witnessPhi]
    rw [doubleRiccatiSLSResponse_def, assembleDoubleRiccatiResponse_Φxe, Matrix.mul_assoc,
      blkGet_sub, blkGet_mul_fin3, blkGet_mul_fin3, blkGet_mul_fin3, blkGet_mul_fin3]
    simp only [hM, hbx, hhy, sc2_mul, sc2_add, sc2_sub]
    fin_cases k <;> fin_cases j <;> (dsimp [bxVal, hyVal]; exact congrArg sc2 (by norm_num))
  have hue_eq : ∀ k j : Fin 2, blkGet witnessPhi.Φue k j =
      sc2 (-(kVal k * bxVal k.castSucc 0 * hyVal 0 j +
        kVal k * bxVal k.castSucc 1 * (hyVal 1 j - hyVal 0 j) +
        kVal k * bxVal k.castSucc 2 * (hyVal 2 j - hyVal 1 j))) := by
    intro k j; dsimp only [witnessPhi]
    rw [doubleRiccatiSLSResponse_def, assembleDoubleRiccatiResponse_Φue, Matrix.mul_assoc,
      blkGet_neg, blkGet_mul_fin3, blkGet_mul_fin3, blkGet_mul_fin3, blkGet_mul_fin3]
    simp only [blkGet_ctrlInputResp_apply, hM, hbx, hhy, hK, sc2_mul, sc2_add, sc2_neg]
    fin_cases k <;> fin_cases j <;> (dsimp [bxVal, hyVal, kVal]; exact congrArg sc2 (by norm_num))
  refine ⟨fun k j ↦ ?_, fun k j ↦ ?_, fun k j ↦ ?_, fun k j ↦ ?_, ?_, ?_⟩
  · dsimp only [witnessPhi]
    rw [doubleRiccatiSLSResponse_def, assembleDoubleRiccatiResponse_Φxw, Matrix.mul_assoc,
      blkGet_sub, blkGet_add, blkGet_mul_fin3, blkGet_mul_fin3, blkGet_mul_fin3, blkGet_mul_fin3]
    simp only [hM, hbx, hhx, sc2_mul, sc2_add, sc2_sub]
    fin_cases k <;> fin_cases j <;> (dsimp [bxVal, hxVal]; refine ⟨_, ?_, rfl⟩; norm_num)
  · dsimp only [witnessPhi]
    rw [doubleRiccatiSLSResponse_def, assembleDoubleRiccatiResponse_Φuw, Matrix.mul_sub,
      Matrix.mul_one, blkGet_sub, blkGet_mul_fin3, blkGet_mul_fin3, blkGet_mul_fin3,
      blkGet_mul_fin3]
    simp only [blkGet_ctrlInputResp_apply, hM, hbx, hhx, hK, sc2_mul, sc2_add, sc2_sub]
    fin_cases k <;> fin_cases j <;> (dsimp [bxVal, hxVal, kVal]; refine ⟨_, ?_, rfl⟩; norm_num)
  · rw [hxe_eq]; fin_cases k <;> fin_cases j <;>
      (dsimp [bxVal, hyVal]; refine ⟨_, ?_, rfl⟩; norm_num)
  · rw [hue_eq]; fin_cases k <;> fin_cases j <;>
      (dsimp [bxVal, hyVal, kVal]; refine ⟨_, ?_, rfl⟩; norm_num)
  · change blkGet witnessPhi.Φxe (1 : Fin 2).castSucc 0 = 0
    rw [hxe_eq 1 0]; dsimp [bxVal, hyVal]; exact (congrArg sc2 (by norm_num)).trans sc2_zero
  · rw [hue_eq 1 0]; dsimp [bxVal, hyVal, kVal]; exact congrArg sc2 (by norm_num)

private lemma rowL1Norm_sc2_le {v : Fin 2 → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hv : |v 0| + |v 1| ≤ 1) : rowL1Norm (v ᵥ* sc2 s) ≤ s := by
  rw [rowL1Norm_def, Fin.sum_univ_two,
    show (v ᵥ* sc2 s) 0 = v 0 * s by simp [sc2, Matrix.vecMul, dotProduct],
    show (v ᵥ* sc2 s) 1 = v 1 * s by simp [sc2, Matrix.vecMul, dotProduct],
    abs_mul, abs_mul, abs_of_nonneg hs]; nlinarith

private lemma vecMul_sc2_l1_le {vx vu : Fin 2 → ℝ} {cx cu : ℝ}
    (hv : |vx 0| + |vx 1| + |vu 0| + |vu 1| ≤ 1) (hcx : |cx| ≤ 1) (hcu : |cu| ≤ 1) :
    |(vx ᵥ* sc2 cx + vu ᵥ* sc2 cu) 0| + |(vx ᵥ* sc2 cx + vu ᵥ* sc2 cu) 1| ≤ 1 := by
  rw [show (vx ᵥ* sc2 cx + vu ᵥ* sc2 cu) 0 = vx 0 * cx + vu 0 * cu by
      simp [sc2, Matrix.vecMul, dotProduct],
    show (vx ᵥ* sc2 cx + vu ᵥ* sc2 cu) 1 = vx 1 * cx + vu 1 * cu by
      simp [sc2, Matrix.vecMul, dotProduct]]
  have a0 : |vx 0 * cx| ≤ |vx 0| := by rw [abs_mul]; nlinarith [abs_nonneg (vx 0)]
  have a1 : |vx 1 * cx| ≤ |vx 1| := by rw [abs_mul]; nlinarith [abs_nonneg (vx 1)]
  have b0 : |vu 0 * cu| ≤ |vu 0| := by rw [abs_mul]; nlinarith [abs_nonneg (vu 0)]
  have b1 : |vu 1 * cu| ≤ |vu 1| := by rw [abs_mul]; nlinarith [abs_nonneg (vu 1)]
  linarith [abs_add_le (vx 0 * cx) (vu 0 * cu), abs_add_le (vx 1 * cx) (vu 1 * cu)]

private lemma row_eq_vecMul_single {m n : ℕ} (M : Matrix (Fin m × Fin 2) (Fin n × Fin 2) ℝ)
    (k : Fin m) (j : Fin n) (a : Fin 2) :
    (fun b ↦ (blkGet M k j) a b) = (Pi.single a (1 : ℝ)) ᵥ* blkGet M k j := by
  ext b; simp only [Matrix.vecMul, dotProduct, blkGet_apply, Fin.sum_univ_two]; fin_cases a <;> simp

private lemma witness_gain_ne_zero : recoverControllerGain witnessPhi ≠ 0 := by
  obtain ⟨_, _, _, _, hxe10, hue10⟩ := witness_phi_blocks_bounded
  have hCausal : IsCausalSLSResponse witnessPhi :=
    isCausalSLSResponse_doubleRiccatiSLSResponse witnessSys (sc2 1) (sc2 1) (sc2 1)
  have hSLP : SatisfiesSLPConstraints witnessSys witnessPhi :=
    satisfiesSLPConstraints_doubleRiccatiSLSResponse witnessSys (sc2 1) (sc2 1) (sc2 1)
  have hInvTri : IsBlockLowerTri witnessPhi.Φxw⁻¹ := isBlockLowerTri_inv_Φxw hCausal hSLP
  intro hZero
  have hblk := congrArg (fun M ↦ blkGet M (1 : Fin 2) (0 : Fin 2)) hZero
  rw [recoverControllerGain_def, blkGet_sub, blkGet_zero, sub_eq_zero, blkGet_mul_fin3,
    blkGet_mul_fin3, blkGet_mul_fin3, blkGet_mul_fin3, hCausal.2.1 1 2 (by decide),
    hInvTri 0 1 (by decide), hInvTri 0 2 (by decide), hInvTri 1 2 (by decide),
    hCausal.2.2.1 0 0 le_rfl, hxe10, hue10] at hblk
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero] at hblk
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hblk
  simp only [sc2, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at h00
  norm_num at h00

private lemma witness_hx0Sq {Δx : Fin 2 → ℝ} (hx0 : |Δx 0| ≤ 1 / 2) : (Δx 0) ^ 2 ≤ 1 / 4 := by
  have hsq : |Δx 0| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (Δx 0)]
  rw [sq_abs] at hsq; linarith

private lemma witness_lin_bound :
    LinearizationErrorBound witnessNL witnessSys.A witnessSys.B witnessSigma
      witnessZ witnessV witnessTau := by
  intro k Δx _ w hΔx _ hw i
  rw [witnessSys_A, witnessSys_B, sc2_one, Matrix.one_mulVec, Matrix.one_mulVec]
  have hx0Sq := witness_hx0Sq (hΔx 0)
  rw [show ∀ r, witnessZ r = 0 from fun _ ↦ rfl, show ∀ r, witnessV r = 0 from fun _ ↦ rfl,
    zero_add, zero_add]
  dsimp only [witnessNL, witnessSigma, witnessTau, sc2]
  fin_cases i <;>
    simp only [Pi.sub_apply, Pi.add_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, add_zero, zero_add, Fin.zero_eta, Fin.mk_one]
  · ring_nf
    have h2 : |Δx 0 ^ 2 * (1 / 10)| ≤ 1 / 40 := by rw [abs_of_nonneg (by positivity)]; linarith
    have h3 : |w 0 * (1 / 20)| ≤ 1 / 20 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20)]; linarith [hw 0]
    linarith [abs_add_le (Δx 0 ^ 2 * (1 / 10)) (w 0 * (1 / 20))]
  · ring_nf
    have h1 : |w 1 * (1 / 20)| ≤ 1 / 20 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20)]; linarith [hw 1]
    linarith

private lemma witness_perc_bound :
    PerceptionErrorBound witnessNL witnessUps witnessZ witnessTau := by
  refine perceptionErrorBound_of_scalarEnvelope witnessNL witnessEnv witnessZ witnessTau
    (fun k ↦ by dsimp only [witnessEnv, witnessZ]; norm_num) ?_
  intro k Δx _ e hΔx _ he i
  have hx0Sq := witness_hx0Sq (hΔx 0); have hei : |e i| ≤ 1 := he i
  rw [show ∀ r, witnessZ r = 0 from fun _ ↦ rfl, zero_add]
  dsimp only [witnessNL, witnessEnv, witnessTau, sc2]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 10 : ℝ) + (1 / 20 : ℝ) * (Δx 0) ^ 2)]
  nlinarith [abs_nonneg (e i)]

private lemma witness_tube_and_safe :
    nonlinearTightenedTubeSatisfied witnessPhi witnessΞ witnessSigma witnessUps
      witnessZ witnessV witnessTau ∧
    nonlinearTightenedSafeSatisfied witnessSafeSet witnessPhi witnessΞ witnessSigma witnessUps
      witnessZ witnessV witnessTau := by
  obtain ⟨hxwB, huwB, hxeB, hueB, _, _⟩ := witness_phi_blocks_bounded
  let term (k : Fin 2) (vx vu : Fin 2 → ℝ) (j : Fin (k.1 + 1)) : ℝ :=
    rowL1Norm ((vx ᵥ* blkGet witnessPhi.Φxw k.castSucc ⟨j.1, by omega⟩ +
        vu ᵥ* blkGet witnessPhi.Φuw k ⟨j.1, by omega⟩) ᵥ*
      (if hj0 : j.1 = 0 then witnessΞ else witnessSigma (witnessTau ⟨j.1 - 1, by omega⟩)
        (witnessZ ⟨j.1 - 1, by omega⟩) (witnessV ⟨j.1 - 1, by omega⟩) • 1)) +
    rowL1Norm ((vx ᵥ* blkGet witnessPhi.Φxe k.castSucc ⟨j.1, by omega⟩ +
        vu ᵥ* blkGet witnessPhi.Φue k ⟨j.1, by omega⟩) ᵥ*
      witnessUps (witnessZ ⟨j.1, by omega⟩) (witnessTau ⟨j.1, by omega⟩))
  have hSumLe : ∀ (k : Fin 2) (vx vu : Fin 2 → ℝ),
      |vx 0| + |vx 1| + |vu 0| + |vu 1| ≤ 1 → (∑ j : Fin (k.1 + 1), term k vx vu j) ≤ 1 / 2 := by
    intro k vx vu hv
    have hTerm : ∀ j : Fin (k.1 + 1), term k vx vu j ≤ 1 / 4 := fun j ↦ by
      obtain ⟨cxw, hcxw, hbxw⟩ := hxwB k ⟨j.1, by omega⟩
      obtain ⟨cuw, hcuw, hbuw⟩ := huwB k ⟨j.1, by omega⟩
      obtain ⟨cxe, hcxe, hbxe⟩ := hxeB k ⟨j.1, by omega⟩
      obtain ⟨cue, hcue, hbue⟩ := hueB k ⟨j.1, by omega⟩
      dsimp only [term]; rw [hbxw, hbuw, hbxe, hbue]
      rw [show witnessUps (witnessZ ⟨j.1, by omega⟩) (witnessTau ⟨j.1, by omega⟩) = sc2 (1 / 8)
        from congrArg sc2 (by dsimp only [witnessEnv, witnessZ]; norm_num)]
      have h2 := rowL1Norm_sc2_le (s := 1 / 8) (by norm_num) (vecMul_sc2_l1_le hv hcxe hcue)
      split_ifs with hj0
      · dsimp only [witnessΞ]
        linarith [rowL1Norm_sc2_le (s := 1 / 10) (by norm_num) (vecMul_sc2_l1_le hv hcxw hcuw)]
      · have hs : witnessSigma (witnessTau ⟨j.1 - 1, by omega⟩) (witnessZ ⟨j.1 - 1, by omega⟩)
            (witnessV ⟨j.1 - 1, by omega⟩) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = sc2 (3 / 40) :=
          congrArg sc2 (by dsimp only [witnessSigma, witnessTau, witnessZ, witnessV]; norm_num)
        rw [hs]
        linarith [rowL1Norm_sc2_le (s := 3 / 40) (by norm_num) (vecMul_sc2_l1_le hv hcxw hcuw)]
    have h := Finset.sum_le_sum (s := Finset.univ) fun (j : Fin (k.1 + 1)) _ ↦ hTerm j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have hk : ((k.1 + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.succ_le_of_lt k.2
    linarith
  refine ⟨?_, ?_⟩
  · intro idx k; rcases idx with a₀ | b₀
    · dsimp only [Sum.elim]; have hsum := hSumLe k (Pi.single a₀ 1) 0 (by fin_cases a₀ <;> simp)
      dsimp only [term] at hsum
      simp only [row_eq_vecMul_single, Matrix.zero_vecMul, add_zero] at hsum ⊢; exact hsum
    · dsimp only [Sum.elim]; have hsum := hSumLe k 0 (Pi.single b₀ 1) (by fin_cases b₀ <;> simp)
      dsimp only [term] at hsum
      simp only [row_eq_vecMul_single, Matrix.zero_vecMul, zero_add] at hsum ⊢; exact hsum
  · intro i k
    have hi : |witnessSafeSet.cx i 0| + |witnessSafeSet.cx i 1| +
        |witnessSafeSet.cu i 0| + |witnessSafeSet.cu i 1| ≤ 1 ∧ witnessSafeSet.b i = -2 := by
      rcases i with (a | a) | (a | a) <;> fin_cases a <;> simp [witnessSafeSet, boxSafeSet]
    have hsum := hSumLe k (witnessSafeSet.cx i) (witnessSafeSet.cu i) hi.1
    dsimp only [term] at hsum
    simp only [witnessZ, witnessV, mul_zero, Finset.sum_const_zero, add_zero, hi.2]; linarith

private lemma isTwiceContDiffDynamics_witnessNL : IsTwiceContDiffDynamics witnessNL := by
  rw [isTwiceContDiffDynamics_iff, contDiff_pi]
  intro i
  have hx : ∀ j : Fin 2, ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 j) := fun j ↦
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) j).comp contDiff_fst
  have hu : ∀ j : Fin 2, ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2 j) := fun j ↦
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) j).comp contDiff_snd
  fin_cases i
  · change ContDiff ℝ 2 fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      p.1 0 + p.2 0 + (1 / 10 : ℝ) * (p.1 0) ^ 2
    exact ((hx 0).add (hu 0)).add (contDiff_const.mul ((hx 0).pow 2))
  · change ContDiff ℝ 2 fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 1 + p.2 1
    exact (hx 1).add (hu 1)

/-- Joint non-vacuity witness for nonlinear output-feedback SLS synthesis
(`eq:nonlinear_of_sls`, L698–728) with $C^2$ dynamics (Assumption 2) and nonzero recovered
feedback gain $\mathbf{K} \neq 0$. -/
theorem exists_nontrivial_nonlinear_sls_feasible :
    ∃ (nl : NonlinearControlSystem (Fin 2) (Fin 2) (Fin 2))
      (sys : LTVSystemData 2 (Fin 2) (Fin 2) (Fin 2))
      (S : PolytopicSafeSet (Fin 2) (Fin 2) ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)))
      (Ξ : Matrix (Fin 2) (Fin 2) ℝ) (σ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ)
      (Υ : (Fin 2 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (z : Fin 3 → Fin 2 → ℝ) (v : Fin 2 → Fin 2 → ℝ) (τ : Fin 2 → ℝ)
      (Φ : SLSResponse 2 (Fin 2) (Fin 2) (Fin 2))
      (w0 : Fin 2 → ℝ) (w : Fin 2 → Fin 2 → ℝ) (e : Fin 2 → Fin 2 → ℝ),
      nl.f (fun _ ↦ 2) 0 0 ≠ 2 * nl.f (fun _ ↦ 1) 0 0 ∧
      nl.Fr (fun _ ↦ 1) 0 0 ≠ nl.Fr 0 0 0 ∧
      IsTwiceContDiffDynamics nl ∧
      (∀ k : Fin 2, HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ nl.f p.1 p.2)
        ((Matrix.toLin' (sys.A k)).toContinuousLinearMap.comp
            (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)) +
          (Matrix.toLin' (sys.B k)).toContinuousLinearMap.comp
            (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)))
        (z k.castSucc, v k)) ∧
      (∀ k : Fin 2, sys.F k = Υ (z k.castSucc) (τ k)) ∧
      (∀ k : Fin 2, 0 < τ k) ∧ recoverControllerGain Φ ≠ 0 ∧
      IsNonlinearSLSFeasible nl sys S Ξ σ Υ z v τ Φ ∧
      LinearizationErrorBound nl sys.A sys.B σ z v τ ∧
      PerceptionErrorBound nl Υ z τ ∧ CalibratedNoise 2 (Fin 2) (Fin 2) w0 w e := by
  obtain ⟨hCausal, hSLP⟩ := scp_subproblem_doubleRiccati_feasible witnessNL witnessJacX witnessJacU
    witnessΞ witnessSigma witnessUps witnessZ witnessV witnessTau (sc2 1) (sc2 1) (sc2 1)
  obtain ⟨hTube, hSafe⟩ := witness_tube_and_safe
  have hNom : IsNominalTrajectory witnessNL witnessZ witnessV := by
    intro k; ext i; fin_cases k <;> fin_cases i <;> simp [witnessNL, witnessZ, witnessV]
  have hJac : ∀ k : Fin 2, HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ witnessNL.f p.1 p.2)
      ((Matrix.toLin' (witnessSys.A k)).toContinuousLinearMap.comp
          (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)) +
        (Matrix.toLin' (witnessSys.B k)).toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)))
      (witnessZ k.castSucc, witnessV k) := fun k ↦ by
    have hL : (Matrix.toLin' (witnessSys.A k)).toContinuousLinearMap.comp
          (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)) +
        (Matrix.toLin' (witnessSys.B k)).toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)) =
        ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) +
          ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) := by
      rw [witnessSys_A, witnessSys_B, sc2_one]
      ext q <;> simp [Matrix.toLin'_one]
    rw [hL, hasFDerivAt_pi']
    intro i
    have hx : ∀ j : Fin 2, HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 j)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).comp
          (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)))
        (witnessZ k.castSucc, witnessV k) := fun j ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).hasFDerivAt.comp
        (witnessZ k.castSucc, witnessV k) hasFDerivAt_fst
    have hu : ∀ j : Fin 2, HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2 j)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).comp
          (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)))
        (witnessZ k.castSucc, witnessV k) := fun j ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).hasFDerivAt.comp
        (witnessZ k.castSucc, witnessV k) hasFDerivAt_snd
    fin_cases i
    · have h0 := ((hx 0).add (hu 0)).add (((hx 0).pow 2).const_mul (1 / 10 : ℝ))
      exact h0.congr_fderiv (ContinuousLinearMap.ext fun q ↦ by dsimp; simp [witnessZ])
    · exact ((hx 1).add (hu 1)).congr_fderiv (ContinuousLinearMap.ext fun q ↦ by dsimp; simp)
  have hFeas : IsNonlinearSLSFeasible witnessNL witnessSys witnessSafeSet
      witnessΞ witnessSigma witnessUps witnessZ witnessV witnessTau witnessPhi :=
    (isNonlinearSLSFeasible_iff witnessNL witnessSys witnessSafeSet
      witnessΞ witnessSigma witnessUps witnessZ witnessV witnessTau witnessPhi).mpr
      ⟨hNom, fun _ ↦ linearizedLTVSystem_C _ _ _ _ _ _ _ _ _ _, hCausal, hSLP, hSafe, hTube⟩
  refine ⟨witnessNL, witnessSys, witnessSafeSet, witnessΞ, witnessSigma, witnessUps,
    witnessZ, witnessV, witnessTau, witnessPhi,
    (fun _ ↦ 1 / 2), (fun _ _ ↦ 1 / 2), (fun _ _ ↦ 1 / 2),
    by simp [witnessNL]; norm_num, by simp [witnessNL, sc2],
    isTwiceContDiffDynamics_witnessNL, hJac, fun _ ↦ rfl,
    fun _ ↦ by dsimp only [witnessTau]; norm_num, witness_gain_ne_zero, hFeas,
    witness_lin_bound, witness_perc_bound,
    ⟨fun _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num⟩⟩

end JointNonVacuityWitness

end

end Papers.arxiv_2604_24894
