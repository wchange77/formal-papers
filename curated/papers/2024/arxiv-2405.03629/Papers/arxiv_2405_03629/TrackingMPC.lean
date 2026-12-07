module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Badalamenti, Sampath Kumar
   Mulagaleti, Alberto Bemporad, Boris Houska, Mario Eduardo Villanueva,
   "Configuration-Constrained Tube MPC for Tracking", arXiv:2405.03629,
   https://arxiv.org/abs/2405.03629, DOI: https://doi.org/10.1109/LCSYS.2024.3408750. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Filippo Badalamenti, Sampath Kumar Mulagaleti,
Alberto Bemporad, Boris Houska, Mario Eduardo Villanueva, "Configuration-Constrained Tube MPC for
Tracking", arXiv:2405.03629 (v1), https://arxiv.org/abs/2405.03629, DOI:
10.1109/LCSYS.2024.3408750. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2405_03629.OptimalRCI

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Reference-Tracking Configuration-Constrained Tube MPC and Terminal Ingredients

Formalization of Sections 3.1 ("Reference-tracking CCTMPC") and 3.2 ("Terminal ingredients design")
of Filippo Badalamenti, Sampath Kumar Mulagaleti, Alberto Bemporad, Boris Houska, and Mario Eduardo
Villanueva, *Configuration-Constrained Tube MPC for Tracking* (`arXiv:2405.03629v1`):

1. **Coercivity of positive definite quadratic norms and reference-tracking stage cost**:
   - Uniform norm-square lower bound `exists_pos_mul_norm_sq_le_quadNormSq`
     ($c \|z\|^2 \le \|z\|_Q^2$ for $Q \succ 0$) on finite-dimensional real vector spaces.
   - Reference-tracking stage cost `trackingStageCost`
     ($s(y - y_{\mathrm{s}}, u - u_{\mathrm{s}}) :=
     \|(y - y_{\mathrm{s}}, u - u_{\mathrm{s}})\|_Q^2$), nonnegativity, continuity, strict
     positivity off $(y_{\mathrm{s}}, u_{\mathrm{s}})$, and homogeneous scaling under convex
     combinations toward $(y_{\mathrm{s}}, u_{\mathrm{s}})$.
2. **Reference-tracking CCTMPC problem**:
   - Feasibility predicate `IsFeasibleTrackingCCTMPC` and objective function `trackingCCTMPCObj`.
3. **Cost-to-travel function and reformulated problem**:
   - Feasible control slice `costToTravelControlSet`, closedness `isClosed_costToTravelControlSet`,
     feasibility predicate `IsFeasibleCostToTravel`, real-valued optimal cost-to-travel
     `costToTravel` ($\mathrm{V}(y, y^+, y_{\mathrm{s}}, u_{\mathrm{s}})$), extended
     cost-to-travel `costToTravelEReal` (taking the value $\top$ when infeasible), multi-step
     horizon cost-to-travel `horizonCostToTravel` ($\mathcal{V}_N$), and problem
     `\label{eq:CCTMPC_CTT}` (`IsFeasibleCostToTravelCCTMPC`, `costToTravelCCTMPCObj`).
4. **Contractive terminal cost, implicit terminal set, and Theorem 1**:
   - Convex contraction target `contractTarget` ($\gamma y + (1 - \gamma) y_{\mathrm{s}}$),
     feasible terminal control slice `terminalControlSet`, implicit terminal set
     `implicitTerminalSet` ($\mathbb{T}(y_{\mathrm{s}}, u_{\mathrm{s}})$), real-valued and extended
     terminal costs `terminalCost` and `terminalCostEReal` ($\mathrm{M}(y, y_{\mathrm{s}},
     u_{\mathrm{s}})$), minimizer attainment `exists_isTerminalCostMinimizer_of_isClosed`, positive
     definiteness at $y = y_{\mathrm{s}}$, contraction invariance of $\mathbb{S}$ and
     $\mathbb{T}(y_{\mathrm{s}}, u_{\mathrm{s}})$, quadratic contraction bound
     `\label{eq:lhs_P1}`, one-step cost-to-travel
     bound `\label{eq:lhs_P2}`, and the Lyapunov descent theorem `main_stability_result`.

## Main declarations

- `Papers.arxiv_2405_03629.exists_pos_mul_norm_sq_le_quadNormSq`,
  `Papers.arxiv_2405_03629.trackingStageCost`,
  `Papers.arxiv_2405_03629.continuous_trackingStageCost`,
  `Papers.arxiv_2405_03629.trackingStageCost_eq_zero_iff`,
  `Papers.arxiv_2405_03629.trackingStageCost_pos_of_ne_left`,
  `Papers.arxiv_2405_03629.IsFeasibleTrackingCCTMPC`,
  `Papers.arxiv_2405_03629.trackingCCTMPCObj`.
- `Papers.arxiv_2405_03629.costToTravelControlSet`,
  `Papers.arxiv_2405_03629.isClosed_costToTravelControlSet`,
  `Papers.arxiv_2405_03629.IsFeasibleCostToTravel`,
  `Papers.arxiv_2405_03629.costToTravel`,
  `Papers.arxiv_2405_03629.costToTravelEReal`,
  `Papers.arxiv_2405_03629.costToTravel_pos_of_ne`,
  `Papers.arxiv_2405_03629.horizonCostToTravel`,
  `Papers.arxiv_2405_03629.IsFeasibleCostToTravelCCTMPC`,
  `Papers.arxiv_2405_03629.costToTravelCCTMPCObj`.
- `Papers.arxiv_2405_03629.contractTarget`,
  `Papers.arxiv_2405_03629.terminalControlSet`,
  `Papers.arxiv_2405_03629.implicitTerminalSet`,
  `Papers.arxiv_2405_03629.terminalCost`,
  `Papers.arxiv_2405_03629.terminalCostEReal`,
  `Papers.arxiv_2405_03629.mem_implicitTerminalSet_iff_terminalCostEReal_lt_top`,
  `Papers.arxiv_2405_03629.exists_isTerminalCostMinimizer_of_isClosed`,
  `Papers.arxiv_2405_03629.terminalCost_eq_zero_iff`,
  `Papers.arxiv_2405_03629.terminalCost_pos_of_ne`,
  `Papers.arxiv_2405_03629.contractTarget_facet_ineq`,
  `Papers.arxiv_2405_03629.contractTarget_mem_transitionSet`,
  `Papers.arxiv_2405_03629.terminalCost_contractTarget_le`,
  `Papers.arxiv_2405_03629.terminalCost_add_costToTravel_contractTarget_le`,
  `Papers.arxiv_2405_03629.main_stability_result`.

## Source correspondence

In `cctmpc_t.tex`:
- `\label{eq:CCTMPC_new}`: `trackingStageCost`, `IsFeasibleTrackingCCTMPC`, `trackingCCTMPCObj`.
- `\label{eq:cost_to_travel}`: `costToTravelControlSet`, `isClosed_costToTravelControlSet`,
  `IsFeasibleCostToTravel`, `costToTravel`, `costToTravelEReal`,
  `costToTravel_le_of_mem_transitionSet`, `costToTravel_pos_of_ne`.
- `\label{eq:CCTMPC_CTT}`: `horizonCostToTravel`, `IsFeasibleCostToTravelCCTMPC`,
  `costToTravelCCTMPCObj`.
- `\label{eq:terminal_problem}`: `contractTarget`, `terminalControlSet`, `implicitTerminalSet`,
  `terminalCost`, `terminalCostEReal`, `mem_implicitTerminalSet_iff_terminalCostEReal_lt_top`,
  `IsTerminalCostMinimizer`, `exists_isTerminalCostMinimizer_of_isClosed`.
- `\label{thm:main_stability_result}`, `\label{eq:yp_good}`:
  `terminalCost_eq_zero_iff`, `terminalCost_pos_of_ne`,
  `terminalCost_eq_of_isTerminalCostMinimizer`,
  `costToTravel_contractTarget_le_of_mem_terminalControlSet`, `contractTarget_facet_ineq`,
  `contractTarget_mem_transitionSet`, `terminalCost_contractTarget_le_of_mem_terminalControlSet`,
  `terminalCost_contractTarget_le`, `terminalCost_add_costToTravel_contractTarget_le`,
  `main_stability_result`.

## Formalization Notes

None in Sections 3.1–3.2.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2405_03629

/-! ## Coercivity of Positive Definite Quadratic Forms and Tracking Stage Cost -/

section TrackingStageCost

variable {n m v n_u : Type*}

/-- Every positive definite matrix $Q$ on a finite index type `n` is coercive with respect to the
sup-norm: there exists $c > 0$ such that $c \|z\|^2 \le \|z\|_Q^2$ for all
$z : n \to \mathbb{R}$. -/
theorem exists_pos_mul_norm_sq_le_quadNormSq [Fintype n]
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    ∃ c > 0, ∀ z : n → ℝ, c * ‖z‖ ^ 2 ≤ quadNormSq Q z := by
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · refine ⟨1, zero_lt_one, fun z ↦ ?_⟩
    have hz : z = 0 := Subsingleton.elim z 0
    simp [hz]
  · obtain ⟨i₀⟩ := hNonempty
    have hz₁_ne : (fun _ : n ↦ (1 : ℝ)) ≠ 0 := fun h ↦
      one_ne_zero (congr_fun h i₀)
    have hSphere_ne : (Metric.sphere (0 : n → ℝ) 1).Nonempty := by
      refine ⟨‖(fun _ : n ↦ (1 : ℝ))‖⁻¹ • (fun _ : n ↦ (1 : ℝ)), ?_⟩
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz₁_ne)]
    have hComp : IsCompact (Metric.sphere (0 : n → ℝ) 1) := isCompact_sphere 0 1
    have hCont : Continuous (quadNormSq Q) := continuous_quadNormSq Q
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hComp.exists_isMinOn hSphere_ne hCont.continuousOn
    have hz₀_norm : ‖z₀‖ = 1 := by simpa using hz₀_mem
    have hz₀_ne : z₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hz₀_norm
      exact zero_ne_one hz₀_norm
    refine ⟨quadNormSq Q z₀, quadNormSq_pos_of_ne_zero hQ hz₀_ne, fun z ↦ ?_⟩
    by_cases hz : z = 0
    · simp [hz]
    · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hunit_mem : (‖z‖⁻¹ • z) ∈ Metric.sphere (0 : n → ℝ) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
      have hle : quadNormSq Q z₀ ≤ quadNormSq Q (‖z‖⁻¹ • z) := hz₀_min hunit_mem
      rw [quadNormSq_smul, inv_pow] at hle
      exact (le_div_iff₀ (sq_pos_of_pos hnorm_pos)).mp (by simpa [div_eq_inv_mul] using hle)

variable [Fintype m] [Fintype v] [Fintype n_u]

/-- Quadratic reference-tracking stage cost
$s_Q(y, u, y_{\mathrm{s}}, u_{\mathrm{s}}) := \|(y - y_{\mathrm{s}}, u - u_{\mathrm{s}})\|_Q^2$. -/
def trackingStageCost
    (Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ)
    (y : m → ℝ) (u : v × n_u → ℝ)
    (y_s : m → ℝ) (u_s : v × n_u → ℝ) : ℝ :=
  quadNormSq Q (pairVec (y - y_s) (u - u_s))

/-- Definitional expansion of `trackingStageCost`. -/
theorem trackingStageCost_def
    (Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ)
    (y : m → ℝ) (u : v × n_u → ℝ)
    (y_s : m → ℝ) (u_s : v × n_u → ℝ) :
    trackingStageCost Q y u y_s u_s = quadNormSq Q (pairVec (y - y_s) (u - u_s)) := by
  unfold trackingStageCost; rfl

@[simp, grind =]
lemma trackingStageCost_apply
    (Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ)
    (y : m → ℝ) (u : v × n_u → ℝ)
    (y_s : m → ℝ) (u_s : v × n_u → ℝ) :
    trackingStageCost Q y u y_s u_s = quadNormSq Q (pairVec (y - y_s) (u - u_s)) := by
  unfold trackingStageCost; rfl

lemma trackingStageCost_self
    (Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ)
    (y_s : m → ℝ) (u_s : v × n_u → ℝ) :
    trackingStageCost Q y_s u_s y_s u_s = 0 := by
  simp

/-- Continuity of `u ↦ trackingStageCost Q y u y_s u_s` for fixed `y, y_s, u_s`. -/
theorem continuous_trackingStageCost
    (Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ)
    (y y_s : m → ℝ) (u_s : v × n_u → ℝ) :
    Continuous (fun u : v × n_u → ℝ ↦ trackingStageCost Q y u y_s u_s) := by
  have hfn : (fun u : v × n_u → ℝ ↦ trackingStageCost Q y u y_s u_s) =
      fun u ↦ quadNormSq Q (pairVec (y - y_s) (u - u_s)) :=
    funext fun u ↦ trackingStageCost_def Q y u y_s u_s
  rw [hfn]
  refine (continuous_quadNormSq Q).comp ?_
  rw [continuous_pi_iff]
  rintro (i | j)
  · simp only [pairVec_inl]
    exact continuous_const
  · simp only [pairVec_inr, Pi.sub_apply]
    exact (continuous_apply j).sub continuous_const

/-- When $Q$ is positive semidefinite, `trackingStageCost Q y u y_s u_s` is nonnegative. -/
theorem trackingStageCost_nonneg
    {Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ} (hQ : Q.PosSemidef)
    (y : m → ℝ) (u : v × n_u → ℝ)
    (y_s : m → ℝ) (u_s : v × n_u → ℝ) :
    0 ≤ trackingStageCost Q y u y_s u_s :=
  quadNormSq_nonneg hQ _

/-- When $Q$ is positive definite, `trackingStageCost Q y u y_s u_s = 0` if and only if
$y = y_{\mathrm{s}}$ and $u = u_{\mathrm{s}}$. -/
theorem trackingStageCost_eq_zero_iff
    {Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ} (hQ : Q.PosDef)
    (y : m → ℝ) (u : v × n_u → ℝ)
    (y_s : m → ℝ) (u_s : v × n_u → ℝ) :
    trackingStageCost Q y u y_s u_s = 0 ↔ y = y_s ∧ u = u_s := by
  rw [trackingStageCost_def, quadNormSq_eq_zero_iff hQ, pairVec_eq_zero_iff,
    sub_eq_zero, sub_eq_zero]

/-- Uniform norm-square lower bound on `trackingStageCost` when $Q$ is positive definite:
there exists $c > 0$ such that
$c \|y - y_{\mathrm{s}}\|^2 \le s_Q(y, u, y_{\mathrm{s}}, u_{\mathrm{s}})$ and
$c \|u - u_{\mathrm{s}}\|^2 \le s_Q(y, u, y_{\mathrm{s}}, u_{\mathrm{s}})$. -/
theorem exists_pos_mul_norm_sq_le_trackingStageCost
    {Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ} (hQ : Q.PosDef) :
    ∃ c > 0, ∀ (y : m → ℝ) (u : v × n_u → ℝ) (y_s : m → ℝ) (u_s : v × n_u → ℝ),
      c * ‖y - y_s‖ ^ 2 ≤ trackingStageCost Q y u y_s u_s ∧
        c * ‖u - u_s‖ ^ 2 ≤ trackingStageCost Q y u y_s u_s := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_mul_norm_sq_le_quadNormSq hQ
  refine ⟨c, hc, fun y u y_s u_s ↦ ⟨?_, ?_⟩⟩
  · have hnorm : ‖y - y_s‖ ≤ ‖pairVec (y - y_s) (u - u_s)‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      simpa using norm_le_pi_norm (pairVec (y - y_s) (u - u_s)) (Sum.inl i)
    have hsq : ‖y - y_s‖ ^ 2 ≤ ‖pairVec (y - y_s) (u - u_s)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    exact (mul_le_mul_of_nonneg_left hsq hc.le).trans (hbound _)
  · have hnorm : ‖u - u_s‖ ≤ ‖pairVec (y - y_s) (u - u_s)‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro j
      simpa using norm_le_pi_norm (pairVec (y - y_s) (u - u_s)) (Sum.inr j)
    have hsq : ‖u - u_s‖ ^ 2 ≤ ‖pairVec (y - y_s) (u - u_s)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    exact (mul_le_mul_of_nonneg_left hsq hc.le).trans (hbound _)

/-- When $Q$ is positive definite and $y \ne y_{\mathrm{s}}$,
`trackingStageCost Q y u y_s u_s > 0` for every control vector $u$. -/
theorem trackingStageCost_pos_of_ne_left
    {Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ} (hQ : Q.PosDef)
    {y y_s : m → ℝ} (hy : y ≠ y_s) (u u_s : v × n_u → ℝ) :
    0 < trackingStageCost Q y u y_s u_s := by
  refine quadNormSq_pos_of_ne_zero hQ ?_
  rw [Ne, pairVec_eq_zero_iff, sub_eq_zero, not_and_or]
  exact Or.inl hy

/-- Convex contraction identity for `trackingStageCost`:
$s_P(\gamma y + (1 - \gamma) y_{\mathrm{s}}, \gamma u + (1 - \gamma) u_{\mathrm{s}},
y_{\mathrm{s}}, u_{\mathrm{s}}) = \gamma^2 s_P(y, u, y_{\mathrm{s}}, u_{\mathrm{s}})$. -/
theorem trackingStageCost_contract
    (P : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ) (γ : ℝ)
    (y : m → ℝ) (u : v × n_u → ℝ)
    (y_s : m → ℝ) (u_s : v × n_u → ℝ) :
    trackingStageCost P (γ • y + (1 - γ) • y_s) (γ • u + (1 - γ) • u_s) y_s u_s =
      γ ^ 2 * trackingStageCost P y u y_s u_s := by
  have hy : (γ • y + (1 - γ) • y_s) - y_s = γ • (y - y_s) := by
    ext i; simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
  have hu : (γ • u + (1 - γ) • u_s) - u_s = γ • (u - u_s) := by
    ext j; simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
  rw [trackingStageCost_def, hy, hu, pairVec_smul, quadNormSq_smul, trackingStageCost_def]

end TrackingStageCost

/-! ## Section 3.1: Reference-Tracking CCTMPC Formulation -/

section ReferenceTrackingCCTMPC

variable {p v e m n_x n_u n_z : Type*}
variable [Fintype m] [Fintype n_x] [Fintype n_u] [Fintype v]

/-- Feasibility predicate for the reference-tracking CCTMPC problem with terminal set family
$\mathbb{T}(y_{\mathrm{s}}, u_{\mathrm{s}})$:
$F x \le y_0$, $(y_{\mathrm{s}}, u_{\mathrm{s}}, y_{\mathrm{s}}) \in \mathbb{S}$,
$y_N \in \mathbb{T}(y_{\mathrm{s}}, u_{\mathrm{s}})$, and
$(y_k, u_k, y_{k+1}) \in \mathbb{S}$ for all $0 \le k < N$. -/
def IsFeasibleTrackingCCTMPC
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (𝕋 : (m → ℝ) → (v × n_u → ℝ) → Set (m → ℝ))
    (N : ℕ) (x : n_x → ℝ)
    (y : ℕ → m → ℝ) (u : ℕ → v × n_u → ℝ)
    (y_s : m → ℝ) (u_s : v × n_u → ℝ) : Prop :=
  F *ᵥ x ≤ y 0 ∧
    (y_s, u_s, y_s) ∈ transitionSet A B F E V U d 𝒳 𝒰 ∧
    y N ∈ 𝕋 y_s u_s ∧
    ∀ k < N, (y k, u k, y (k + 1)) ∈ transitionSet A B F E V U d 𝒳 𝒰

/-- Definitional expansion of `IsFeasibleTrackingCCTMPC`. -/
theorem isFeasibleTrackingCCTMPC_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (𝕋 : (m → ℝ) → (v × n_u → ℝ) → Set (m → ℝ))
    (N : ℕ) (x : n_x → ℝ)
    (y : ℕ → m → ℝ) (u : ℕ → v × n_u → ℝ)
    (y_s : m → ℝ) (u_s : v × n_u → ℝ) :
    IsFeasibleTrackingCCTMPC A B F E V U d 𝒳 𝒰 𝕋 N x y u y_s u_s =
      (F *ᵥ x ≤ y 0 ∧
        (y_s, u_s, y_s) ∈ transitionSet A B F E V U d 𝒳 𝒰 ∧
        y N ∈ 𝕋 y_s u_s ∧
        ∀ k < N, (y k, u k, y (k + 1)) ∈ transitionSet A B F E V U d 𝒳 𝒰) := by
  unfold IsFeasibleTrackingCCTMPC; rfl

@[simp, grind =]
lemma isFeasibleTrackingCCTMPC_iff
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {𝕋 : (m → ℝ) → (v × n_u → ℝ) → Set (m → ℝ)}
    {N : ℕ} {x : n_x → ℝ}
    {y : ℕ → m → ℝ} {u : ℕ → v × n_u → ℝ}
    {y_s : m → ℝ} {u_s : v × n_u → ℝ} :
    IsFeasibleTrackingCCTMPC A B F E V U d 𝒳 𝒰 𝕋 N x y u y_s u_s ↔
      F *ᵥ x ≤ y 0 ∧
        (y_s, u_s, y_s) ∈ transitionSet A B F E V U d 𝒳 𝒰 ∧
        y N ∈ 𝕋 y_s u_s ∧
        ∀ k < N, (y k, u k, y (k + 1)) ∈ transitionSet A B F E V U d 𝒳 𝒰 := Iff.rfl

/-- Objective function
$\ell(y_{\mathrm{s}}, u_{\mathrm{s}}, r) + \sum_{k=0}^{N-1} s_Q(y_k, u_k, y_{\mathrm{s}},
u_{\mathrm{s}}) + \mathrm{M}(y_N, y_{\mathrm{s}}, u_{\mathrm{s}})$
of the reference-tracking CCTMPC problem. -/
def trackingCCTMPCObj
    (ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ)
    (Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ)
    (M_term : (m → ℝ) → (m → ℝ) → (v × n_u → ℝ) → ℝ)
    (N : ℕ) (r : n_z → ℝ)
    (y : ℕ → m → ℝ) (u : ℕ → v × n_u → ℝ)
    (y_s : m → ℝ) (u_s : v × n_u → ℝ) : ℝ :=
  ℓ y_s u_s r +
    (∑ k ∈ Finset.range N, trackingStageCost Q (y k) (u k) y_s u_s) +
    M_term (y N) y_s u_s

/-- Definitional expansion of `trackingCCTMPCObj`. -/
theorem trackingCCTMPCObj_def
    (ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ)
    (Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ)
    (M_term : (m → ℝ) → (m → ℝ) → (v × n_u → ℝ) → ℝ)
    (N : ℕ) (r : n_z → ℝ)
    (y : ℕ → m → ℝ) (u : ℕ → v × n_u → ℝ)
    (y_s : m → ℝ) (u_s : v × n_u → ℝ) :
    trackingCCTMPCObj ℓ Q M_term N r y u y_s u_s =
      ℓ y_s u_s r +
        (∑ k ∈ Finset.range N, trackingStageCost Q (y k) (u k) y_s u_s) +
        M_term (y N) y_s u_s := by
  unfold trackingCCTMPCObj; rfl

end ReferenceTrackingCCTMPC

/-! ## Section 3.2: Cost-to-Travel, Contractive Terminal Cost, and Theorem 1 -/

section TerminalIngredients

variable {p v e m n_x n_u n_z : Type*}
variable [Fintype m] [Fintype n_x] [Fintype n_u] [Fintype v]

/-- Set of vertex control vectors $u \in \mathbb{R}^{v n_u}$ that transition the tube parameter
from $y$ to $y^+$ in $\mathbb{S}$. -/
def costToTravelControlSet
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (y y_next : m → ℝ) : Set (v × n_u → ℝ) :=
  {u | (y, u, y_next) ∈ transitionSet A B F E V U d 𝒳 𝒰}

/-- Definitional expansion of `costToTravelControlSet`. -/
theorem costToTravelControlSet_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (y y_next : m → ℝ) :
    costToTravelControlSet A B F E V U d 𝒳 𝒰 y y_next =
      {u | (y, u, y_next) ∈ transitionSet A B F E V U d 𝒳 𝒰} := by
  unfold costToTravelControlSet; rfl

@[simp, grind =]
lemma mem_costToTravelControlSet_iff
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {y y_next : m → ℝ} {u : v × n_u → ℝ} :
    u ∈ costToTravelControlSet A B F E V U d 𝒳 𝒰 y y_next ↔
      (y, u, y_next) ∈ transitionSet A B F E V U d 𝒳 𝒰 := Iff.rfl

private lemma continuous_mulVec {α β : Type*} [Fintype β] (M : Matrix α β ℝ) :
    Continuous (fun z : β → ℝ ↦ M *ᵥ z) := by
  rw [continuous_pi_iff]
  intro r
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

/-- For fixed $(y, y^+)$, the feasible control slice `costToTravelControlSet` is closed whenever
$\mathcal{U}$ is closed. -/
theorem isClosed_costToTravelControlSet
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) {𝒰 : Set (n_u → ℝ)} (h𝒰 : IsClosed 𝒰)
    (y y_next : m → ℝ) :
    IsClosed (costToTravelControlSet A B F E V U d 𝒳 𝒰 y y_next) := by
  have heq :
      costToTravelControlSet A B F E V U d 𝒳 𝒰 y y_next =
        {u : v × n_u → ℝ | E *ᵥ y ≤ 0} ∩
        (⋂ i : p, ⋂ j : v, ⋂ k : m,
          {u : v × n_u → ℝ |
            (F *ᵥ (A i *ᵥ (V j *ᵥ y) + B i *ᵥ (U j *ᵥ u)) + d) k ≤ y_next k}) ∩
        {u : v × n_u → ℝ | ∀ j : v, V j *ᵥ y ∈ 𝒳} ∩
        (⋂ j : v, (fun u : v × n_u → ℝ ↦ U j *ᵥ u) ⁻¹' 𝒰) := by
    ext u
    simp [costToTravelControlSet, mem_transitionSet_iff, Pi.le_def, Set.mem_iInter]
    tauto
  rw [heq]
  refine (((isClosed_const).inter ?_).inter isClosed_const).inter ?_
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun k ↦ ?_
    refine isClosed_le ?_ continuous_const
    have h1 : Continuous (fun u : v × n_u → ℝ ↦
        F *ᵥ (A i *ᵥ (V j *ᵥ y) + B i *ᵥ (U j *ᵥ u)) + d) :=
      ((continuous_mulVec F).comp
        (continuous_const.add ((continuous_mulVec (B i)).comp
          (continuous_mulVec (U j))))).add continuous_const
    exact (continuous_apply k).comp h1
  · exact isClosed_iInter fun j ↦ h𝒰.preimage (continuous_mulVec (U j))

/-- Feasibility predicate for the one-step cost-to-travel problem between $y$ and $y^+$. -/
def IsFeasibleCostToTravel
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (y y_next : m → ℝ) : Prop :=
  (costToTravelControlSet A B F E V U d 𝒳 𝒰 y y_next).Nonempty

/-- Definitional expansion of `IsFeasibleCostToTravel`. -/
theorem isFeasibleCostToTravel_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (y y_next : m → ℝ) :
    IsFeasibleCostToTravel A B F E V U d 𝒳 𝒰 y y_next =
      (costToTravelControlSet A B F E V U d 𝒳 𝒰 y y_next).Nonempty := by
  unfold IsFeasibleCostToTravel; rfl

@[simp, grind =]
lemma isFeasibleCostToTravel_iff
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {y y_next : m → ℝ} :
    IsFeasibleCostToTravel A B F E V U d 𝒳 𝒰 y y_next ↔
      ∃ u, (y, u, y_next) ∈ transitionSet A B F E V U d 𝒳 𝒰 := Iff.rfl

/-- Real-valued cost-to-travel function
$\mathrm{V}(y, y^+, y_{\mathrm{s}}, u_{\mathrm{s}}) :=
  \inf_{(y, u, y^+) \in \mathbb{S}} \|(y - y_{\mathrm{s}}, u - u_{\mathrm{s}})\|_Q^2$. -/
noncomputable def costToTravel
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ)
    (y y_next y_s : m → ℝ) (u_s : v × n_u → ℝ) : ℝ :=
  sInf ((fun u ↦ trackingStageCost Q y u y_s u_s) ''
    costToTravelControlSet A B F E V U d 𝒳 𝒰 y y_next)

/-- Definitional expansion of `costToTravel`. -/
theorem costToTravel_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ)
    (y y_next y_s : m → ℝ) (u_s : v × n_u → ℝ) :
    costToTravel A B F E V U d 𝒳 𝒰 Q y y_next y_s u_s =
      sInf ((fun u ↦ trackingStageCost Q y u y_s u_s) ''
        costToTravelControlSet A B F E V U d 𝒳 𝒰 y y_next) := by
  unfold costToTravel; rfl

/-- Extended cost-to-travel function in `EReal`, equal to `(costToTravel ... : EReal)` when
$(y, u, y^+) \in \mathbb{S}$ is feasible and $\top$ ($\infty$) when infeasible. -/
noncomputable def costToTravelEReal
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ)
    (y y_next y_s : m → ℝ) (u_s : v × n_u → ℝ) : EReal := by
  classical
  exact if IsFeasibleCostToTravel A B F E V U d 𝒳 𝒰 y y_next then
    (costToTravel A B F E V U d 𝒳 𝒰 Q y y_next y_s u_s : EReal)
  else
    ⊤

lemma costToTravelEReal_eq_coe_of_isFeasibleCostToTravel
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    (Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ)
    {y y_next : m → ℝ} (y_s : m → ℝ) (u_s : v × n_u → ℝ)
    (hfeas : IsFeasibleCostToTravel A B F E V U d 𝒳 𝒰 y y_next) :
    costToTravelEReal A B F E V U d 𝒳 𝒰 Q y y_next y_s u_s =
      (costToTravel A B F E V U d 𝒳 𝒰 Q y y_next y_s u_s : EReal) := by
  simp only [costToTravelEReal, hfeas, ↓reduceIte]

@[simp]
lemma costToTravelEReal_eq_top_iff
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    (Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ)
    (y y_next y_s : m → ℝ) (u_s : v × n_u → ℝ) :
    costToTravelEReal A B F E V U d 𝒳 𝒰 Q y y_next y_s u_s = ⊤ ↔
      ¬ IsFeasibleCostToTravel A B F E V U d 𝒳 𝒰 y y_next := by
  by_cases hfeas : IsFeasibleCostToTravel A B F E V U d 𝒳 𝒰 y y_next
  · simp only [costToTravelEReal, hfeas, ↓reduceIte, not_true_eq_false, EReal.coe_ne_top]
  · simp only [costToTravelEReal, hfeas, ↓reduceIte, not_false_eq_true]

/-- When $Q$ is positive semidefinite and $(y, u, y^+) \in \mathbb{S}$,
$\mathrm{V}(y, y^+, y_{\mathrm{s}}, u_{\mathrm{s}}) \le
\|(y - y_{\mathrm{s}}, u - u_{\mathrm{s}})\|_Q^2$. -/
theorem costToTravel_le_of_mem_transitionSet
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ} (hQ : Q.PosSemidef)
    {y y_next : m → ℝ} {u : v × n_u → ℝ}
    (htr : (y, u, y_next) ∈ transitionSet A B F E V U d 𝒳 𝒰)
    (y_s : m → ℝ) (u_s : v × n_u → ℝ) :
    costToTravel A B F E V U d 𝒳 𝒰 Q y y_next y_s u_s ≤
      trackingStageCost Q y u y_s u_s := by
  rw [costToTravel_def]
  refine csInf_le ⟨0, ?_⟩ ⟨u, htr, rfl⟩
  rintro _ ⟨u', _, rfl⟩
  exact trackingStageCost_nonneg hQ y u' y_s u_s

/-- When $Q$ is positive semidefinite, `costToTravel` is nonnegative. -/
theorem costToTravel_nonneg
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ} (hQ : Q.PosSemidef)
    (y y_next y_s : m → ℝ) (u_s : v × n_u → ℝ) :
    0 ≤ costToTravel A B F E V U d 𝒳 𝒰 Q y y_next y_s u_s := by
  rw [costToTravel_def]
  by_cases hne : (costToTravelControlSet A B F E V U d 𝒳 𝒰 y y_next).Nonempty
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨u, _, rfl⟩
    exact trackingStageCost_nonneg hQ y u y_s u_s
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- When $Q$ is positive definite, $(y, y^+)$ is feasible for the cost-to-travel problem, and
$y \ne y_{\mathrm{s}}$, we have $\mathrm{V}(y, y^+, y_{\mathrm{s}}, u_{\mathrm{s}}) > 0$. -/
theorem costToTravel_pos_of_ne
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ} (hQ : Q.PosDef)
    {y y_next y_s : m → ℝ} (u_s : v × n_u → ℝ)
    (hfeas : IsFeasibleCostToTravel A B F E V U d 𝒳 𝒰 y y_next)
    (hy : y ≠ y_s) :
    0 < costToTravel A B F E V U d 𝒳 𝒰 Q y y_next y_s u_s := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_mul_norm_sq_le_trackingStageCost hQ
  have hnorm_pos : 0 < ‖y - y_s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have hpos : 0 < c * ‖y - y_s‖ ^ 2 := mul_pos hc (sq_pos_of_pos hnorm_pos)
  rw [costToTravel_def]
  refine lt_of_lt_of_le hpos (le_csInf (hfeas.image _) ?_)
  rintro _ ⟨u, _, rfl⟩
  exact (hbound y u y_s u_s).1

/-- Multi-step cost-to-travel sum
$\mathcal{V}_N(\mathbf{y}, y_{\mathrm{s}}, u_{\mathrm{s}}) :=
  \sum_{k=0}^{N-1} \mathrm{V}(y_k, y_{k+1}, y_{\mathrm{s}}, u_{\mathrm{s}})$. -/
noncomputable def horizonCostToTravel
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ)
    (N : ℕ) (y : ℕ → m → ℝ) (y_s : m → ℝ) (u_s : v × n_u → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, costToTravel A B F E V U d 𝒳 𝒰 Q (y k) (y (k + 1)) y_s u_s

/-- Definitional expansion of `horizonCostToTravel`. -/
theorem horizonCostToTravel_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ)
    (N : ℕ) (y : ℕ → m → ℝ) (y_s : m → ℝ) (u_s : v × n_u → ℝ) :
    horizonCostToTravel A B F E V U d 𝒳 𝒰 Q N y y_s u_s =
      ∑ k ∈ Finset.range N, costToTravel A B F E V U d 𝒳 𝒰 Q (y k) (y (k + 1)) y_s u_s := by
  unfold horizonCostToTravel; rfl

/-! ### Contractive Terminal Cost and Implicit Terminal Set -/

/-- Convex contraction target $\gamma y + (1 - \gamma) y_{\mathrm{s}}$ towards the artificial
RCI parameter $y_{\mathrm{s}}$. -/
def contractTarget (γ : ℝ) (y y_s : m → ℝ) : m → ℝ :=
  γ • y + (1 - γ) • y_s

omit [Fintype m] in
/-- Definitional expansion of `contractTarget`. -/
theorem contractTarget_def (γ : ℝ) (y y_s : m → ℝ) :
    contractTarget γ y y_s = γ • y + (1 - γ) • y_s := by
  unfold contractTarget; rfl

omit [Fintype m] in
@[simp, grind =]
lemma contractTarget_apply (γ : ℝ) (y y_s : m → ℝ) (i : m) :
    contractTarget γ y y_s i = γ * y i + (1 - γ) * y_s i := by
  unfold contractTarget; rfl

omit [Fintype m] in
@[simp]
lemma contractTarget_self (γ : ℝ) (y_s : m → ℝ) :
    contractTarget γ y_s y_s = y_s := by
  ext i; simp; ring

omit [Fintype m] in
@[simp]
lemma contractTarget_sub_right (γ : ℝ) (y y_s : m → ℝ) :
    contractTarget γ y y_s - y_s = γ • (y - y_s) := by
  ext i; simp [Pi.sub_apply, Pi.smul_apply]; ring

/-- Set of vertex control vectors $u \in \mathbb{R}^{v n_u}$ satisfying the terminal contraction
constraint $(y, u, \gamma y + (1 - \gamma) y_{\mathrm{s}}) \in \mathbb{S}$. -/
def terminalControlSet
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (γ : ℝ) (y y_s : m → ℝ) : Set (v × n_u → ℝ) :=
  costToTravelControlSet A B F E V U d 𝒳 𝒰 y (contractTarget γ y y_s)

/-- Definitional expansion of `terminalControlSet`. -/
theorem terminalControlSet_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (γ : ℝ) (y y_s : m → ℝ) :
    terminalControlSet A B F E V U d 𝒳 𝒰 γ y y_s =
      {u | (y, u, contractTarget γ y y_s) ∈ transitionSet A B F E V U d 𝒳 𝒰} := by
  unfold terminalControlSet costToTravelControlSet; rfl

@[simp, grind =]
lemma mem_terminalControlSet_iff
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {γ : ℝ} {y y_s : m → ℝ} {u : v × n_u → ℝ} :
    u ∈ terminalControlSet A B F E V U d 𝒳 𝒰 γ y y_s ↔
      (y, u, contractTarget γ y y_s) ∈ transitionSet A B F E V U d 𝒳 𝒰 := Iff.rfl

/-- Implicit terminal set
$\mathbb{T}(y_{\mathrm{s}}, u_{\mathrm{s}}) := \{y \mid \mathrm{M}(y, y_{\mathrm{s}},
u_{\mathrm{s}}) < \infty\} = \{y \mid \exists u, (y, u, \gamma y + (1 - \gamma) y_{\mathrm{s}})
\in \mathbb{S}\}$, which depends only on $y_{\mathrm{s}}$. -/
def implicitTerminalSet
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (γ : ℝ) (y_s : m → ℝ) : Set (m → ℝ) :=
  {y | (terminalControlSet A B F E V U d 𝒳 𝒰 γ y y_s).Nonempty}

/-- Definitional expansion of `implicitTerminalSet`. -/
theorem implicitTerminalSet_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (γ : ℝ) (y_s : m → ℝ) :
    implicitTerminalSet A B F E V U d 𝒳 𝒰 γ y_s =
      {y | (terminalControlSet A B F E V U d 𝒳 𝒰 γ y y_s).Nonempty} := by
  unfold implicitTerminalSet; rfl

@[simp, grind =]
lemma mem_implicitTerminalSet_iff
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {γ : ℝ} {y y_s : m → ℝ} :
    y ∈ implicitTerminalSet A B F E V U d 𝒳 𝒰 γ y_s ↔
      ∃ u, (y, u, contractTarget γ y y_s) ∈ transitionSet A B F E V U d 𝒳 𝒰 := Iff.rfl

/-- Real-valued contractive terminal cost
$\mathrm{M}(y, y_{\mathrm{s}}, u_{\mathrm{s}}) :=
  \inf_{(y, u, \gamma y + (1 - \gamma) y_{\mathrm{s}}) \in \mathbb{S}}
    \|(y - y_{\mathrm{s}}, u - u_{\mathrm{s}})\|_P^2$. -/
noncomputable def terminalCost
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (P : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ) (γ : ℝ)
    (y y_s : m → ℝ) (u_s : v × n_u → ℝ) : ℝ :=
  sInf ((fun u ↦ trackingStageCost P y u y_s u_s) ''
    terminalControlSet A B F E V U d 𝒳 𝒰 γ y y_s)

/-- Definitional expansion of `terminalCost`. -/
theorem terminalCost_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (P : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ) (γ : ℝ)
    (y y_s : m → ℝ) (u_s : v × n_u → ℝ) :
    terminalCost A B F E V U d 𝒳 𝒰 P γ y y_s u_s =
      sInf ((fun u ↦ trackingStageCost P y u y_s u_s) ''
        terminalControlSet A B F E V U d 𝒳 𝒰 γ y y_s) := by
  unfold terminalCost; rfl

/-- `terminalCost` coincides with `costToTravel` evaluated at $y^+ = \gamma y + (1 - \gamma)
y_{\mathrm{s}}$ with weight matrix $P$. -/
theorem terminalCost_eq_costToTravel_contractTarget
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (P : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ) (γ : ℝ)
    (y y_s : m → ℝ) (u_s : v × n_u → ℝ) :
    terminalCost A B F E V U d 𝒳 𝒰 P γ y y_s u_s =
      costToTravel A B F E V U d 𝒳 𝒰 P y (contractTarget γ y y_s) y_s u_s := by
  unfold terminalCost costToTravel terminalControlSet; rfl

/-- Extended contractive terminal cost in `EReal`, equal to `(terminalCost ... : EReal)` on
$\mathbb{T}(y_{\mathrm{s}}, u_{\mathrm{s}})$ and $\top$ ($\infty$) outside
$\mathbb{T}(y_{\mathrm{s}}, u_{\mathrm{s}})$. -/
noncomputable def terminalCostEReal
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (P : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ) (γ : ℝ)
    (y y_s : m → ℝ) (u_s : v × n_u → ℝ) : EReal := by
  classical
  exact if y ∈ implicitTerminalSet A B F E V U d 𝒳 𝒰 γ y_s then
    (terminalCost A B F E V U d 𝒳 𝒰 P γ y y_s u_s : EReal)
  else
    ⊤

lemma terminalCostEReal_eq_coe_of_mem_implicitTerminalSet
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    (P : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ) {γ : ℝ}
    {y y_s : m → ℝ} (u_s : v × n_u → ℝ)
    (hy : y ∈ implicitTerminalSet A B F E V U d 𝒳 𝒰 γ y_s) :
    terminalCostEReal A B F E V U d 𝒳 𝒰 P γ y y_s u_s =
      (terminalCost A B F E V U d 𝒳 𝒰 P γ y y_s u_s : EReal) := by
  simp only [terminalCostEReal, hy, ↓reduceIte]

@[simp]
lemma terminalCostEReal_eq_top_iff
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    (P : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ) (γ : ℝ)
    (y y_s : m → ℝ) (u_s : v × n_u → ℝ) :
    terminalCostEReal A B F E V U d 𝒳 𝒰 P γ y y_s u_s = ⊤ ↔
      y ∉ implicitTerminalSet A B F E V U d 𝒳 𝒰 γ y_s := by
  by_cases hy : y ∈ implicitTerminalSet A B F E V U d 𝒳 𝒰 γ y_s
  · simp only [terminalCostEReal, hy, ↓reduceIte, not_true_eq_false, EReal.coe_ne_top]
  · simp only [terminalCostEReal, hy, ↓reduceIte, not_false_eq_true]

/-- Exact characterization $\mathbb{T}(y_{\mathrm{s}}, u_{\mathrm{s}}) =
\{y \mid \mathrm{M}(y, y_{\mathrm{s}}, u_{\mathrm{s}}) < \infty\}$ of the implicit terminal set. -/
theorem mem_implicitTerminalSet_iff_terminalCostEReal_lt_top
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (P : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ) (γ : ℝ)
    (y y_s : m → ℝ) (u_s : v × n_u → ℝ) :
    y ∈ implicitTerminalSet A B F E V U d 𝒳 𝒰 γ y_s ↔
      terminalCostEReal A B F E V U d 𝒳 𝒰 P γ y y_s u_s < ⊤ := by
  by_cases hy : y ∈ implicitTerminalSet A B F E V U d 𝒳 𝒰 γ y_s <;>
    simp [terminalCostEReal, hy, EReal.coe_lt_top]

/-- When $(y, u, \gamma y + (1 - \gamma) y_{\mathrm{s}}) \in \mathbb{S}$ and $P$ is positive
semidefinite, $\mathrm{M}(y, y_{\mathrm{s}}, u_{\mathrm{s}}) \le
\|(y - y_{\mathrm{s}}, u - u_{\mathrm{s}})\|_P^2$. -/
theorem terminalCost_le_of_mem_terminalControlSet
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {P : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ} (hP : P.PosSemidef)
    {γ : ℝ} {y y_s : m → ℝ} {u : v × n_u → ℝ}
    (hu : u ∈ terminalControlSet A B F E V U d 𝒳 𝒰 γ y y_s)
    (u_s : v × n_u → ℝ) :
    terminalCost A B F E V U d 𝒳 𝒰 P γ y y_s u_s ≤ trackingStageCost P y u y_s u_s :=
  costToTravel_le_of_mem_transitionSet hP hu y_s u_s

/-- When $P$ is positive semidefinite, `terminalCost` is nonnegative. -/
theorem terminalCost_nonneg
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {P : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ} (hP : P.PosSemidef)
    (γ : ℝ) (y y_s : m → ℝ) (u_s : v × n_u → ℝ) :
    0 ≤ terminalCost A B F E V U d 𝒳 𝒰 P γ y y_s u_s :=
  costToTravel_nonneg hP y (contractTarget γ y y_s) y_s u_s

/-- Any RCI parameter pair $(y_{\mathrm{s}}, u_{\mathrm{s}}, y_{\mathrm{s}}) \in \mathbb{S}$
satisfies $y_{\mathrm{s}} \in \mathbb{T}(y_{\mathrm{s}}, u_{\mathrm{s}})$. -/
theorem mem_implicitTerminalSet_self
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    (γ : ℝ) {y_s : m → ℝ} {u_s : v × n_u → ℝ}
    (hs : (y_s, u_s, y_s) ∈ transitionSet A B F E V U d 𝒳 𝒰) :
    y_s ∈ implicitTerminalSet A B F E V U d 𝒳 𝒰 γ y_s :=
  ⟨u_s, by simpa [contractTarget_self] using hs⟩

/-- When $P$ is positive semidefinite and $(y_{\mathrm{s}}, u_{\mathrm{s}}, y_{\mathrm{s}}) \in
\mathbb{S}$, $\mathrm{M}(y_{\mathrm{s}}, y_{\mathrm{s}}, u_{\mathrm{s}}) = 0$. -/
theorem terminalCost_self_eq_zero
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {P : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ} (hP : P.PosSemidef)
    (γ : ℝ) {y_s : m → ℝ} {u_s : v × n_u → ℝ}
    (hs : (y_s, u_s, y_s) ∈ transitionSet A B F E V U d 𝒳 𝒰) :
    terminalCost A B F E V U d 𝒳 𝒰 P γ y_s y_s u_s = 0 := by
  refine le_antisymm ?_ (terminalCost_nonneg hP γ y_s y_s u_s)
  have hu_s : u_s ∈ terminalControlSet A B F E V U d 𝒳 𝒰 γ y_s y_s := by
    simpa [contractTarget_self] using hs
  exact (terminalCost_le_of_mem_terminalControlSet hP hu_s u_s).trans (by simp)

/-- When $P$ is positive definite, $y \in \mathbb{T}(y_{\mathrm{s}}, u_{\mathrm{s}})$, and
$y \ne y_{\mathrm{s}}$, the terminal cost $\mathrm{M}(y, y_{\mathrm{s}}, u_{\mathrm{s}})$ is
strictly positive. -/
theorem terminalCost_pos_of_ne
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {P : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ} (hP : P.PosDef)
    (γ : ℝ) {y y_s : m → ℝ} (u_s : v × n_u → ℝ)
    (hy_mem : y ∈ implicitTerminalSet A B F E V U d 𝒳 𝒰 γ y_s)
    (hy : y ≠ y_s) :
    0 < terminalCost A B F E V U d 𝒳 𝒰 P γ y y_s u_s :=
  costToTravel_pos_of_ne hP u_s hy_mem hy

/-- Positive definiteness of $\mathrm{M}(y, y_{\mathrm{s}}, u_{\mathrm{s}})$ at $y = y_{\mathrm{s}}$
inside $\mathbb{T}(y_{\mathrm{s}}, u_{\mathrm{s}})$: when $P \succ 0$,
$(y_{\mathrm{s}}, u_{\mathrm{s}}, y_{\mathrm{s}}) \in \mathbb{S}$, and
$y \in \mathbb{T}(y_{\mathrm{s}}, u_{\mathrm{s}})$,
$\mathrm{M}(y, y_{\mathrm{s}}, u_{\mathrm{s}}) = 0 \iff y = y_{\mathrm{s}}$. -/
theorem terminalCost_eq_zero_iff
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {P : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ} (hP : P.PosDef)
    (γ : ℝ) {y y_s : m → ℝ} {u_s : v × n_u → ℝ}
    (hs : (y_s, u_s, y_s) ∈ transitionSet A B F E V U d 𝒳 𝒰)
    (hy_mem : y ∈ implicitTerminalSet A B F E V U d 𝒳 𝒰 γ y_s) :
    terminalCost A B F E V U d 𝒳 𝒰 P γ y y_s u_s = 0 ↔ y = y_s := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · by_contra hy_ne
    exact (terminalCost_pos_of_ne hP γ u_s hy_mem hy_ne).ne' h0
  · rintro rfl
    exact terminalCost_self_eq_zero hP.posSemidef γ hs

/-- Predicate stating that $\bar{u}$ minimizes the terminal cost problem at $y = \bar{y}$. -/
def IsTerminalCostMinimizer
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (P : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ) (γ : ℝ)
    (y_bar y_s : m → ℝ) (u_s u_bar : v × n_u → ℝ) : Prop :=
  u_bar ∈ terminalControlSet A B F E V U d 𝒳 𝒰 γ y_bar y_s ∧
    ∀ u ∈ terminalControlSet A B F E V U d 𝒳 𝒰 γ y_bar y_s,
      trackingStageCost P y_bar u_bar y_s u_s ≤ trackingStageCost P y_bar u y_s u_s

/-- Definitional expansion of `IsTerminalCostMinimizer`. -/
theorem isTerminalCostMinimizer_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (P : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ) (γ : ℝ)
    (y_bar y_s : m → ℝ) (u_s u_bar : v × n_u → ℝ) :
    IsTerminalCostMinimizer A B F E V U d 𝒳 𝒰 P γ y_bar y_s u_s u_bar =
      (u_bar ∈ terminalControlSet A B F E V U d 𝒳 𝒰 γ y_bar y_s ∧
        ∀ u ∈ terminalControlSet A B F E V U d 𝒳 𝒰 γ y_bar y_s,
          trackingStageCost P y_bar u_bar y_s u_s ≤ trackingStageCost P y_bar u y_s u_s) := by
  unfold IsTerminalCostMinimizer; rfl

/-- Attainment of a minimizer $\bar{u}$ for the contractive terminal cost problem (12): when
$\mathcal{U}$ is closed, $P \succ 0$, and $\bar{y} \in \mathbb{T}(y_{\mathrm{s}}, u_{\mathrm{s}})$,
there exists $\bar{u}$ satisfying `IsTerminalCostMinimizer`. -/
theorem exists_isTerminalCostMinimizer_of_isClosed
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    (h𝒰 : IsClosed 𝒰)
    {P : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ} (hP : P.PosDef)
    {γ : ℝ} {y_bar y_s : m → ℝ} (u_s : v × n_u → ℝ)
    (hy_mem : y_bar ∈ implicitTerminalSet A B F E V U d 𝒳 𝒰 γ y_s) :
    ∃ u_bar : v × n_u → ℝ,
      IsTerminalCostMinimizer A B F E V U d 𝒳 𝒰 P γ y_bar y_s u_s u_bar := by
  obtain ⟨u₀, hu₀⟩ := hy_mem
  obtain ⟨c, hc_pos, hbound⟩ := exists_pos_mul_norm_sq_le_trackingStageCost hP
  let M : ℝ := trackingStageCost P y_bar u₀ y_s u_s
  have hM_nonneg : 0 ≤ M := trackingStageCost_nonneg hP.posSemidef y_bar u₀ y_s u_s
  let R : ℝ := Real.sqrt (M / c) + 1
  have hR_nonneg : 0 ≤ R := by positivity
  let S : Set (v × n_u → ℝ) := terminalControlSet A B F E V U d 𝒳 𝒰 γ y_bar y_s
  let K : Set (v × n_u → ℝ) := S ∩ Metric.closedBall u_s R
  have hS_closed : IsClosed S :=
    isClosed_costToTravelControlSet A B F E V U d 𝒳 h𝒰 y_bar (contractTarget γ y_bar y_s)
  have hK_compact : IsCompact K := (isCompact_closedBall u_s R).inter_left hS_closed
  have hu₀_ball : u₀ ∈ Metric.closedBall u_s R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖u₀ - u_s‖ ^ 2 ≤ M / c :=
      (le_div_iff₀' hc_pos).mpr (hbound y_bar u₀ y_s u_s).2
    have hle : ‖u₀ - u_s‖ ≤ Real.sqrt (M / c) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    linarith
  have hK_ne : K.Nonempty := ⟨u₀, hu₀, hu₀_ball⟩
  obtain ⟨u_bar, ⟨hu_bar_S, _⟩, hu_bar_min⟩ :=
    hK_compact.exists_isMinOn hK_ne (continuous_trackingStageCost P y_bar y_s u_s).continuousOn
  refine ⟨u_bar, hu_bar_S, fun u hu ↦ ?_⟩
  by_cases hu_ball : u ∈ Metric.closedBall u_s R
  · exact hu_bar_min ⟨hu, hu_ball⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hu_ball
    have hgt : Real.sqrt (M / c) < ‖u - u_s‖ := by linarith
    have hsq_lt : M / c < ‖u - u_s‖ ^ 2 := by
      have hnonneg : 0 ≤ M / c := div_nonneg hM_nonneg hc_pos.le
      calc
        M / c = (Real.sqrt (M / c)) ^ 2 := (Real.sq_sqrt hnonneg).symm
        _ < ‖u - u_s‖ ^ 2 := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) (by norm_num)
    have hM_lt : M < c * ‖u - u_s‖ ^ 2 := (div_lt_iff₀' hc_pos).mp hsq_lt
    have hu_bar_le_M : trackingStageCost P y_bar u_bar y_s u_s ≤ M :=
      hu_bar_min ⟨hu₀, hu₀_ball⟩
    exact hu_bar_le_M.trans (hM_lt.le.trans (hbound y_bar u y_s u_s).2)

/-- If $\bar{u}$ minimizes the terminal cost problem at $\bar{y}$, then
$\mathrm{M}(\bar{y}, y_{\mathrm{s}}, u_{\mathrm{s}}) =
\|(\bar{y} - y_{\mathrm{s}}, \bar{u} - u_{\mathrm{s}})\|_P^2$. -/
theorem terminalCost_eq_of_isTerminalCostMinimizer
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {P : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ}
    {γ : ℝ} {y_bar y_s : m → ℝ} {u_s u_bar : v × n_u → ℝ}
    (hmin : IsTerminalCostMinimizer A B F E V U d 𝒳 𝒰 P γ y_bar y_s u_s u_bar) :
    terminalCost A B F E V U d 𝒳 𝒰 P γ y_bar y_s u_s =
      trackingStageCost P y_bar u_bar y_s u_s := by
  rw [terminalCost_def]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨trackingStageCost P y_bar u_bar y_s u_s, ?_⟩ ⟨u_bar, hmin.1, rfl⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hmin.2 u hu
  · refine le_csInf ⟨_, ⟨u_bar, hmin.1, rfl⟩⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hmin.2 u hu

/-- If $\bar{u} \in \mathrm{terminalControlSet}$ at $\bar{y}$ and $Q \succeq 0$, then
$\bar{y}^+ = \gamma \bar{y} + (1 - \gamma) y_{\mathrm{s}}$ and $u = \bar{u}$ are feasible for the
cost-to-travel problem at $y^+ = \bar{y}^+$ and
$\mathrm{V}(\bar{y}, \bar{y}^+, y_{\mathrm{s}}, u_{\mathrm{s}}) \le
\|(\bar{y} - y_{\mathrm{s}}, \bar{u} - u_{\mathrm{s}})\|_Q^2$. -/
theorem costToTravel_contractTarget_le_of_mem_terminalControlSet
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ} (hQ : Q.PosSemidef)
    {γ : ℝ} {y_bar y_s : m → ℝ} {u_bar : v × n_u → ℝ}
    (hu : u_bar ∈ terminalControlSet A B F E V U d 𝒳 𝒰 γ y_bar y_s)
    (u_s : v × n_u → ℝ) :
    costToTravel A B F E V U d 𝒳 𝒰 Q y_bar (contractTarget γ y_bar y_s) y_s u_s ≤
      trackingStageCost Q y_bar u_bar y_s u_s :=
  costToTravel_le_of_mem_transitionSet hQ hu y_s u_s

/-- Facetwise convex-combination inequality: if
$F(A_i V_j y_{\mathrm{s}} + B_i U_j u_{\mathrm{s}}) + d \le y_{\mathrm{s}}$ and
$F(A_i V_j \bar{y} + B_i U_j \bar{u}) + d \le \gamma \bar{y} + (1 - \gamma) y_{\mathrm{s}}$ with
$\gamma \in [0, 1]$, then for $\bar{y}^+ := \gamma \bar{y} + (1 - \gamma) y_{\mathrm{s}}$ and
$\bar{u}^+ := \gamma \bar{u} + (1 - \gamma) u_{\mathrm{s}}$,
$F(A_i V_j \bar{y}^+ + B_i U_j \bar{u}^+) + d \le \gamma \bar{y}^+ + (1 - \gamma) y_{\mathrm{s}}$.
-/
theorem contractTarget_facet_ineq
    {A_i : Matrix n_x n_x ℝ} {B_i : Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ}
    {V_j : Matrix n_x m ℝ} {U_j : Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {y_s y_bar : m → ℝ} {u_s u_bar : v × n_u → ℝ}
    (hs : F *ᵥ (A_i *ᵥ (V_j *ᵥ y_s) + B_i *ᵥ (U_j *ᵥ u_s)) + d ≤ y_s)
    (hbar : F *ᵥ (A_i *ᵥ (V_j *ᵥ y_bar) + B_i *ᵥ (U_j *ᵥ u_bar)) + d ≤
      contractTarget γ y_bar y_s) :
    F *ᵥ (A_i *ᵥ (V_j *ᵥ contractTarget γ y_bar y_s) +
      B_i *ᵥ (U_j *ᵥ (γ • u_bar + (1 - γ) • u_s))) + d ≤
      contractTarget γ (contractTarget γ y_bar y_s) y_s := by
  intro k
  have h1 := mul_le_mul_of_nonneg_left (hbar k) hγ₀
  have h2 := mul_le_mul_of_nonneg_left (hs k) (sub_nonneg.mpr hγ₁)
  simp only [contractTarget_def, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
  linarith

/-- Contraction invariance of the tube transition set $\mathbb{S}$: if
$(y_{\mathrm{s}}, u_{\mathrm{s}}, y_{\mathrm{s}}) \in \mathbb{S}$ and
$(\bar{y}, \bar{u}, \gamma \bar{y} + (1 - \gamma) y_{\mathrm{s}}) \in \mathbb{S}$ with
$\gamma \in [0, 1]$ and convex $\mathcal{X}, \mathcal{U}$, then for
$\bar{y}^+ := \gamma \bar{y} + (1 - \gamma) y_{\mathrm{s}}$ and
$\bar{u}^+ := \gamma \bar{u} + (1 - \gamma) u_{\mathrm{s}}$,
$(\bar{y}^+, \bar{u}^+, \gamma \bar{y}^+ + (1 - \gamma) y_{\mathrm{s}}) \in \mathbb{S}$. -/
theorem contractTarget_mem_transitionSet
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (h𝒳 : Convex ℝ 𝒳) (h𝒰 : Convex ℝ 𝒰)
    {y_s y_bar : m → ℝ} {u_s u_bar : v × n_u → ℝ}
    (hs : (y_s, u_s, y_s) ∈ transitionSet A B F E V U d 𝒳 𝒰)
    (hbar : u_bar ∈ terminalControlSet A B F E V U d 𝒳 𝒰 γ y_bar y_s) :
    (γ • u_bar + (1 - γ) • u_s) ∈
      terminalControlSet A B F E V U d 𝒳 𝒰 γ (contractTarget γ y_bar y_s) y_s := by
  have hconv := convex_transitionSet A B F E V U d h𝒳 h𝒰 hbar hs hγ₀ (sub_nonneg.mpr hγ₁)
    (add_sub_cancel γ 1)
  simpa [contractTarget_def] using hconv

/-- Forward invariance of the implicit terminal set $\mathbb{T}(y_{\mathrm{s}}, u_{\mathrm{s}})$
under the contraction map $y \mapsto \gamma y + (1 - \gamma) y_{\mathrm{s}}$. -/
theorem contractTarget_mem_implicitTerminalSet
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (h𝒳 : Convex ℝ 𝒳) (h𝒰 : Convex ℝ 𝒰)
    {y_s y_bar : m → ℝ} {u_s : v × n_u → ℝ}
    (hs : (y_s, u_s, y_s) ∈ transitionSet A B F E V U d 𝒳 𝒰)
    (hy_bar : y_bar ∈ implicitTerminalSet A B F E V U d 𝒳 𝒰 γ y_s) :
    contractTarget γ y_bar y_s ∈ implicitTerminalSet A B F E V U d 𝒳 𝒰 γ y_s := by
  obtain ⟨u_bar, hu_bar⟩ := hy_bar
  exact ⟨γ • u_bar + (1 - γ) • u_s,
    contractTarget_mem_transitionSet hγ₀ hγ₁ h𝒳 h𝒰 hs hu_bar⟩

/-- Terminal cost contraction bound at $\bar{y}^+ = \gamma \bar{y} + (1 - \gamma) y_{\mathrm{s}}$
for any feasible terminal control $\bar{u}$ at $\bar{y}$:
$\mathrm{M}(\bar{y}^+, y_{\mathrm{s}}, u_{\mathrm{s}}) \le
  \gamma^2 \|(\bar{y} - y_{\mathrm{s}}, \bar{u} - u_{\mathrm{s}})\|_P^2$. -/
theorem terminalCost_contractTarget_le_of_mem_terminalControlSet
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {P : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ} (hP : P.PosSemidef)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (h𝒳 : Convex ℝ 𝒳) (h𝒰 : Convex ℝ 𝒰)
    {y_s y_bar : m → ℝ} {u_s u_bar : v × n_u → ℝ}
    (hs : (y_s, u_s, y_s) ∈ transitionSet A B F E V U d 𝒳 𝒰)
    (hu_bar : u_bar ∈ terminalControlSet A B F E V U d 𝒳 𝒰 γ y_bar y_s) :
    terminalCost A B F E V U d 𝒳 𝒰 P γ (contractTarget γ y_bar y_s) y_s u_s ≤
      γ ^ 2 * trackingStageCost P y_bar u_bar y_s u_s := by
  have hu_next :
      (γ • u_bar + (1 - γ) • u_s) ∈
        terminalControlSet A B F E V U d 𝒳 𝒰 γ (contractTarget γ y_bar y_s) y_s :=
    contractTarget_mem_transitionSet hγ₀ hγ₁ h𝒳 h𝒰 hs hu_bar
  calc
    terminalCost A B F E V U d 𝒳 𝒰 P γ (contractTarget γ y_bar y_s) y_s u_s ≤
        trackingStageCost P (contractTarget γ y_bar y_s)
          (γ • u_bar + (1 - γ) • u_s) y_s u_s :=
      terminalCost_le_of_mem_terminalControlSet hP hu_next u_s
    _ = γ ^ 2 * trackingStageCost P y_bar u_bar y_s u_s :=
      trackingStageCost_contract P γ y_bar u_bar y_s u_s

/-- Infimum terminal cost contraction bound:
$\mathrm{M}(\gamma \bar{y} + (1 - \gamma) y_{\mathrm{s}}, y_{\mathrm{s}}, u_{\mathrm{s}}) \le
  \gamma^2 \mathrm{M}(\bar{y}, y_{\mathrm{s}}, u_{\mathrm{s}})$
for all $\bar{y} \in \mathbb{T}(y_{\mathrm{s}}, u_{\mathrm{s}})$. -/
theorem terminalCost_contractTarget_le
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {P : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ} (hP : P.PosSemidef)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (h𝒳 : Convex ℝ 𝒳) (h𝒰 : Convex ℝ 𝒰)
    {y_s y_bar : m → ℝ} {u_s : v × n_u → ℝ}
    (hs : (y_s, u_s, y_s) ∈ transitionSet A B F E V U d 𝒳 𝒰)
    (hy_bar : y_bar ∈ implicitTerminalSet A B F E V U d 𝒳 𝒰 γ y_s) :
    terminalCost A B F E V U d 𝒳 𝒰 P γ (contractTarget γ y_bar y_s) y_s u_s ≤
      γ ^ 2 * terminalCost A B F E V U d 𝒳 𝒰 P γ y_bar y_s u_s := by
  by_cases hγ_zero : γ = 0
  · subst hγ_zero
    have hself : contractTarget 0 y_bar y_s = y_s := by
      ext i; simp
    rw [hself, terminalCost_self_eq_zero hP 0 hs]
    simp
  · have hγ_sq_pos : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ_zero
    rw [← div_le_iff₀' hγ_sq_pos, terminalCost_def]
    refine le_csInf (hy_bar.image _) ?_
    rintro _ ⟨u_bar, hu_bar, rfl⟩
    rw [div_le_iff₀' hγ_sq_pos]
    exact terminalCost_contractTarget_le_of_mem_terminalControlSet
      hP hγ₀ hγ₁ h𝒳 h𝒰 hs hu_bar

/-- Explicit Lyapunov descent inequality at the contracted target
$\bar{y}^+ = \gamma \bar{y} + (1 - \gamma) y_{\mathrm{s}}$: if $Q + \gamma^2 P \preceq P$,
$\gamma \in [0, 1)$, $(y_{\mathrm{s}}, u_{\mathrm{s}}, y_{\mathrm{s}}) \in \mathbb{S}$, and
$\bar{y} \in \mathbb{T}(y_{\mathrm{s}}, u_{\mathrm{s}})$, then
$\mathrm{M}(\bar{y}^+, y_{\mathrm{s}}, u_{\mathrm{s}}) +
  \mathrm{V}(\bar{y}, \bar{y}^+, y_{\mathrm{s}}, u_{\mathrm{s}}) \le
  \mathrm{M}(\bar{y}, y_{\mathrm{s}}, u_{\mathrm{s}})$. -/
theorem terminalCost_add_costToTravel_contractTarget_le
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hPQ : (P - (Q + γ ^ 2 • P)).PosSemidef)
    (h𝒳 : Convex ℝ 𝒳) (h𝒰 : Convex ℝ 𝒰)
    {y_s y_bar : m → ℝ} {u_s : v × n_u → ℝ}
    (hs : (y_s, u_s, y_s) ∈ transitionSet A B F E V U d 𝒳 𝒰)
    (hy_bar : y_bar ∈ implicitTerminalSet A B F E V U d 𝒳 𝒰 γ y_s) :
    terminalCost A B F E V U d 𝒳 𝒰 P γ (contractTarget γ y_bar y_s) y_s u_s +
      costToTravel A B F E V U d 𝒳 𝒰 Q y_bar (contractTarget γ y_bar y_s) y_s u_s ≤
      terminalCost A B F E V U d 𝒳 𝒰 P γ y_bar y_s u_s := by
  rw [terminalCost_def (y := y_bar)]
  refine le_csInf (hy_bar.image _) ?_
  rintro _ ⟨u_bar, hu_bar, rfl⟩
  have hM := terminalCost_contractTarget_le_of_mem_terminalControlSet
    hP hγ₀ hγ₁ h𝒳 h𝒰 hs hu_bar
  have hV := costToTravel_contractTarget_le_of_mem_terminalControlSet hQ hu_bar u_s
  have hDecay := quadNormSq_add_le_of_posSemidef_sub hPQ
    (pairVec (y_bar - y_s) (u_bar - u_s))
  simp only [trackingStageCost_def] at hM hV ⊢
  linarith

/-- Positive definiteness of the terminal cost $\mathrm{M}(\cdot, y_{\mathrm{s}}, u_{\mathrm{s}})$
at $y = y_{\mathrm{s}}$ and the Lyapunov descent condition
$\inf_{y^+} \{\mathrm{M}(y^+, y_{\mathrm{s}}, u_{\mathrm{s}}) +
  \mathrm{V}(\bar{y}, y^+, y_{\mathrm{s}}, u_{\mathrm{s}})\} \le
  \mathrm{M}(\bar{y}, y_{\mathrm{s}}, u_{\mathrm{s}})$
on the implicit terminal set $\mathbb{T}(y_{\mathrm{s}}, u_{\mathrm{s}})$. -/
theorem main_stability_result
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ}
    (hP : P.PosDef) (hQ : Q.PosSemidef)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hPQ : (P - (Q + γ ^ 2 • P)).PosSemidef)
    (h𝒳 : Convex ℝ 𝒳) (h𝒰 : Convex ℝ 𝒰)
    (hfeas : HasFeasibleRCI A B F E V U d 𝒳 𝒰) :
    (∃ y_s u_s, (y_s, u_s, y_s) ∈ transitionSet A B F E V U d 𝒳 𝒰) ∧
    ∀ y_s u_s, (y_s, u_s, y_s) ∈ transitionSet A B F E V U d 𝒳 𝒰 →
      terminalCost A B F E V U d 𝒳 𝒰 P γ y_s y_s u_s = 0 ∧
      (∀ y ∈ implicitTerminalSet A B F E V U d 𝒳 𝒰 γ y_s,
        y ≠ y_s → 0 < terminalCost A B F E V U d 𝒳 𝒰 P γ y y_s u_s) ∧
      (∀ y_bar ∈ implicitTerminalSet A B F E V U d 𝒳 𝒰 γ y_s,
        terminalCost A B F E V U d 𝒳 𝒰 P γ (contractTarget γ y_bar y_s) y_s u_s +
          costToTravel A B F E V U d 𝒳 𝒰 Q y_bar (contractTarget γ y_bar y_s) y_s u_s ≤
          terminalCost A B F E V U d 𝒳 𝒰 P γ y_bar y_s u_s ∧
        sInf ((fun y_next ↦
            terminalCost A B F E V U d 𝒳 𝒰 P γ y_next y_s u_s +
              costToTravel A B F E V U d 𝒳 𝒰 Q y_bar y_next y_s u_s) ''
          {y_next | y_next ∈ implicitTerminalSet A B F E V U d 𝒳 𝒰 γ y_s ∧
            IsFeasibleCostToTravel A B F E V U d 𝒳 𝒰 y_bar y_next}) ≤
          terminalCost A B F E V U d 𝒳 𝒰 P γ y_bar y_s u_s) := by
  refine ⟨hasFeasibleRCI_iff.mp hfeas, fun y_s u_s hs ↦ ?_⟩
  refine ⟨terminalCost_self_eq_zero hP.posSemidef γ hs,
    fun y hy_mem hy_ne ↦ terminalCost_pos_of_ne hP γ u_s hy_mem hy_ne,
    fun y_bar hy_bar ↦ ?_⟩
  have hstep := terminalCost_add_costToTravel_contractTarget_le
    hP.posSemidef hQ hγ₀ hγ₁.le hPQ h𝒳 h𝒰 hs hy_bar
  refine ⟨hstep, ?_⟩
  have hmem :
      contractTarget γ y_bar y_s ∈
        {y_next | y_next ∈ implicitTerminalSet A B F E V U d 𝒳 𝒰 γ y_s ∧
          IsFeasibleCostToTravel A B F E V U d 𝒳 𝒰 y_bar y_next} :=
    ⟨contractTarget_mem_implicitTerminalSet hγ₀ hγ₁.le h𝒳 h𝒰 hs hy_bar, hy_bar⟩
  have hInf :
      sInf ((fun y_next ↦
          terminalCost A B F E V U d 𝒳 𝒰 P γ y_next y_s u_s +
            costToTravel A B F E V U d 𝒳 𝒰 Q y_bar y_next y_s u_s) ''
        {y_next | y_next ∈ implicitTerminalSet A B F E V U d 𝒳 𝒰 γ y_s ∧
          IsFeasibleCostToTravel A B F E V U d 𝒳 𝒰 y_bar y_next}) ≤
        terminalCost A B F E V U d 𝒳 𝒰 P γ (contractTarget γ y_bar y_s) y_s u_s +
          costToTravel A B F E V U d 𝒳 𝒰 Q y_bar (contractTarget γ y_bar y_s) y_s u_s := by
    refine csInf_le ⟨0, ?_⟩ ⟨contractTarget γ y_bar y_s, hmem, rfl⟩
    rintro _ ⟨y_next, _, rfl⟩
    exact add_nonneg (terminalCost_nonneg hP.posSemidef γ y_next y_s u_s)
      (costToTravel_nonneg hQ y_bar y_next y_s u_s)
  exact hInf.trans hstep

/-- Feasibility predicate for the cost-to-travel reformulation of the reference-tracking CCTMPC
problem: $F x \le y_0$, $y_N \in \mathbb{T}(y_{\mathrm{s}}, u_{\mathrm{s}})$,
$(y_{\mathrm{s}}, u_{\mathrm{s}}, y_{\mathrm{s}}) \in \mathbb{S}$, and each step $(y_k, y_{k+1})$
is feasible for the cost-to-travel problem for $0 \le k < N$. -/
def IsFeasibleCostToTravelCCTMPC
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (γ : ℝ) (N : ℕ) (x : n_x → ℝ)
    (y : ℕ → m → ℝ) (y_s : m → ℝ) (u_s : v × n_u → ℝ) : Prop :=
  F *ᵥ x ≤ y 0 ∧
    (y_s, u_s, y_s) ∈ transitionSet A B F E V U d 𝒳 𝒰 ∧
    y N ∈ implicitTerminalSet A B F E V U d 𝒳 𝒰 γ y_s ∧
    ∀ k < N, IsFeasibleCostToTravel A B F E V U d 𝒳 𝒰 (y k) (y (k + 1))

/-- Definitional expansion of `IsFeasibleCostToTravelCCTMPC`. -/
theorem isFeasibleCostToTravelCCTMPC_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (γ : ℝ) (N : ℕ) (x : n_x → ℝ)
    (y : ℕ → m → ℝ) (y_s : m → ℝ) (u_s : v × n_u → ℝ) :
    IsFeasibleCostToTravelCCTMPC A B F E V U d 𝒳 𝒰 γ N x y y_s u_s =
      (F *ᵥ x ≤ y 0 ∧
        (y_s, u_s, y_s) ∈ transitionSet A B F E V U d 𝒳 𝒰 ∧
        y N ∈ implicitTerminalSet A B F E V U d 𝒳 𝒰 γ y_s ∧
        ∀ k < N, IsFeasibleCostToTravel A B F E V U d 𝒳 𝒰 (y k) (y (k + 1))) := by
  unfold IsFeasibleCostToTravelCCTMPC; rfl

/-- Objective function
$\ell(y_{\mathrm{s}}, u_{\mathrm{s}}, \hat{r}) +
  \mathcal{V}_N(\mathbf{y}, y_{\mathrm{s}}, u_{\mathrm{s}}) +
  \mathrm{M}(y_N, y_{\mathrm{s}}, u_{\mathrm{s}})$
of the cost-to-travel CCTMPC reformulation. -/
noncomputable def costToTravelCCTMPCObj
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ)
    (P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ) (γ : ℝ)
    (N : ℕ) (r : n_z → ℝ)
    (y : ℕ → m → ℝ) (y_s : m → ℝ) (u_s : v × n_u → ℝ) : ℝ :=
  ℓ y_s u_s r +
    horizonCostToTravel A B F E V U d 𝒳 𝒰 Q N y y_s u_s +
    terminalCost A B F E V U d 𝒳 𝒰 P γ (y N) y_s u_s

/-- Definitional expansion of `costToTravelCCTMPCObj`. -/
theorem costToTravelCCTMPCObj_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ)
    (P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ) (γ : ℝ)
    (N : ℕ) (r : n_z → ℝ)
    (y : ℕ → m → ℝ) (y_s : m → ℝ) (u_s : v × n_u → ℝ) :
    costToTravelCCTMPCObj A B F E V U d 𝒳 𝒰 ℓ P Q γ N r y y_s u_s =
      ℓ y_s u_s r +
        horizonCostToTravel A B F E V U d 𝒳 𝒰 Q N y y_s u_s +
        terminalCost A B F E V U d 𝒳 𝒰 P γ (y N) y_s u_s := by
  unfold costToTravelCCTMPCObj; rfl

end TerminalIngredients

end Papers.arxiv_2405_03629
