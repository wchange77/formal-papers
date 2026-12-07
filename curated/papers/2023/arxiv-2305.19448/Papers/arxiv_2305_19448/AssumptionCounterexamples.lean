module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zawadi Mdoe, Dinesh Krishnamoorthy,
   Johannes Jäschke, "Stability Properties of the Adaptive Horizon Multi-Stage MPC",
   arXiv:2305.19448, https://arxiv.org/abs/2305.19448, DOI:
   https://doi.org/10.1016/j.jprocont.2023.103002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19448.ISpSStability

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Counterexamples to Literal Assumptions 4.C and 5

Machine-checked counterexamples for Section 5.1 of Zawadi Mdoe, Dinesh Krishnamoorthy, and
Johannes Jäschke, *Stability Properties of the Adaptive Horizon Multi-Stage MPC*
(`arXiv:2305.19448v1`, `manuscript.tex`, lines 749–770):

1. `exists_ass4C_discontinuous_value_counterexample`: on a $C^\infty$ 1D nonlinear MPC problem
   with compact $\mathbb{X}, \mathbb{U}$ ($0 \in \mathrm{int}$), `StageCostProperty`,
   `TerminalConditionsAssumption`, and KKT, LICQ, strict complementarity, and SSOSC holding at the
   unique optimal solutions near $x = 1$, `adaptiveValue P 1 x` jumps by $\ge 1/4$ across $x = 1$,
   refuting global Lipschitz continuity `Lvx`.
2. `exists_smooth_licq_sc_ssosc_feedback_lipschitz_counterexample`: for every $L_s > 0$, on a
   $C^\infty$ convex-ball 1D two-scenario problem satisfying `StageCostProperty`,
   `TerminalConditionsAssumption`, and KKT, LICQ, SC, and SSOSC at both optimal solutions,
   `‖adaptiveFeedback P 1 x - adaptiveFeedback (P.nominalEquivalent d₀) 1 x‖ > L_s Δd`.
3. `exists_literal_ass5_counterexample`: under `BasicStabilityAssumptions`, literal
   $\kappa$-only Assumption 5, `TerminalConditionsAssumption`, `RecursiveFeasibilityAssumption`,
   and `NominalNonlinearEffectsAssumption`, an everywhere nonnegative stage cost
   `ℓ(x, u, d) = ‖u - x‖ ^ 2 ≥ 0` vanishing at `u = x ≠ κ_s(x) = 2 • x` still yields
   `adaptiveValue P 1 (vec1 1) = 0 < α_p ‖vec1 1‖` and refutes `IsISpSLyapunovFun`.
-/

public section

open Filter Metric Set Dynamics Optimization ODE Matrix
open scoped Topology BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2305_19448

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)

section AssumptionCounterexamples

private noncomputable def vec1 (a : ℝ) : Euc 1 := (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![a]
@[simp] private lemma vec1_zero (a : ℝ) : vec1 a 0 = a := by rfl
private lemma norm_euc1 (x : Euc 1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
private lemma norm_vec1 (a : ℝ) : ‖vec1 a‖ = |a| := by simp [norm_euc1]
private noncomputable abbrev proj1 : StrongDual ℝ (Euc 1) := EuclideanSpace.proj (𝕜 := ℝ) 0
@[simp] private lemma proj1_apply (x : Euc 1) : proj1 x = x 0 := rfl
private noncomputable abbrev proj2 (k : Fin 2) : StrongDual ℝ (Euc 2) :=
  EuclideanSpace.proj (𝕜 := ℝ) k
@[simp] private lemma proj2_apply (k : Fin 2) (w : Euc 2) : proj2 k w = w k := rfl
private noncomputable def eUnit2 (k : Fin 2) : Euc 2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun j ↦ if j = k then 1 else 0
@[simp] private lemma eUnit2_apply (k j : Fin 2) : eUnit2 k j = if j = k then 1 else 0 := by rfl
private noncomputable abbrev proj3 (k : Fin 3) : StrongDual ℝ (Euc 3) :=
  EuclideanSpace.proj (𝕜 := ℝ) k
@[simp] private lemma proj3_apply (k : Fin 3) (w : Euc 3) : proj3 k w = w k := rfl
private noncomputable def eUnit3 (k : Fin 3) : Euc 3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun j ↦ if j = k then 1 else 0
@[simp] private lemma eUnit3_apply (k j : Fin 3) : eUnit3 k j = if j = k then 1 else 0 := by rfl

private noncomputable def ce1AGPoly (t : ℝ) : ℝ := (t ^ 2 - 1 / 4) * (t ^ 2 - 1) * (t ^ 2 - 4)
private noncomputable def ce1AU : Set (Euc 1) := {u | ce1AGPoly (u 0) ≤ 0}
private noncomputable def ce1APlant : UncertainPlant 1 1 1 :=
  { dynamics := fun x u _ ↦ x + u, stateSet := closedBall 0 2, inputSet := ce1AU,
    disturbanceSet := closedBall 0 1 }
private noncomputable def ce1AStageCost (x u _ : Euc 1) : ℝ := ‖x‖ ^ 2 + ‖u‖ ^ 2
private noncomputable def ce1ATermCost (x _ : Euc 1) : ℝ := 2 * ‖x‖ ^ 2
private noncomputable def ce1AXf : Set (Euc 1) := closedBall 0 (1 / 2)
private noncomputable def ce1ATree : ScenarioTree (Fin 1) (Fin 1) 1 :=
  { weight := fun _ ↦ 1, disturbanceParam := fun _ ↦ 0, scenarioDisturbance := fun _ _ ↦ 0,
    leafRealization := fun _ ↦ 0, robustHorizon := 1 }
private noncomputable def ce1AP : MultiStageMPCProblem (Fin 1) (Fin 1) 1 1 1 :=
  MultiStageMPCProblem.ofPlant ce1APlant ce1AStageCost ce1ATermCost (fun _ ↦ ce1AXf) ce1ATree 1
private noncomputable def ce1AJ (wp : Euc 2 × Euc 1) : ℝ :=
  wp.2 0 ^ 2 + wp.1 0 ^ 2 + 2 * wp.1 1 ^ 2
private noncomputable def ce1AH (_ : Fin 1) (wp : Euc 2 × Euc 1) : ℝ :=
  wp.1 1 - (wp.2 0 + wp.1 0)
private noncomputable def ce1AG : Fin 5 → Euc 2 × Euc 1 → ℝ :=
  ![fun wp ↦ ce1AGPoly (wp.1 0), fun wp ↦ wp.1 1 - 2, fun wp ↦ -2 - wp.1 1,
    fun wp ↦ wp.1 1 - 1 / 2, fun wp ↦ -1 / 2 - wp.1 1]

private lemma ce1AU_mem {u : Euc 1} (hu : u ∈ ce1AU) :
    |u 0| ≤ 1 / 2 ∨ (1 ≤ |u 0| ∧ |u 0| ≤ 2) := by
  change ce1AGPoly (u 0) ≤ 0 at hu; dsimp only [ce1AGPoly] at hu
  by_contra hnot
  have hcases : (1 / 4 < u 0 ^ 2 ∧ u 0 ^ 2 < 1) ∨ 4 < u 0 ^ 2 := by
    have ha := not_or.mp hnot
    rcases lt_or_ge (1 / 2) |u 0| with hlo | hle
    · by_cases h1 : |u 0| < 1
      · left; rw [← sq_abs (u 0)]; constructor <;> nlinarith [abs_nonneg (u 0)]
      · right; have hgt2 : 2 < |u 0| := lt_of_not_ge fun h2 ↦ ha.2 ⟨not_lt.mp h1, h2⟩
        rw [← sq_abs (u 0)]; nlinarith [abs_nonneg (u 0)]
    · exact absurd hle ha.1
  rcases hcases with ⟨h1, h2⟩ | h4
  · linarith [mul_pos (by linarith : 0 < u 0 ^ 2 - 1 / 4)
      (mul_pos_of_neg_of_neg (by linarith : u 0 ^ 2 - 1 < 0) (by linarith : u 0 ^ 2 - 4 < 0))]
  · linarith [mul_pos (mul_pos (by linarith : 0 < u 0 ^ 2 - 1 / 4) (by linarith : 0 < u 0 ^ 2 - 1))
      (by linarith : 0 < u 0 ^ 2 - 4)]

private lemma ce1A_obj_val (z ν : Fin 1 → ℕ → Euc 1) :
    multiStageObjective (ce1AP.withHorizon 1) z ν =
      (z 0 0 0) ^ 2 + (ν 0 0 0) ^ 2 + 2 * (z 0 1 0) ^ 2 := by
  rw [multiStageObjective_of_pos (by simp [ce1AP])]
  simp [ce1AP, ce1ATree, ce1AStageCost, ce1ATermCost, norm_euc1, sq_abs]; ring

private lemma ce1A_bdd (x : Euc 1) :
    BddBelow {v : ℝ | ∃ z ν, IsMultiStageFeasible (ce1AP.withHorizon 1) x z ν ∧
      multiStageObjective (ce1AP.withHorizon 1) z ν = v} :=
  ⟨0, fun _ ⟨_, _, _, hv⟩ ↦ hv ▸ by rw [ce1A_obj_val]; positivity⟩

private lemma ce1A_side1 {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 8)) :
    let x := vec1 (1 - δ)
    let w : Euc 2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-1 / 2, 1 / 2 - δ]
    x ∈ ce1APlant.stateSet ∧ 1 ∈ feasibleHorizons ce1AP 1 1 x ∧ adaptiveValue ce1AP 1 x ≤ 7 / 4 ∧
    adaptiveFeedback ce1AP 1 x = vec1 (-1 / 2) ∧
    ∃ lam mu, IsLeConKKTPoint ce1AJ ce1AH ce1AG w lam mu x ∧ HasLeConLICQ ce1AH ce1AG w x ∧
      HasLeConStrictComplementarity ce1AG w mu x ∧ HasLeConSSOSC ce1AJ ce1AH ce1AG w lam mu x := by
  intro x w
  have hx_mem : x ∈ ce1APlant.stateSet := by
    suffices |1 - δ| ≤ 2 by simpa [ce1APlant, mem_closedBall, dist_zero_right, norm_euc1, x]
    rw [abs_le]; constructor <;> linarith [hδ.1, hδ.2]
  let zS : Fin 1 → ℕ → Euc 1 := fun _ i ↦ if i = 0 then x else vec1 (1 / 2 - δ)
  let νS : Fin 1 → ℕ → Euc 1 := fun _ _ ↦ vec1 (-1 / 2)
  have hfS : IsMultiStageFeasible (ce1AP.withHorizon 1) x zS νS :=
    (isMultiStageFeasible_iff _ _ _ _).mpr ⟨by simp [ce1AP], fun _ i hi ↦ by
      have hi0 : i = 0 := by simp [ce1AP] at hi; omega
      subst hi0; ext k; fin_cases k; simp [ce1AP, ce1APlant, zS, νS, x]; ring,
    fun _ ↦ rfl, fun c c' _ _ _ ↦ by fin_cases c; fin_cases c'; rfl,
    fun _ i hi ↦ by
      simp only [MultiStageMPCProblem.withHorizon_horizon, MultiStageMPCProblem.withHorizon_plant,
        ce1AP, MultiStageMPCProblem.ofPlant_plant] at hi ⊢
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simpa [zS] using hx_mem
      · suffices |1 / 2 - δ| ≤ 2 by
          simpa [ce1APlant, zS, mem_closedBall, dist_zero_right, norm_euc1]
        rw [abs_le]; constructor <;> linarith [hδ.1, hδ.2],
    fun _ _ _ ↦ by
      change ce1AGPoly ((vec1 (-1 / 2)) 0) ≤ 0; rw [vec1_zero]; dsimp [ce1AGPoly]; norm_num,
    fun _ _ _ ↦ ⟨⟨0, rfl⟩, by simp [ce1AP, ce1APlant, ce1ATree]⟩,
    fun _ ↦ by
      suffices |1 / 2 - δ| ≤ 1 / 2 by
        simpa [ce1AP, ce1AXf, zS, mem_closedBall, dist_zero_right, norm_euc1]
      rw [abs_le]; constructor <;> linarith [hδ.1, hδ.2]⟩
  have hlb : ∀ z ν, IsMultiStageFeasible (ce1AP.withHorizon 1) x z ν →
      7 / 4 - 4 * δ + 3 * δ ^ 2 + (1 / 4) * |ν 0 0 0 + 1 / 2| ≤
        multiStageObjective (ce1AP.withHorizon 1) z ν := fun z ν hf ↦ by
    have p := (isMultiStageFeasible_iff _ _ _ _).mp hf
    have hz0 : z 0 0 0 = 1 - δ := by simpa [x] using congrArg (fun v : Euc 1 ↦ v 0) (p.2.2.1 0)
    have hz1 : z 0 1 0 = 1 - δ + ν 0 0 0 := by
      simpa [ce1AP, ce1APlant, p.2.2.1 0, x] using
        congrArg (fun v : Euc 1 ↦ v 0) (p.2.1 0 0 (by simp [ce1AP]))
    have hzf : |z 0 1 0| ≤ 1 / 2 := by
      simpa [ce1AP, ce1AXf, mem_closedBall, dist_zero_right, norm_euc1] using p.2.2.2.2.2.2.2 0
    have huU : ν 0 0 ∈ ce1AU := p.2.2.2.2.2.1 0 0 (by simp [ce1AP])
    rw [ce1A_obj_val, hz0, hz1]
    rcases ce1AU_mem huU with hu1 | ⟨hu1, hu2⟩
    · obtain ⟨ha, hb⟩ := abs_le.mp hu1
      have hnn : 0 ≤ ν 0 0 0 + 1 / 2 := by linarith
      rw [abs_of_nonneg hnn]
      have hfac : ((1 - δ) ^ 2 + ν 0 0 0 ^ 2 + 2 * (1 - δ + ν 0 0 0) ^ 2) -
          (7 / 4 - 4 * δ + 3 * δ ^ 2) =
          (ν 0 0 0 + 1 / 2) * (1 - 4 * δ + 3 * (ν 0 0 0 + 1 / 2)) := by ring
      nlinarith [hδ.1, hδ.2]
    · rcases le_or_gt 0 (ν 0 0 0) with hpos | hneg
      · have hgt : 1 / 2 < 1 - δ + ν 0 0 0 := by
          rw [abs_of_nonneg hpos] at hu1; linarith [hδ.2]
        exfalso; linarith [(abs_le.mp hzf).2]
      · rw [abs_of_neg hneg] at hu1 hu2
        have ha_eq : |ν 0 0 0 + 1 / 2| = -(ν 0 0 0 + 1 / 2) := abs_of_neg (by linarith)
        rw [ha_eq]
        have hfac : ((1 - δ) ^ 2 + ν 0 0 0 ^ 2 + 2 * (1 - δ + ν 0 0 0) ^ 2) -
            (7 / 4 - 4 * δ + 3 * δ ^ 2) =
            1 / 4 + 2 * δ + (2 + 4 * δ) * (-1 - ν 0 0 0) + 3 * (-1 - ν 0 0 0) ^ 2 := by ring
        nlinarith [hδ.1, hδ.2, sq_nonneg (-1 - ν 0 0 0)]
  have hvalS : multiStageObjective (ce1AP.withHorizon 1) zS νS = 7 / 4 - 4 * δ + 3 * δ ^ 2 := by
    rw [ce1A_obj_val]; simp [zS, νS, x]; ring
  have hoptS : IsMultiStageOptimal (ce1AP.withHorizon 1) x zS νS :=
    isMultiStageOptimal_of_le hfS fun z ν hf ↦ by
      linarith [hlb z ν hf, abs_nonneg (ν 0 0 0 + 1 / 2)]
  have hfb : adaptiveFeedback ce1AP 1 x = vec1 (-1 / 2) := by
    obtain ⟨z', ν', hopt', hfb'⟩ := adaptiveFeedback_spec ⟨zS, νS, hoptS⟩
    have hobj' : multiStageObjective (ce1AP.withHorizon 1) z' ν' = 7 / 4 - 4 * δ + 3 * δ ^ 2 :=
      ((isMultiStageOptimal_iff _ _ _ _).mp hopt').2.trans
        (((isMultiStageOptimal_iff _ _ _ _).mp hoptS).2.symm.trans hvalS)
    have hle' := hlb z' ν' ((isMultiStageOptimal_iff _ _ _ _).mp hopt').1
    have h0 : |ν' 0 0 0 + 1 / 2| ≤ 0 := by linarith
    have hu_eq : ν' 0 0 0 = -1 / 2 := by
      linarith [abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))]
    rw [← hfb' 0]; ext k; fin_cases k; simp [hu_eq]
  have hval_le : adaptiveValue ce1AP 1 x ≤ 7 / 4 := by
    rw [adaptiveValue_def]; exact (multiStageValue_le hfS (ce1A_bdd x)).trans
      (by rw [hvalS]; nlinarith [hδ.1, hδ.2])
  let lam : Fin 1 → ℝ := fun _ ↦ -2 + 4 * δ
  let mu : Fin 5 → ℝ := fun j ↦ if j = 0 then (16 / 45 : ℝ) * (1 - 4 * δ) else 0
  have hw0 : w 0 = -1 / 2 := rfl; have hw1 : w 1 = 1 / 2 - δ := rfl
  have hdg0 : fderiv ℝ (fun y : Euc 2 ↦ ce1AG 0 (y, x)) w = (-45 / 16 : ℝ) • proj2 0 := by
    have hd : HasDerivAt ce1AGPoly (-45 / 16 : ℝ) (-1 / 2) :=
      ((((hasDerivAt_pow 2 (-1 / 2 : ℝ)).sub_const (1 / 4 : ℝ)).mul
        ((hasDerivAt_pow 2 (-1 / 2 : ℝ)).sub_const 1)).mul
        ((hasDerivAt_pow 2 (-1 / 2 : ℝ)).sub_const 4)).congr_deriv
        (by dsimp [ce1AGPoly]; norm_num)
    have hd' : HasDerivAt ce1AGPoly (-45 / 16 : ℝ) (w 0) := hw0.symm ▸ hd
    have hp0 : HasFDerivAt (fun y : Euc 2 ↦ y 0) (proj2 0) w := (proj2 0).hasFDerivAt
    exact ((HasFDerivAt.comp (g := ce1AGPoly) w hd'.hasFDerivAt hp0).congr_fderiv
      (by ext v; simp [mul_comm])).fderiv
  have hdh0 : fderiv ℝ (fun y : Euc 2 ↦ ce1AH 0 (y, x)) w = proj2 1 - proj2 0 :=
    (((proj2 1).hasFDerivAt.sub ((hasFDerivAt_const _ _).add
      (proj2 0).hasFDerivAt)).congr_fderiv (by ext v; simp)).fderiv
  have hdJ : fderiv ℝ (fun y : Euc 2 ↦ ce1AJ (y, x)) w =
      (-1 : ℝ) • proj2 0 + (2 - 4 * δ) • proj2 1 := by
    have h1 := ((hasFDerivAt_const (x 0 ^ 2) w).add
      ((proj2 0).hasFDerivAt.pow 2)).add (((proj2 1).hasFDerivAt.pow 2).const_mul (2 : ℝ))
    exact h1.congr_fderiv (by ext v; simp [hw0, hw1]; ring) |>.fderiv
  have hkkt : IsLeConKKTPoint ce1AJ ce1AH ce1AG w lam mu x := by
    refine (isLeConKKTPoint_iff _ _ _ _ _ _ _).mpr ⟨(isLeConFeasible_iff _ _ _ _).mpr
      ⟨fun i ↦ by fin_cases i; simp [ce1AH, hw0, hw1, x]; ring, fun j ↦ by
        fin_cases j <;> simp [ce1AG, ce1AGPoly, hw0, hw1] <;> norm_num <;> linarith [hδ.1, hδ.2]⟩,
      fun j ↦ by fin_cases j <;> simp [mu]; linarith [hδ.2],
      fun j ↦ by fin_cases j <;> simp [ce1AG, ce1AGPoly, mu, hw0]; norm_num, ?_⟩
    rw [Fin.sum_univ_one, Fin.sum_univ_five, hdJ, hdh0, hdg0]
    ext v; simp [lam, mu]; ring
  have hg_lt : ∀ j : Fin 5, j ≠ 0 → ce1AG j (w, x) < 0 := fun j hj ↦ by
    fin_cases j <;> simp [ce1AG, hw1] at hj ⊢ <;> linarith [hδ.1, hδ.2]
  have hact_eq : ∀ j : Fin 5, j ∈ leConActiveSet ce1AG w x ↔ j = 0 := fun j ↦ by
    rw [mem_leConActiveSet_iff]; refine ⟨fun heq ↦ ?_, fun heq ↦ by
      subst heq; simp [ce1AG, ce1AGPoly, hw0]; norm_num⟩
    by_contra hne; exact (hg_lt j hne).ne heq
  have hlicq : HasLeConLICQ ce1AH ce1AG w x := by
    rw [hasLeConLICQ_iff_forall_sum_eq_zero]; intro dlam dmu hz hsum
    have hdmu' : ∀ j : Fin 5, j ≠ 0 → dmu j = 0 := fun j hj ↦
      hz j (fun hm ↦ hj ((hact_eq j).mp hm))
    rw [Fin.sum_univ_one, Fin.sum_univ_five, hdh0, hdg0] at hsum
    simp only [hdmu' 1 (by decide), hdmu' 2 (by decide), hdmu' 3 (by decide),
      hdmu' 4 (by decide), zero_smul, add_zero] at hsum
    have e1 : dlam 0 = 0 := by
      simpa using congr_arg (fun L : StrongDual ℝ (Euc 2) ↦ L (eUnit2 1)) hsum
    have e0 : -dlam 0 + dmu 0 * (-45 / 16 : ℝ) = 0 := by
      simpa using congr_arg (fun L : StrongDual ℝ (Euc 2) ↦ L (eUnit2 0)) hsum
    have hdmu0 : dmu 0 = 0 := by linarith
    refine ⟨funext fun i ↦ by fin_cases i; exact e1, funext fun j ↦ ?_⟩
    fin_cases j <;> first | exact hdmu0 | exact hdmu' _ (by decide)
  have hsc : HasLeConStrictComplementarity ce1AG w mu x :=
    (hasLeConStrictComplementarity_iff _ _ _ _).mpr fun j hj ↦ by
      rw [(hact_eq j).mp hj]; simp only [mu, ↓reduceIte]; linarith only [hδ.2]
  have hssosc : HasLeConSSOSC ce1AJ ce1AH ce1AG w lam mu x :=
    (hasLeConSSOSC_iff _ _ _ _ _ _ _).mpr fun q hq hne ↦ by
      rw [mem_leConStrongActiveKernel_iff] at hq
      have h0 := hq.1 0
      have hmu0 : 0 < mu 0 := by simp only [mu, ↓reduceIte]; linarith only [hδ.2]
      have h1 := hq.2 0 ((hact_eq 0).mpr rfl) hmu0
      rw [hdh0] at h0; rw [hdg0] at h1
      have hq0 : q 0 = 0 := by simpa using h1
      have hq1 : q 1 = 0 := by
        have h0' : q 1 - q 0 = 0 := by simpa using h0
        linarith
      exact absurd (by ext i; fin_cases i <;> assumption) hne
  exact ⟨hx_mem, (mem_feasibleHorizons_iff ce1AP 1 1 x 1).mpr
    ⟨(mem_admissibleHorizons_iff 1 1 1).mpr ⟨le_rfl, le_rfl⟩, zS, νS, hfS⟩,
    hval_le, hfb, lam, mu, hkkt, hlicq, hsc, hssosc⟩

private lemma ce1A_side2 {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 4)) :
    let x := vec1 (1 + ε)
    let w : Euc 2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-1, ε]
    x ∈ ce1APlant.stateSet ∧ 1 ∈ feasibleHorizons ce1AP 1 1 x ∧ 2 ≤ adaptiveValue ce1AP 1 x ∧
    adaptiveFeedback ce1AP 1 x = vec1 (-1) ∧
    ∃ lam mu, IsLeConKKTPoint ce1AJ ce1AH ce1AG w lam mu x ∧ HasLeConLICQ ce1AH ce1AG w x ∧
      HasLeConStrictComplementarity ce1AG w mu x ∧ HasLeConSSOSC ce1AJ ce1AH ce1AG w lam mu x := by
  intro x w
  have hx_mem : x ∈ ce1APlant.stateSet := by
    suffices |1 + ε| ≤ 2 by simpa [ce1APlant, mem_closedBall, dist_zero_right, norm_euc1, x]
    rw [abs_le]; constructor <;> linarith [hε.1, hε.2]
  let zS : Fin 1 → ℕ → Euc 1 := fun _ i ↦ if i = 0 then x else vec1 ε
  let νS : Fin 1 → ℕ → Euc 1 := fun _ _ ↦ vec1 (-1)
  have hfS : IsMultiStageFeasible (ce1AP.withHorizon 1) x zS νS :=
    (isMultiStageFeasible_iff _ _ _ _).mpr ⟨by simp [ce1AP], fun _ i hi ↦ by
      have hi0 : i = 0 := by simp [ce1AP] at hi; omega
      subst hi0; ext k; fin_cases k; simp [ce1AP, ce1APlant, zS, νS, x],
    fun _ ↦ rfl, fun c c' _ _ _ ↦ by fin_cases c; fin_cases c'; rfl,
    fun _ i hi ↦ by
      simp only [MultiStageMPCProblem.withHorizon_horizon, MultiStageMPCProblem.withHorizon_plant,
        ce1AP, MultiStageMPCProblem.ofPlant_plant] at hi ⊢
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simpa [zS] using hx_mem
      · suffices |ε| ≤ 2 by simpa [ce1APlant, zS, mem_closedBall, dist_zero_right, norm_euc1]
        rw [abs_le]; constructor <;> linarith [hε.1, hε.2],
    fun _ _ _ ↦ by
      change ce1AGPoly ((vec1 (-1)) 0) ≤ 0; rw [vec1_zero]; dsimp [ce1AGPoly]; norm_num,
    fun _ _ _ ↦ ⟨⟨0, rfl⟩, by simp [ce1AP, ce1APlant, ce1ATree]⟩,
    fun _ ↦ by
      suffices |ε| ≤ 1 / 2 by
        simpa [ce1AP, ce1AXf, zS, mem_closedBall, dist_zero_right, norm_euc1]
      rw [abs_le]; constructor <;> linarith [hε.1, hε.2]⟩
  have hlb : ∀ z ν, IsMultiStageFeasible (ce1AP.withHorizon 1) x z ν →
      2 + 2 * ε + 3 * ε ^ 2 + |ν 0 0 0 + 1| ≤ multiStageObjective (ce1AP.withHorizon 1) z ν :=
    fun z ν hf ↦ by
      have p := (isMultiStageFeasible_iff _ _ _ _).mp hf
      have hz0 : z 0 0 0 = 1 + ε := by simpa [x] using congrArg (fun v : Euc 1 ↦ v 0) (p.2.2.1 0)
      have hz1 : z 0 1 0 = 1 + ε + ν 0 0 0 := by
        simpa [ce1AP, ce1APlant, p.2.2.1 0, x] using
          congrArg (fun v : Euc 1 ↦ v 0) (p.2.1 0 0 (by simp [ce1AP]))
      have hzf : |z 0 1 0| ≤ 1 / 2 := by
        simpa [ce1AP, ce1AXf, mem_closedBall, dist_zero_right, norm_euc1] using p.2.2.2.2.2.2.2 0
      have huU : ν 0 0 ∈ ce1AU := p.2.2.2.2.2.1 0 0 (by simp [ce1AP])
      rw [ce1A_obj_val, hz0, hz1]
      rcases ce1AU_mem huU with hu1 | ⟨hu1, hu2⟩
      · have := (abs_le.mp hu1).1; exfalso; linarith [(abs_le.mp hzf).2, hε.1]
      · rcases le_or_gt 0 (ν 0 0 0) with hpos | hneg
        · rw [abs_of_nonneg hpos] at hu1; exfalso; linarith [(abs_le.mp hzf).2, hε.1]
        · rw [abs_of_neg hneg] at hu1 hu2
          rw [abs_of_nonpos (by linarith : ν 0 0 0 + 1 ≤ 0)]
          have hfac : ((1 + ε) ^ 2 + ν 0 0 0 ^ 2 + 2 * (1 + ε + ν 0 0 0) ^ 2) -
              (2 + 2 * ε + 3 * ε ^ 2) =
              (-1 - ν 0 0 0) * (2 - 4 * ε + 3 * (-1 - ν 0 0 0)) := by ring
          nlinarith [hε.1, hε.2]
  have hvalS : multiStageObjective (ce1AP.withHorizon 1) zS νS = 2 + 2 * ε + 3 * ε ^ 2 := by
    rw [ce1A_obj_val]; simp [zS, νS, x]; ring
  have hoptS : IsMultiStageOptimal (ce1AP.withHorizon 1) x zS νS :=
    isMultiStageOptimal_of_le hfS fun z ν hf ↦ by linarith [hlb z ν hf, abs_nonneg (ν 0 0 0 + 1)]
  have hfb : adaptiveFeedback ce1AP 1 x = vec1 (-1) := by
    obtain ⟨z', ν', hopt', hfb'⟩ := adaptiveFeedback_spec ⟨zS, νS, hoptS⟩
    have hobj' : multiStageObjective (ce1AP.withHorizon 1) z' ν' = 2 + 2 * ε + 3 * ε ^ 2 :=
      ((isMultiStageOptimal_iff _ _ _ _).mp hopt').2.trans
        (((isMultiStageOptimal_iff _ _ _ _).mp hoptS).2.symm.trans hvalS)
    have hle' := hlb z' ν' ((isMultiStageOptimal_iff _ _ _ _).mp hopt').1
    have hu_eq : ν' 0 0 0 = -1 := by
      linarith [abs_eq_zero.mp (le_antisymm (by linarith : |ν' 0 0 0 + 1| ≤ 0) (abs_nonneg _))]
    rw [← hfb' 0]; ext k; fin_cases k; simp [hu_eq]
  have hval_ge : 2 ≤ adaptiveValue ce1AP 1 x := by
    rw [adaptiveValue_def]; exact le_multiStageValue ⟨zS, νS, hfS⟩ fun z ν hf ↦ by
      linarith [hlb z ν hf, hε.1, sq_nonneg ε, abs_nonneg (ν 0 0 0 + 1)]
  let lam : Fin 1 → ℝ := fun _ ↦ -4 * ε
  let mu : Fin 5 → ℝ := fun j ↦ if j = 0 then (4 / 9 : ℝ) * (1 - 2 * ε) else 0
  have hw0 : w 0 = -1 := rfl; have hw1 : w 1 = ε := rfl
  have hdg0 : fderiv ℝ (fun y : Euc 2 ↦ ce1AG 0 (y, x)) w = (9 / 2 : ℝ) • proj2 0 := by
    have hd : HasDerivAt ce1AGPoly (9 / 2 : ℝ) (-1) :=
      ((((hasDerivAt_pow 2 (-1 : ℝ)).sub_const (1 / 4 : ℝ)).mul
        ((hasDerivAt_pow 2 (-1 : ℝ)).sub_const 1)).mul
        ((hasDerivAt_pow 2 (-1 : ℝ)).sub_const 4)).congr_deriv
        (by dsimp [ce1AGPoly]; norm_num)
    have hd' : HasDerivAt ce1AGPoly (9 / 2 : ℝ) (w 0) := hw0.symm ▸ hd
    have hp0 : HasFDerivAt (fun y : Euc 2 ↦ y 0) (proj2 0) w := (proj2 0).hasFDerivAt
    exact ((HasFDerivAt.comp (g := ce1AGPoly) w hd'.hasFDerivAt hp0).congr_fderiv
      (by ext v; simp [mul_comm])).fderiv
  have hdh0 : fderiv ℝ (fun y : Euc 2 ↦ ce1AH 0 (y, x)) w = proj2 1 - proj2 0 :=
    (((proj2 1).hasFDerivAt.sub ((hasFDerivAt_const _ _).add
      (proj2 0).hasFDerivAt)).congr_fderiv (by ext v; simp)).fderiv
  have hdJ : fderiv ℝ (fun y : Euc 2 ↦ ce1AJ (y, x)) w =
      (-2 : ℝ) • proj2 0 + (4 * ε) • proj2 1 := by
    have h1 := ((hasFDerivAt_const (x 0 ^ 2) w).add
      ((proj2 0).hasFDerivAt.pow 2)).add (((proj2 1).hasFDerivAt.pow 2).const_mul (2 : ℝ))
    exact h1.congr_fderiv (by ext v; simp [hw0, hw1]; ring) |>.fderiv
  have hkkt : IsLeConKKTPoint ce1AJ ce1AH ce1AG w lam mu x := by
    refine (isLeConKKTPoint_iff _ _ _ _ _ _ _).mpr ⟨(isLeConFeasible_iff _ _ _ _).mpr
      ⟨fun i ↦ by fin_cases i; simp [ce1AH, hw0, hw1, x], fun j ↦ by
        fin_cases j <;> simp [ce1AG, ce1AGPoly, hw0, hw1] <;> norm_num <;> linarith [hε.1, hε.2]⟩,
      fun j ↦ by fin_cases j <;> simp [mu]; linarith [hε.2],
      fun j ↦ by fin_cases j <;> simp [ce1AG, ce1AGPoly, mu, hw0], ?_⟩
    rw [Fin.sum_univ_one, Fin.sum_univ_five, hdJ, hdh0, hdg0]
    ext v; simp [lam, mu]; ring
  have hg_lt : ∀ j : Fin 5, j ≠ 0 → ce1AG j (w, x) < 0 := fun j hj ↦ by
    fin_cases j <;> simp [ce1AG, hw1] at hj ⊢ <;> linarith [hε.1, hε.2]
  have hact_eq : ∀ j : Fin 5, j ∈ leConActiveSet ce1AG w x ↔ j = 0 := fun j ↦ by
    rw [mem_leConActiveSet_iff]; refine ⟨fun heq ↦ ?_, fun heq ↦ by
      subst heq; simp [ce1AG, ce1AGPoly, hw0]⟩
    by_contra hne; exact (hg_lt j hne).ne heq
  have hlicq : HasLeConLICQ ce1AH ce1AG w x := by
    rw [hasLeConLICQ_iff_forall_sum_eq_zero]; intro dlam dmu hz hsum
    have hdmu' : ∀ j : Fin 5, j ≠ 0 → dmu j = 0 := fun j hj ↦
      hz j (fun hm ↦ hj ((hact_eq j).mp hm))
    rw [Fin.sum_univ_one, Fin.sum_univ_five, hdh0, hdg0] at hsum
    simp only [hdmu' 1 (by decide), hdmu' 2 (by decide), hdmu' 3 (by decide),
      hdmu' 4 (by decide), zero_smul, add_zero] at hsum
    have e1 : dlam 0 = 0 := by
      simpa using congr_arg (fun L : StrongDual ℝ (Euc 2) ↦ L (eUnit2 1)) hsum
    have e0 : -dlam 0 + dmu 0 * (9 / 2 : ℝ) = 0 := by
      simpa using congr_arg (fun L : StrongDual ℝ (Euc 2) ↦ L (eUnit2 0)) hsum
    have hdmu0 : dmu 0 = 0 := by linarith
    refine ⟨funext fun i ↦ by fin_cases i; exact e1, funext fun j ↦ ?_⟩
    fin_cases j <;> first | exact hdmu0 | exact hdmu' _ (by decide)
  have hsc : HasLeConStrictComplementarity ce1AG w mu x :=
    (hasLeConStrictComplementarity_iff _ _ _ _).mpr fun j hj ↦ by
      rw [(hact_eq j).mp hj]; simp only [mu, ↓reduceIte]; linarith only [hε.2]
  have hssosc : HasLeConSSOSC ce1AJ ce1AH ce1AG w lam mu x :=
    (hasLeConSSOSC_iff _ _ _ _ _ _ _).mpr fun q hq hne ↦ by
      rw [mem_leConStrongActiveKernel_iff] at hq
      have h0 := hq.1 0
      have hmu0 : 0 < mu 0 := by simp only [mu, ↓reduceIte]; linarith only [hε.2]
      have h1 := hq.2 0 ((hact_eq 0).mpr rfl) hmu0
      rw [hdh0] at h0; rw [hdg0] at h1
      have hq0 : q 0 = 0 := by simpa using h1
      have hq1 : q 1 = 0 := by
        have h0' : q 1 - q 0 = 0 := by simpa using h0
        linarith
      exact absurd (by ext i; fin_cases i <;> assumption) hne
  exact ⟨hx_mem, (mem_feasibleHorizons_iff ce1AP 1 1 x 1).mpr
    ⟨(mem_admissibleHorizons_iff 1 1 1).mpr ⟨le_rfl, le_rfl⟩, zS, νS, hfS⟩,
    hval_ge, hfb, lam, mu, hkkt, hlicq, hsc, hssosc⟩

/-- **Counterexample 1A (Assumption 4.C discontinuous value function)**: even with $C^\infty$ data,
compact constraint sets containing $0$ in their interior, `StageCostProperty`,
`TerminalConditionsAssumption`, and KKT, LICQ, strict complementarity, and SSOSC holding at every
optimal solution on both sides of $x = 1$, switching between disconnected branches of $\mathbb{U}$
makes `adaptiveValue P 1 x` jump by $\ge 1/4$ across $x = 1$, refuting any global Lipschitz bound
`Lvx`. -/
theorem exists_ass4C_discontinuous_value_counterexample :
    ∃ (P : MultiStageMPCProblem (Fin 1) (Fin 1) 1 1 1) (plant : UncertainPlant 1 1 1)
      (ℓ : Euc 1 → Euc 1 → Euc 1 → ℝ) (ψ : Euc 1 → Euc 1 → ℝ) (Xf : Set (Euc 1)) (d₀ : Euc 1)
      (κ_s κ_f : Euc 1 → Euc 1) (α_p α_q α_pψ α_qψ : ℝ → ℝ)
      (J : Euc 2 × Euc 1 → ℝ) (h : Fin 1 → Euc 2 × Euc 1 → ℝ) (g : Fin 5 → Euc 2 × Euc 1 → ℝ),
      (∀ c, P.plant c = plant) ∧ (∀ c, P.stageCost c = ℓ) ∧ (∀ c, P.terminalCost c = ψ) ∧
      (∀ c, P.terminalSet c = Xf) ∧
      ContDiff ℝ ⊤ (fun p : Euc 1 × Euc 1 × Euc 1 ↦ plant.dynamics p.1 p.2.1 p.2.2) ∧
      ContDiff ℝ ⊤ (fun p : Euc 1 × Euc 1 × Euc 1 ↦ ℓ p.1 p.2.1 p.2.2) ∧
      ContDiff ℝ ⊤ (fun p : Euc 1 × Euc 1 ↦ ψ p.1 p.2) ∧
      IsCompact plant.stateSet ∧ (0 : Euc 1) ∈ interior plant.stateSet ∧
      IsCompact plant.inputSet ∧ (0 : Euc 1) ∈ interior plant.inputSet ∧
      StageCostProperty plant ℓ P.tree.disturbanceParam d₀ κ_s α_p α_q id ∧
      TerminalConditionsAssumption plant ℓ ψ P.tree.disturbanceParam d₀ (fun _ ↦ Xf) Xf κ_f
        α_pψ α_qψ id ∧
      ContDiff ℝ ⊤ J ∧ (∀ i, ContDiff ℝ ⊤ (h i)) ∧ (∀ j, ContDiff ℝ ⊤ (g j)) ∧
      (∀ δ ∈ Ioo (0 : ℝ) (1 / 8),
        let x := (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1 - δ]
        let w : Euc 2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-1 / 2, 1 / 2 - δ]
        x ∈ plant.stateSet ∧ 1 ∈ feasibleHorizons P 1 1 x ∧
        adaptiveValue P 1 x ≤ 7 / 4 ∧
        adaptiveFeedback P 1 x = (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![-1 / 2] ∧
        ∃ lam mu, IsLeConKKTPoint J h g w lam mu x ∧ HasLeConLICQ h g w x ∧
          HasLeConStrictComplementarity g w mu x ∧ HasLeConSSOSC J h g w lam mu x) ∧
      (∀ ε ∈ Ioo (0 : ℝ) (1 / 4),
        let x := (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1 + ε]
        let w : Euc 2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-1, ε]
        x ∈ plant.stateSet ∧ 1 ∈ feasibleHorizons P 1 1 x ∧
        2 ≤ adaptiveValue P 1 x ∧
        adaptiveFeedback P 1 x = (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![-1] ∧
        ∃ lam mu, IsLeConKKTPoint J h g w lam mu x ∧ HasLeConLICQ h g w x ∧
          HasLeConStrictComplementarity g w mu x ∧ HasLeConSSOSC J h g w lam mu x) ∧
      ¬ ∃ Lvx : ℝ, ∀ x₁ ∈ plant.stateSet, ∀ x₂ ∈ plant.stateSet,
        1 ∈ feasibleHorizons P 1 1 x₁ → 1 ∈ feasibleHorizons P 1 1 x₂ →
          |adaptiveValue P 1 x₁ - adaptiveValue P 1 x₂| ≤ Lvx * ‖x₁ - x₂‖ := by
  let κ_s : Euc 1 → Euc 1 := fun _ ↦ 0; let κ_f : Euc 1 → Euc 1 := fun x ↦ -x
  have hgPoly_cd : ContDiff ℝ ⊤ ce1AGPoly :=
    (((contDiff_id.pow 2).sub contDiff_const).mul
      ((contDiff_id.pow 2).sub contDiff_const)).mul ((contDiff_id.pow 2).sub contDiff_const)
  have hU_sub : ce1AU ⊆ closedBall 0 2 := fun u hu ↦ by
    simp only [mem_closedBall, dist_zero_right, norm_euc1]
    rcases ce1AU_mem hu with h1 | ⟨_, h2⟩ <;> linarith
  have hU_compact : IsCompact ce1AU := (isCompact_closedBall (0 : Euc 1) 2).of_isClosed_subset
    (isClosed_le (hgPoly_cd.continuous.comp proj1.continuous) continuous_const) hU_sub
  have hU_int : (0 : Euc 1) ∈ interior ce1AU := by
    refine interior_maximal (fun u hu ↦ ?_) isOpen_ball
      (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
    have hlt : |u 0| < 1 / 2 := by simpa [mem_ball, dist_zero_right, norm_euc1] using hu
    have hsq : u 0 ^ 2 < 1 / 4 := by rw [← sq_abs (u 0)]; nlinarith [abs_nonneg (u 0)]
    change (u 0 ^ 2 - 1 / 4) * (u 0 ^ 2 - 1) * (u 0 ^ 2 - 4) ≤ 0
    have h12 : 0 ≤ (u 0 ^ 2 - 1 / 4) * (u 0 ^ 2 - 1) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos h12 (by linarith)
  have hdyn_cd : ContDiff ℝ ⊤
      (fun p : Euc 1 × Euc 1 × Euc 1 ↦ ce1APlant.dynamics p.1 p.2.1 p.2.2) :=
    contDiff_fst.add (contDiff_fst.comp contDiff_snd)
  have hℓ_cd : ContDiff ℝ ⊤
      (fun p : Euc 1 × Euc 1 × Euc 1 ↦ ce1AStageCost p.1 p.2.1 p.2.2) := by
    have px : ContDiff ℝ ⊤ (fun p : Euc 1 × Euc 1 × Euc 1 ↦ p.1 0) :=
      proj1.contDiff.comp contDiff_fst
    have pu : ContDiff ℝ ⊤ (fun p : Euc 1 × Euc 1 × Euc 1 ↦ p.2.1 0) :=
      proj1.contDiff.comp (contDiff_fst.comp contDiff_snd)
    have heq : (fun p : Euc 1 × Euc 1 × Euc 1 ↦ ce1AStageCost p.1 p.2.1 p.2.2) =
        fun p ↦ p.1 0 ^ 2 + p.2.1 0 ^ 2 := funext fun p ↦ by
      simp [ce1AStageCost, norm_euc1, sq_abs]
    rw [heq]; exact (px.pow 2).add (pu.pow 2)
  have hψ_cd : ContDiff ℝ ⊤ (fun p : Euc 1 × Euc 1 ↦ ce1ATermCost p.1 p.2) := by
    have heq : (fun p : Euc 1 × Euc 1 ↦ ce1ATermCost p.1 p.2) = fun p ↦ 2 * p.1 0 ^ 2 :=
      funext fun p ↦ by simp [ce1ATermCost, norm_euc1, sq_abs]
    rw [heq]; exact contDiff_const.mul ((proj1.contDiff.comp contDiff_fst).pow 2)
  have hs : StageCostProperty ce1APlant ce1AStageCost ce1ATree.disturbanceParam 0 κ_s
      (fun s ↦ s ^ 2) (fun s ↦ s ^ 2) id :=
    ⟨ODE.isClassKInf_pow two_ne_zero, ODE.isClassKInf_pow two_ne_zero, ODE.isClassK_id,
      fun _ _ ↦ interior_subset hU_int,
      fun x _ u _ _ ↦ by dsimp [ce1AStageCost]; linarith [sq_nonneg ‖u‖],
      fun x _ r ↦ by
        dsimp [ce1AStageCost, κ_s, id_eq]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        linarith [norm_nonneg (ce1ATree.disturbanceParam r - 0)]⟩
  have ht : TerminalConditionsAssumption ce1APlant ce1AStageCost ce1ATermCost
      ce1ATree.disturbanceParam 0 (fun _ ↦ ce1AXf) ce1AXf κ_f (fun s ↦ 2 * s ^ 2)
      (fun s ↦ 2 * s ^ 2) id :=
    ⟨(iInter_const ce1AXf).symm, fun x hx ↦ by
      have h1 : |x 0| ≤ 1 / 2 := by
        simpa [ce1AXf, mem_closedBall, dist_zero_right, norm_euc1] using hx
      change ce1AGPoly ((-x) 0) ≤ 0; dsimp only [ce1AGPoly]
      have hx0 : (-x) 0 = -x 0 := rfl
      have hsq : (-x 0) ^ 2 ≤ 1 / 4 := by rw [neg_sq, ← sq_abs (x 0)]; nlinarith [abs_nonneg (x 0)]
      rw [hx0]
      have h12 : 0 ≤ ((-x 0) ^ 2 - 1 / 4) * ((-x 0) ^ 2 - 1) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos h12 (by linarith),
    fun x _ _ ↦ by simp [ce1APlant, κ_f, ce1AXf],
    fun x hx ↦ by
      have h1 : ‖x‖ ≤ 1 / 2 := by simpa [ce1AXf, mem_closedBall, dist_zero_right] using hx
      simpa [ce1APlant, mem_closedBall, dist_zero_right] using h1.trans (by norm_num),
    isCompact_closedBall 0 (1 / 2), interior_maximal ball_subset_closedBall isOpen_ball
      (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)),
    (ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num),
    (ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num), ODE.isClassK_id,
    fun _ _ _ ↦ by simp [ce1ATermCost],
    fun _ _ r ↦ by dsimp [ce1ATermCost]; linarith [norm_nonneg (ce1ATree.disturbanceParam r - 0)],
    fun x _ _ ↦ by
      dsimp only [ce1APlant, ce1ATermCost, ce1AStageCost, κ_f]
      simp only [add_neg_cancel, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, norm_neg]
      linarith⟩
  have hJ_cd : ContDiff ℝ ⊤ ce1AJ :=
    (((proj1.contDiff.comp contDiff_snd).pow 2).add
      ((proj2 0).contDiff.comp contDiff_fst |>.pow 2)).add
      (contDiff_const.mul ((proj2 1).contDiff.comp contDiff_fst |>.pow 2))
  have hh_cd : ∀ i, ContDiff ℝ ⊤ (ce1AH i) := fun _ ↦
    ((proj2 1).contDiff.comp contDiff_fst).sub
      ((proj1.contDiff.comp contDiff_snd).add ((proj2 0).contDiff.comp contDiff_fst))
  have hg_cd : ∀ j : Fin 5, ContDiff ℝ ⊤ (ce1AG j) := fun j ↦ by
    fin_cases j
    · exact hgPoly_cd.comp ((proj2 0).contDiff.comp contDiff_fst)
    · exact ((proj2 1).contDiff.comp contDiff_fst).sub contDiff_const
    · exact contDiff_const.sub ((proj2 1).contDiff.comp contDiff_fst)
    · exact ((proj2 1).contDiff.comp contDiff_fst).sub contDiff_const
    · exact contDiff_const.sub ((proj2 1).contDiff.comp contDiff_fst)
  refine ⟨ce1AP, ce1APlant, ce1AStageCost, ce1ATermCost, ce1AXf, 0, κ_s, κ_f, fun s ↦ s ^ 2,
    fun s ↦ s ^ 2, fun s ↦ 2 * s ^ 2, fun s ↦ 2 * s ^ 2, ce1AJ, ce1AH, ce1AG, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, hdyn_cd, hℓ_cd, hψ_cd, isCompact_closedBall 0 2,
    interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self (by norm_num)),
    hU_compact, hU_int, hs, ht, hJ_cd, hh_cd, hg_cd, fun δ hδ ↦ ce1A_side1 hδ,
    fun ε hε ↦ ce1A_side2 hε, ?_⟩
  rintro ⟨Lvx, hLip⟩
  let ε := min (1 / 16 : ℝ) (1 / (16 * max Lvx 1))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ∈ Ioo (0 : ℝ) (1 / 8) := ⟨hε_pos, (min_le_left _ _).trans_lt (by norm_num)⟩
  have hε2 : ε ∈ Ioo (0 : ℝ) (1 / 4) := ⟨hε_pos, (min_le_left _ _).trans_lt (by norm_num)⟩
  have s1 := ce1A_side1 hε1; have s2 := ce1A_side2 hε2
  have hbd := hLip _ s2.1 _ s1.1 s2.2.1 s1.2.1
  have hnorm : ‖vec1 (1 + ε) - vec1 (1 - ε)‖ = 2 * ε := by
    rw [norm_euc1]
    simp only [Fin.isValue, PiLp.sub_apply, vec1_zero, add_sub_sub_cancel]
    rw [abs_of_pos (by linarith)]; ring
  rw [hnorm] at hbd
  have h14 :
      1 / 4 ≤ |adaptiveValue ce1AP 1 (vec1 (1 + ε)) - adaptiveValue ce1AP 1 (vec1 (1 - ε))| := by
    rw [abs_of_nonneg (by linarith [s1.2.2.1, s2.2.2.1])]; linarith [s1.2.2.1, s2.2.2.1]
  have hL : Lvx * (2 * ε) ≤ 1 / 8 := by
    have hεle : ε ≤ 1 / (16 * max Lvx 1) := min_le_right _ _
    have hm : 0 < max Lvx 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    calc Lvx * (2 * ε) ≤ max Lvx 1 * (2 * ε) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      _ ≤ max Lvx 1 * (2 * (1 / (16 * max Lvx 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hεle (by norm_num)) hm.le
      _ = 1 / 8 := by field_simp [hm.ne']; norm_num
  linarith

private noncomputable def ce1BPlant : UncertainPlant 1 1 1 :=
  { dynamics := fun x _ _ ↦ (1 / 2 : ℝ) • x,
    stateSet := closedBall 0 (3 / 2), inputSet := closedBall 0 2,
    disturbanceSet := closedBall 0 1 }
private noncomputable def ce1BStageCost (δ : ℝ) (x u d : Euc 1) : ℝ :=
  2 * x 0 ^ 2 + x 0 ^ 2 * (u 0 ^ 2 - 1) ^ 2 + (δ / 4) * (u 0 - x 0) ^ 2 + d 0 * x 0 * u 0
private noncomputable def ce1BTermCost (x _ : Euc 1) : ℝ := 5 * ‖x‖ ^ 2
private noncomputable def ce1BXf : Set (Euc 1) := closedBall 0 1
private noncomputable def ce1BTree (δ : ℝ) : ScenarioTree (Fin 2) (Fin 2) 1 :=
  { weight := ![1 / 4, 3 / 4], disturbanceParam := ![0, vec1 δ],
    scenarioDisturbance := fun c _ ↦ if c = 0 then 0 else vec1 δ,
    leafRealization := id, robustHorizon := 1 }
private noncomputable def ce1BP (δ : ℝ) : MultiStageMPCProblem (Fin 2) (Fin 2) 1 1 1 :=
  MultiStageMPCProblem.ofPlant ce1BPlant (ce1BStageCost δ) ce1BTermCost (fun _ ↦ ce1BXf)
    (ce1BTree δ) 1
private noncomputable def ce1BJms (δ : ℝ) (wp : Euc 3 × Euc 1) : ℝ :=
  (1 / 4 : ℝ) * (ce1BStageCost δ wp.2 (vec1 (wp.1 0)) 0 + ce1BTermCost (vec1 (wp.1 1)) 0) +
    (3 / 4 : ℝ) *
      (ce1BStageCost δ wp.2 (vec1 (wp.1 0)) (vec1 δ) + ce1BTermCost (vec1 (wp.1 2)) (vec1 δ))
private noncomputable def ce1BJnom (δ : ℝ) (wp : Euc 3 × Euc 1) : ℝ :=
  (1 / 4 : ℝ) * (ce1BStageCost δ wp.2 (vec1 (wp.1 0)) 0 + ce1BTermCost (vec1 (wp.1 1)) 0) +
    (3 / 4 : ℝ) * (ce1BStageCost δ wp.2 (vec1 (wp.1 0)) 0 + ce1BTermCost (vec1 (wp.1 2)) 0)
private noncomputable def ce1BH : Fin 2 → Euc 3 × Euc 1 → ℝ :=
  ![fun wp ↦ wp.1 1 - (1 / 2 : ℝ) * wp.2 0, fun wp ↦ wp.1 2 - (1 / 2 : ℝ) * wp.2 0]
private noncomputable def ce1BG : Fin 6 → Euc 3 × Euc 1 → ℝ :=
  ![fun wp ↦ wp.1 0 - 2, fun wp ↦ -2 - wp.1 0, fun wp ↦ wp.1 1 - 1, fun wp ↦ -1 - wp.1 1,
    fun wp ↦ wp.1 2 - 1, fun wp ↦ -1 - wp.1 2]
private noncomputable def ce1BPhi (δ u : ℝ) : ℝ :=
  13 / 4 + (u ^ 2 - 1) ^ 2 + (δ / 4) * (u - 1) ^ 2 + (3 * δ / 4) * u
private noncomputable def ce1BMkFeasP (u : ℝ) : (Fin 2 → ℕ → Euc 1) × (Fin 2 → ℕ → Euc 1) :=
  (fun _ i ↦ if i = 0 then vec1 1 else vec1 (1 / 2), fun _ _ ↦ vec1 u)

private lemma ce1BG_lt {w0 : ℝ} {x₀ : Euc 1} (hw0 : |w0| < 2) (j : Fin 6) :
    ce1BG j ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![w0, 1 / 2, 1 / 2], x₀) < 0 := by
  have hb := abs_lt.mp hw0
  fin_cases j <;> dsimp only [ce1BG, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.head_cons, WithLp.equiv_symm_apply] <;> norm_num <;> linarith

private lemma ce1B_kkt_common {w0 lam1 lam2 : ℝ} {Jfun : Euc 3 × Euc 1 → ℝ} (hw0 : |w0| < 2)
    (hdJ : fderiv ℝ (fun y : Euc 3 ↦ Jfun (y, vec1 1))
      ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![w0, 1 / 2, 1 / 2]) =
      lam1 • proj3 1 + lam2 • proj3 2)
    (hss : ∀ q : Euc 3, q 1 = 0 → q 2 = 0 → q ≠ 0 →
      0 < leConLagrangianSecondDeriv Jfun ce1BH ce1BG
        ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![w0, 1 / 2, 1 / 2]) ![-lam1, -lam2] 0 (vec1 1) q q) :
    ∃ w lam mu, IsLeConKKTPoint Jfun ce1BH ce1BG w lam mu (vec1 1) ∧
      HasLeConLICQ ce1BH ce1BG w (vec1 1) ∧
      HasLeConStrictComplementarity ce1BG w mu (vec1 1) ∧
      HasLeConSSOSC Jfun ce1BH ce1BG w lam mu (vec1 1) ∧ w 0 = w0 := by
  let w : Euc 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![w0, 1 / 2, 1 / 2]
  let lam : Fin 2 → ℝ := ![-lam1, -lam2]; let mu : Fin 6 → ℝ := 0
  have hw_c0 : w 0 = w0 := rfl; have hw_c1 : w 1 = 1 / 2 := rfl; have hw_c2 : w 2 = 1 / 2 := rfl
  have hg_lt : ∀ j : Fin 6, ce1BG j (w, vec1 1) < 0 := fun j ↦ ce1BG_lt hw0 j
  have hact : ∀ j : Fin 6, j ∉ leConActiveSet ce1BG w (vec1 1) := fun j hj ↦
    (hg_lt j).ne ((mem_leConActiveSet_iff ce1BG w (vec1 1) j).mp hj)
  have hdh : ∀ i : Fin 2, fderiv ℝ (fun y : Euc 3 ↦ ce1BH i (y, vec1 1)) w =
      if i = 0 then proj3 1 else proj3 2 := fun i ↦ by
    fin_cases i
    · change fderiv ℝ (fun y : Euc 3 ↦ y 1 - (1 / 2 : ℝ) * (vec1 1) 0) w = proj3 1
      exact ((proj3 1).hasFDerivAt.sub_const _).fderiv
    · change fderiv ℝ (fun y : Euc 3 ↦ y 2 - (1 / 2 : ℝ) * (vec1 1) 0) w = proj3 2
      exact ((proj3 2).hasFDerivAt.sub_const _).fderiv
  have hdh0 : fderiv ℝ (fun y : Euc 3 ↦ ce1BH 0 (y, vec1 1)) w = proj3 1 := by
    simpa using hdh 0
  have hdh1 : fderiv ℝ (fun y : Euc 3 ↦ ce1BH 1 (y, vec1 1)) w = proj3 2 := by
    simpa using hdh 1
  refine ⟨w, lam, mu, (isLeConKKTPoint_iff _ _ _ _ _ _ _).mpr ⟨(isLeConFeasible_iff _ _ _ _).mpr
    ⟨fun i ↦ by
      fin_cases i
      · change w 1 - (1 / 2 : ℝ) * (vec1 1) 0 = 0; rw [hw_c1]; simp
      · change w 2 - (1 / 2 : ℝ) * (vec1 1) 0 = 0; rw [hw_c2]; simp,
      fun j ↦ (hg_lt j).le⟩, fun _ ↦ le_rfl, fun _ ↦ zero_mul _, ?_⟩, ?_,
    (hasLeConStrictComplementarity_iff _ _ _ _).mpr fun j hj ↦ absurd hj (hact j),
    (hasLeConSSOSC_iff _ _ _ _ _ _ _).mpr fun q hq hne ↦ ?_, hw_c0⟩
  · have hmu_s : ∑ j : Fin 6, mu j • fderiv ℝ (fun y ↦ ce1BG j (y, vec1 1)) w = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ zero_smul ℝ _
    rw [hdJ, Fin.sum_univ_two, hmu_s, hdh0, hdh1]
    ext v
    simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one, add_apply,
      smul_apply, proj3_apply, zero_apply, smul_eq_mul]
    ring
  · rw [hasLeConLICQ_iff_forall_sum_eq_zero]; intro dlam dmu hz hsum
    have hdmu : dmu = 0 := funext fun j ↦ hz j (hact j)
    rw [hdmu, Fin.sum_univ_two, hdh0, hdh1] at hsum
    refine ⟨funext fun i ↦ ?_, hdmu⟩
    fin_cases i
    · simpa using congr_arg (fun L : StrongDual ℝ (Euc 3) ↦ L (eUnit3 1)) hsum
    · simpa using congr_arg (fun L : StrongDual ℝ (Euc 3) ↦ L (eUnit3 2)) hsum
  · rw [mem_leConStrongActiveKernel_iff] at hq
    have h1 : q 1 = 0 := by simpa [hdh0] using hq.1 0
    have h2 : q 2 = 0 := by simpa [hdh1] using hq.1 1
    exact hss q h1 h2 hne

private lemma ce1B_coord0_kkt_ssosc {Jfun : Euc 3 × Euc 1 → ℝ} {p₀ p₁ p₂ : ℝ → ℝ} {w0 : ℝ}
    (hJ : ∀ y : Euc 3, Jfun (y, vec1 1) = p₀ (y 0) + (5 / 4 : ℝ) * y 1 ^ 2 + (15 / 4 : ℝ) * y 2 ^ 2)
    (hp₀ : ∀ s, HasDerivAt p₀ (p₁ s) s) (hp₁ : ∀ s, HasDerivAt p₁ (p₂ s) s)
    (hw0 : |w0| < 2) (hp1w : p₁ w0 = 0) (hp2w : 0 < p₂ w0) :
    ∃ w lam mu, IsLeConKKTPoint Jfun ce1BH ce1BG w lam mu (vec1 1) ∧
      HasLeConLICQ ce1BH ce1BG w (vec1 1) ∧
      HasLeConStrictComplementarity ce1BG w mu (vec1 1) ∧
      HasLeConSSOSC Jfun ce1BH ce1BG w lam mu (vec1 1) ∧ w 0 = w0 := by
  let w : Euc 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![w0, 1 / 2, 1 / 2]
  have hw_c0 : w 0 = w0 := rfl; have hw_c1 : w 1 = 1 / 2 := rfl; have hw_c2 : w 2 = 1 / 2 := rfl
  have hJeq : (fun y : Euc 3 ↦ Jfun (y, vec1 1)) =
      fun y ↦ p₀ (y 0) + (5 / 4 : ℝ) * y 1 ^ 2 + (15 / 4 : ℝ) * y 2 ^ 2 := funext hJ
  have hfd_J : ∀ y : Euc 3, HasFDerivAt (fun z : Euc 3 ↦ Jfun (z, vec1 1))
      (p₁ (y 0) • proj3 0 + ((5 / 2 : ℝ) * y 1) • proj3 1 +
        ((15 / 2 : ℝ) * y 2) • proj3 2) y := fun y ↦ by
    rw [hJeq]
    have d0 := (hp₀ (y 0)).hasFDerivAt.comp y (proj3 0).hasFDerivAt
    have d1 := (((proj3 1).hasFDerivAt (x := y)).pow 2).const_mul (5 / 4 : ℝ)
    have d2 := (((proj3 2).hasFDerivAt (x := y)).pow 2).const_mul (15 / 4 : ℝ)
    refine ((d0.add d1).add d2).congr_fderiv ?_; ext v; simp; ring
  have hdJ_w : fderiv ℝ (fun z : Euc 3 ↦ Jfun (z, vec1 1)) w =
      (5 / 4 : ℝ) • proj3 1 + (15 / 4 : ℝ) • proj3 2 := by
    rw [(hfd_J w).fderiv]; ext v; simp [hw_c0, hw_c1, hw_c2, hp1w]; ring
  let lam1 : ℝ := 5 / 4; let lam2 : ℝ := 15 / 4
  refine ce1B_kkt_common hw0 hdJ_w fun q hq1 hq2 hne ↦ ?_
  let L : Euc 3 → ℝ := fun z ↦ leConLagrangian Jfun ce1BH ce1BG z ![-lam1, -lam2] 0 (vec1 1)
  have hLeq : L = fun z ↦ Jfun (z, vec1 1) - lam1 * (z 1 - 1 / 2) -
      lam2 * (z 2 - 1 / 2) := funext fun z ↦ by
    simp [L, leConLagrangian_apply, Fin.sum_univ_two, ce1BH, lam1, lam2]; ring
  have hfd_L : ∀ y : Euc 3, HasFDerivAt L (p₁ (y 0) • proj3 0 +
      ((5 / 2 : ℝ) * y 1 - lam1) • proj3 1 + ((15 / 2 : ℝ) * y 2 - lam2) • proj3 2) y := fun y ↦ by
    rw [hLeq]
    have d1 := (((proj3 1).hasFDerivAt (x := y)).sub_const (1 / 2 : ℝ)).const_mul lam1
    have d2 := (((proj3 2).hasFDerivAt (x := y)).sub_const (1 / 2 : ℝ)).const_mul lam2
    refine (((hfd_J y).sub d1).sub d2).congr_fderiv ?_; ext v; simp; ring
  have hfL_eq : fderiv ℝ L = fun y : Euc 3 ↦ p₁ (y 0) • proj3 0 +
      ((5 / 2 : ℝ) * y 1 - lam1) • proj3 1 + ((15 / 2 : ℝ) * y 2 - lam2) • proj3 2 :=
    funext fun y ↦ (hfd_L y).fderiv
  have hp1_w : HasDerivAt p₁ (p₂ w0) (w 0) := hw_c0.symm ▸ hp₁ w0
  have hdp0 : HasFDerivAt (fun y : Euc 3 ↦ p₁ (y 0)) (p₂ w0 • proj3 0) w :=
    (hp1_w.hasFDerivAt.comp w (proj3 0).hasFDerivAt).congr_fderiv (by ext v; simp [mul_comm])
  have hdp1 : HasFDerivAt (fun y : Euc 3 ↦ (5 / 2 : ℝ) * y 1 - lam1)
      ((5 / 2 : ℝ) • proj3 1) w :=
    (((proj3 1).hasFDerivAt.const_mul (5 / 2 : ℝ)).sub_const _).congr_fderiv (by ext v; simp)
  have hdp2 : HasFDerivAt (fun y : Euc 3 ↦ (15 / 2 : ℝ) * y 2 - lam2)
      ((15 / 2 : ℝ) • proj3 2) w :=
    (((proj3 2).hasFDerivAt.const_mul (15 / 2 : ℝ)).sub_const _).congr_fderiv (by ext v; simp)
  have hfd2 : HasFDerivAt (fderiv ℝ L)
      (((p₂ w0 • proj3 0).smulRight (proj3 0) +
        ((5 / 2 : ℝ) • proj3 1).smulRight (proj3 1)) +
        ((15 / 2 : ℝ) • proj3 2).smulRight (proj3 2)) w := by
    rw [hfL_eq]
    exact ((hdp0.smul_const (proj3 0)).add (hdp1.smul_const (proj3 1))).add
      (hdp2.smul_const (proj3 2))
  have hsec : leConLagrangianSecondDeriv Jfun ce1BH ce1BG w ![-lam1, -lam2] 0 (vec1 1) q q =
      p₂ w0 * q 0 ^ 2 := by
    rw [leConLagrangianSecondDeriv_apply]
    change (fderiv ℝ (fderiv ℝ L) w) q q = p₂ w0 * q 0 ^ 2
    rw [hfd2.fderiv]; simp [hq1, hq2]; ring
  have hq0 : q 0 ≠ 0 := fun h0 ↦ hne (by ext i; fin_cases i <;> assumption)
  rw [hsec]; exact mul_pos hp2w (sq_pos_of_ne_zero hq0)

private lemma ce1B_for_delta {Ls δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    (hδ_Ls : Ls * δ < 1 / 2) :
    ∃ (P : MultiStageMPCProblem (Fin 2) (Fin 2) 1 1 1) (plant : UncertainPlant 1 1 1)
      (ℓ : Euc 1 → Euc 1 → Euc 1 → ℝ) (ψ : Euc 1 → Euc 1 → ℝ) (Xf : Set (Euc 1)) (d₀ : Euc 1)
      (κ_s κ_f : Euc 1 → Euc 1) (α_p α_q α_pψ α_qψ : ℝ → ℝ)
      (Jms Jnom : Euc 3 × Euc 1 → ℝ) (h : Fin 2 → Euc 3 × Euc 1 → ℝ)
      (g : Fin 6 → Euc 3 × Euc 1 → ℝ) (x₀ : Euc 1),
      (∀ c, P.plant c = plant) ∧ (∀ c, P.stageCost c = ℓ) ∧ (∀ c, P.terminalCost c = ψ) ∧
      (∀ c, P.terminalSet c = Xf) ∧ d₀ ∈ range P.tree.disturbanceParam ∧
      ContDiff ℝ ⊤ (fun p : Euc 1 × Euc 1 × Euc 1 ↦ plant.dynamics p.1 p.2.1 p.2.2) ∧
      ContDiff ℝ ⊤ (fun p : Euc 1 × Euc 1 × Euc 1 ↦ ℓ p.1 p.2.1 p.2.2) ∧
      ContDiff ℝ ⊤ (fun p : Euc 1 × Euc 1 ↦ ψ p.1 p.2) ∧
      Convex ℝ plant.stateSet ∧ IsCompact plant.stateSet ∧ (0 : Euc 1) ∈ interior plant.stateSet ∧
      Convex ℝ plant.inputSet ∧ IsCompact plant.inputSet ∧ (0 : Euc 1) ∈ interior plant.inputSet ∧
      Convex ℝ Xf ∧ IsCompact Xf ∧ (0 : Euc 1) ∈ interior Xf ∧
      StageCostProperty plant ℓ P.tree.disturbanceParam d₀ κ_s α_p α_q id ∧
      TerminalConditionsAssumption plant ℓ ψ P.tree.disturbanceParam d₀ (fun _ ↦ Xf) Xf κ_f
        α_pψ α_qψ id ∧
      x₀ ∈ plant.stateSet ∧ 1 ∈ feasibleHorizons P 1 1 x₀ ∧
      1 ∈ feasibleHorizons (P.nominalEquivalent d₀) 1 1 x₀ ∧
      (∃ w lam mu, IsLeConKKTPoint Jms h g w lam mu x₀ ∧ HasLeConLICQ h g w x₀ ∧
        HasLeConStrictComplementarity g w mu x₀ ∧ HasLeConSSOSC Jms h g w lam mu x₀ ∧
        w 0 = (adaptiveFeedback P 1 x₀) 0) ∧
      (∃ w lam mu, IsLeConKKTPoint Jnom h g w lam mu x₀ ∧ HasLeConLICQ h g w x₀ ∧
        HasLeConStrictComplementarity g w mu x₀ ∧ HasLeConSSOSC Jnom h g w lam mu x₀ ∧
        w 0 = (adaptiveFeedback (P.nominalEquivalent d₀) 1 x₀) 0) ∧
      Ls * disturbanceDiameter P.tree.disturbanceParam <
        ‖adaptiveFeedback P 1 x₀ - adaptiveFeedback (P.nominalEquivalent d₀) 1 x₀‖ := by
  let κ_s : Euc 1 → Euc 1 := id; let κ_f : Euc 1 → Euc 1 := fun _ ↦ 0
  have hdyn_cd : ContDiff ℝ ⊤
      (fun p : Euc 1 × Euc 1 × Euc 1 ↦ ce1BPlant.dynamics p.1 p.2.1 p.2.2) :=
    (contDiff_const (c := (1 / 2 : ℝ))).smul contDiff_fst
  have hℓ_cd : ContDiff ℝ ⊤
      (fun p : Euc 1 × Euc 1 × Euc 1 ↦ ce1BStageCost δ p.1 p.2.1 p.2.2) := by
    have px : ContDiff ℝ ⊤ (fun p : Euc 1 × Euc 1 × Euc 1 ↦ p.1 0) :=
      proj1.contDiff.comp contDiff_fst
    have pu : ContDiff ℝ ⊤ (fun p : Euc 1 × Euc 1 × Euc 1 ↦ p.2.1 0) :=
      proj1.contDiff.comp (contDiff_fst.comp contDiff_snd)
    have pd : ContDiff ℝ ⊤ (fun p : Euc 1 × Euc 1 × Euc 1 ↦ p.2.2 0) :=
      proj1.contDiff.comp (contDiff_snd.comp contDiff_snd)
    exact (((contDiff_const.mul (px.pow 2)).add ((px.pow 2).mul
      (((pu.pow 2).sub contDiff_const).pow 2))).add (contDiff_const.mul ((pu.sub px).pow 2))).add
      ((pd.mul px).mul pu)
  have hψ_cd : ContDiff ℝ ⊤ (fun p : Euc 1 × Euc 1 ↦ ce1BTermCost p.1 p.2) := by
    have heq : (fun p : Euc 1 × Euc 1 ↦ ce1BTermCost p.1 p.2) = fun p ↦ 5 * p.1 0 ^ 2 :=
      funext fun p ↦ by simp [ce1BTermCost, norm_euc1, sq_abs]
    rw [heq]; exact contDiff_const.mul ((proj1.contDiff.comp contDiff_fst).pow 2)
  have hs : StageCostProperty ce1BPlant (ce1BStageCost δ) (ce1BTree δ).disturbanceParam 0 κ_s
      (fun s ↦ s ^ 2) (fun s ↦ 5 * s ^ 2) id := by
    refine ⟨ODE.isClassKInf_pow two_ne_zero,
      (ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num),
      ODE.isClassK_id, fun x hx ↦ ?_, fun x _ u _ r ↦ ?_, fun x hx r ↦ ?_⟩
    · have h1 : ‖x‖ ≤ 3 / 2 := by simpa [ce1BPlant, mem_closedBall, dist_zero_right] using hx
      simpa [ce1BPlant, κ_s, mem_closedBall, dist_zero_right] using h1.trans (by norm_num)
    · have hd0 : 0 ≤ ((ce1BTree δ).disturbanceParam r) 0 ∧
          ((ce1BTree δ).disturbanceParam r) 0 ≤ δ := by
        fin_cases r <;> simp [ce1BTree, hδ_pos.le]
      have hd_abs : |((ce1BTree δ).disturbanceParam r) 0| ≤ δ := abs_le.mpr ⟨by linarith, hd0.2⟩
      have htri : |x 0 * u 0| ≤ |x 0| * |u 0 - x 0| + x 0 ^ 2 := by
        rw [abs_mul]; calc |x 0| * |u 0| ≤ |x 0| * (|u 0 - x 0| + |x 0|) :=
              mul_le_mul_of_nonneg_left (by simpa using abs_add_le (u 0 - x 0) (x 0)) (abs_nonneg _)
          _ = |x 0| * |u 0 - x 0| + x 0 ^ 2 := by rw [mul_add, abs_mul_abs_self, sq]
      have hcs : δ * (|x 0| * |u 0 - x 0|) ≤ (δ / 4) * (u 0 - x 0) ^ 2 + δ * x 0 ^ 2 := by
        have hsq : 0 ≤ (δ / 4) * (|u 0 - x 0| - 2 * |x 0|) ^ 2 := by positivity
        nlinarith [sq_abs (u 0 - x 0), sq_abs (x 0)]
      have hcross : -δ * (|x 0| * |u 0 - x 0| + x 0 ^ 2) ≤
          ((ce1BTree δ).disturbanceParam r) 0 * x 0 * u 0 := by
        have h1 := neg_abs_le (((ce1BTree δ).disturbanceParam r) 0 * x 0 * u 0)
        rw [mul_assoc, abs_mul] at h1
        nlinarith [mul_le_mul hd_abs htri (abs_nonneg _) hδ_pos.le]
      dsimp only [ce1BStageCost]; rw [norm_euc1, sq_abs]
      nlinarith [sq_nonneg (x 0 * (u 0 ^ 2 - 1)), sq_nonneg (x 0)]
    · have hx3 : |x 0| ≤ 3 / 2 := by
        simpa [ce1BPlant, mem_closedBall, dist_zero_right, norm_euc1] using hx
      have hsq : x 0 ^ 2 ≤ 9 / 4 := by rw [← sq_abs (x 0)]; nlinarith [abs_nonneg (x 0)]
      have hquart : (x 0 ^ 2 - 1) ^ 2 ≤ 2 := by nlinarith
      have hd0 : ((ce1BTree δ).disturbanceParam r) 0 ≤ 1 / 4 := by
        fin_cases r <;> simp [ce1BTree]; linarith
      dsimp only [ce1BStageCost, κ_s, id_eq]; rw [norm_euc1, sq_abs]
      nlinarith [sq_nonneg (x 0), norm_nonneg ((ce1BTree δ).disturbanceParam r - 0)]
  have ht : TerminalConditionsAssumption ce1BPlant (ce1BStageCost δ) ce1BTermCost
      (ce1BTree δ).disturbanceParam 0 (fun _ ↦ ce1BXf) ce1BXf κ_f (fun s ↦ 5 * s ^ 2)
      (fun s ↦ 5 * s ^ 2) id :=
    ⟨(iInter_const ce1BXf).symm, fun _ _ ↦ by simp [ce1BPlant, κ_f], fun x hx _ ↦ by
      have h1 : ‖x‖ ≤ 1 := by simpa [ce1BXf, mem_closedBall, dist_zero_right] using hx
      simpa [ce1BPlant, κ_f, ce1BXf, mem_closedBall, dist_zero_right, norm_smul] using by linarith,
    fun x hx ↦ by
      have h1 : ‖x‖ ≤ 1 := by simpa [ce1BXf, mem_closedBall, dist_zero_right] using hx
      simpa [ce1BPlant, mem_closedBall, dist_zero_right] using h1.trans (by norm_num),
    isCompact_closedBall 0 1, interior_maximal ball_subset_closedBall isOpen_ball
      (mem_ball_self zero_lt_one),
    (ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num),
    (ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num), ODE.isClassK_id,
    fun _ _ _ ↦ by simp [ce1BTermCost],
    fun _ _ r ↦ by
      dsimp [ce1BTermCost]; linarith [norm_nonneg ((ce1BTree δ).disturbanceParam r - 0)],
    fun x _ _ ↦ by
      have hhalf : ‖(1 / 2 : ℝ) • x‖ ^ 2 = (1 / 4 : ℝ) * x 0 ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num, norm_euc1, mul_pow,
          sq_abs]; ring
      dsimp only [ce1BPlant, ce1BTermCost, ce1BStageCost, κ_f]
      rw [hhalf, show ‖x‖ ^ 2 = x 0 ^ 2 by rw [norm_euc1, sq_abs]]
      simp only [PiLp.zero_apply, zero_sub, neg_sq, mul_zero]
      nlinarith [sq_nonneg (x 0)]⟩
  have hx₀_mem : vec1 1 ∈ ce1BPlant.stateSet := by
    simp [ce1BPlant, mem_closedBall, dist_zero_right, norm_vec1]; norm_num
  have hΦP_obj : ∀ z ν, IsMultiStageFeasible ((ce1BP δ).withHorizon 1) (vec1 1) z ν →
      multiStageObjective ((ce1BP δ).withHorizon 1) z ν = ce1BPhi δ (ν 0 0 0) := fun z ν hf ↦ by
    have p := (isMultiStageFeasible_iff _ _ _ _).mp hf
    have hz0 : ∀ c, z c 0 = vec1 1 := p.2.2.1
    have hnac : ν 1 0 = ν 0 0 := p.2.2.2.1 1 0 0 (by simp [ce1BP]) (by rw [hz0 1, hz0 0])
    have hz1 : ∀ c, z c 1 = vec1 (1 / 2) := fun c ↦ by
      rw [p.2.1 c 0 (by simp [ce1BP]), MultiStageMPCProblem.withHorizon_plant,
        show (ce1BP δ).plant c = ce1BPlant from rfl, hz0 c]
      ext k; fin_cases k; simp [ce1BPlant]
    rw [multiStageObjective_of_pos (by simp [ce1BP])]
    simp only [ce1BP, MultiStageMPCProblem.ofPlant_tree, MultiStageMPCProblem.ofPlant_terminalCost,
      MultiStageMPCProblem.ofPlant_stageCost, MultiStageMPCProblem.withHorizon_horizon,
      MultiStageMPCProblem.withHorizon_terminalCost, MultiStageMPCProblem.withHorizon_stageCost,
      MultiStageMPCProblem.withHorizon_tree, Fin.sum_univ_two, Finset.sum_range_one, ce1BTree,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hz0 0, hz0 1, hz1 0, hz1 1, hnac]
    simp [ce1BStageCost, ce1BTermCost, norm_vec1, ce1BPhi]; ring
  have hΦP_outside : ∀ u, u ∉ Ioo (-5 / 4 : ℝ) (-3 / 4) → ce1BPhi δ (-1) < ce1BPhi δ u :=
    fun u hu ↦ by
      have hdiff : ce1BPhi δ u - ce1BPhi δ (-1) = (u ^ 2 - 1) ^ 2 + (δ / 4) * (u ^ 2 + u) := by
        dsimp only [ce1BPhi]; ring
      rcases lt_or_ge (-5 / 4 : ℝ) u with h1 | h1
      · have h2 : -3 / 4 ≤ u := by_contra fun hn ↦ hu ⟨h1, not_le.mp hn⟩
        rcases le_or_gt u 0 with h0 | h0
        · have hsq1 : u ^ 2 ≤ 9 / 16 := by nlinarith
          have hsq : (49 / 256 : ℝ) ≤ (u ^ 2 - 1) ^ 2 := by nlinarith
          have hu2 : (-1 / 4 : ℝ) ≤ u ^ 2 + u := by nlinarith [sq_nonneg (u + 1 / 2)]
          nlinarith
        · rcases le_or_gt u (1 / 2) with hhalf | hhalf
          · have hsq1 : u ^ 2 ≤ 1 / 4 := by nlinarith
            have hsq : (9 / 16 : ℝ) ≤ (u ^ 2 - 1) ^ 2 := by nlinarith
            have hu2 : 0 ≤ u ^ 2 + u := by nlinarith
            nlinarith
          · have hu2 : 3 / 4 < u ^ 2 + u := by nlinarith
            nlinarith [sq_nonneg (u ^ 2 - 1)]
      · have hu2 : 5 / 16 ≤ u ^ 2 + u := by nlinarith
        nlinarith [sq_nonneg (u ^ 2 - 1)]
  have hΦP_cd : ContDiff ℝ 2 (ce1BPhi δ) :=
    (((contDiff_const.add (((contDiff_id.pow 2).sub contDiff_const).pow 2)).add
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))).add
      (contDiff_const.mul contDiff_id))
  obtain ⟨uStar, huStar_mem, huStar_min⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_isMinOn
    ⟨-1, by norm_num, by norm_num⟩ hΦP_cd.continuous.continuousOn
  have huStar_int : uStar ∈ Ioo (-5 / 4 : ℝ) (-3 / 4) := by
    by_contra hnot
    exact (hΦP_outside uStar hnot).not_ge (huStar_min ⟨by norm_num, by norm_num⟩)
  have hΦP_deriv : ∀ u, HasDerivAt (ce1BPhi δ)
      (4 * u * (u ^ 2 - 1) + (δ / 2) * (u - 1) + 3 * δ / 4) u := fun u ↦ by
    have h1 := ((hasDerivAt_pow 2 u).sub_const (1 : ℝ)).pow 2
    have h2 := ((hasDerivAt_id u).sub_const (1 : ℝ)).pow 2 |>.const_mul (δ / 4)
    have h3 := (hasDerivAt_id u).const_mul (3 * δ / 4)
    have heq : ce1BPhi δ = fun t ↦
        13 / 4 + (t ^ 2 - 1) ^ 2 + (δ / 4) * (t - 1) ^ 2 + (3 * δ / 4) * t := rfl
    rw [heq]
    refine (((hasDerivAt_const u (13 / 4 : ℝ)).add h1).add h2).add h3 |>.congr_deriv ?_
    simp only [id_eq]; ring
  have hmkFeasP : ∀ u ∈ Icc (-2 : ℝ) 2, IsMultiStageFeasible ((ce1BP δ).withHorizon 1) (vec1 1)
      (ce1BMkFeasP u).1 (ce1BMkFeasP u).2 := fun u hu ↦
    (isMultiStageFeasible_iff _ _ _ _).mpr ⟨by simp [ce1BP], fun _ i hi ↦ by
      have hi0 : i = 0 := by simp [ce1BP] at hi; omega
      subst hi0; ext k; fin_cases k; simp [ce1BP, ce1BPlant, ce1BMkFeasP],
    fun _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, fun _ i hi ↦ by
      simp only [MultiStageMPCProblem.withHorizon_horizon] at hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simpa [ce1BMkFeasP, ce1BP, ce1BPlant] using hx₀_mem
      · simp [ce1BP, ce1BPlant, ce1BMkFeasP, mem_closedBall, dist_zero_right, norm_vec1]; norm_num,
    fun _ _ _ ↦ by
      simp only [ce1BP, MultiStageMPCProblem.withHorizon_plant, MultiStageMPCProblem.ofPlant_plant,
        ce1BPlant, ce1BMkFeasP, mem_closedBall, dist_zero_right, norm_vec1]
      exact abs_le.mpr hu,
    fun c _ _ ↦ ⟨⟨c, by fin_cases c <;> simp [ce1BP, ce1BTree]⟩, by
      fin_cases c <;> simp [ce1BP, ce1BPlant, ce1BTree, mem_closedBall, dist_zero_right, norm_vec1,
        abs_of_pos hδ_pos]; linarith⟩,
    fun _ ↦ by
      simp [ce1BP, ce1BXf, ce1BMkFeasP, mem_closedBall, dist_zero_right, norm_vec1]; norm_num⟩
  have hoptP : IsMultiStageOptimal ((ce1BP δ).withHorizon 1) (vec1 1)
      (ce1BMkFeasP uStar).1 (ce1BMkFeasP uStar).2 :=
    isMultiStageOptimal_of_le (hmkFeasP uStar huStar_mem) fun z ν hf ↦ by
      rw [hΦP_obj z ν hf, hΦP_obj _ _ (hmkFeasP uStar huStar_mem)]
      have hu_mem : ν 0 0 0 ∈ Icc (-2 : ℝ) 2 := abs_le.mp (by
        simpa [ce1BP, ce1BPlant, mem_closedBall, dist_zero_right, norm_euc1] using
          ((isMultiStageFeasible_iff _ _ _ _).mp hf).2.2.2.2.2.1 0 0 (by simp [ce1BP]))
      exact huStar_min hu_mem
  have hfbP_mem : (adaptiveFeedback (ce1BP δ) 1 (vec1 1)) 0 ∈ Ioo (-5 / 4 : ℝ) (-3 / 4) := by
    obtain ⟨z', ν', hopt', hfb'⟩ := adaptiveFeedback_spec ⟨_, _, hoptP⟩
    have hobj_u := hΦP_obj _ _ (hmkFeasP uStar huStar_mem)
    simp only [ce1BMkFeasP, vec1_zero] at hobj_u
    have hobj' : ce1BPhi δ (ν' 0 0 0) = ce1BPhi δ uStar := by
      rw [← hΦP_obj z' ν' ((isMultiStageOptimal_iff _ _ _ _).mp hopt').1, ← hobj_u]
      exact ((isMultiStageOptimal_iff _ _ _ _).mp hopt').2.trans
        ((isMultiStageOptimal_iff _ _ _ _).mp hoptP).2.symm
    have h_m1 : ce1BPhi δ uStar ≤ ce1BPhi δ (-1) := huStar_min ⟨by norm_num, by norm_num⟩
    rw [← hfb' 0]; by_contra hnot
    linarith only [hΦP_outside (ν' 0 0 0) hnot, h_m1, hobj']
  have hoptNom : IsMultiStageOptimal (((ce1BP δ).nominalEquivalent 0).withHorizon 1) (vec1 1)
      (ce1BMkFeasP 1).1 (ce1BMkFeasP 1).2 := by
    refine isMultiStageOptimal_of_le ?_ fun z ν hf ↦ ?_
    · exact (isMultiStageFeasible_iff _ _ _ _).mpr ⟨by simp [ce1BP], fun _ i hi ↦ by
        have hi0 : i = 0 := by simp [ce1BP] at hi; omega
        subst hi0; ext k; fin_cases k; simp [ce1BP, ce1BPlant, ce1BMkFeasP],
      fun _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, fun _ i hi ↦ by
        simp only [MultiStageMPCProblem.withHorizon_horizon] at hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · simpa [ce1BMkFeasP, ce1BP, ce1BPlant] using hx₀_mem
        · simp [ce1BP, ce1BPlant, ce1BMkFeasP, mem_closedBall, dist_zero_right, norm_vec1]
          norm_num,
      fun _ _ _ ↦ by
        simp [ce1BP, ce1BPlant, ce1BMkFeasP, mem_closedBall, dist_zero_right, norm_vec1],
      fun _ _ _ ↦ ⟨⟨0, rfl⟩, by simp [ce1BP, ce1BPlant]⟩,
      fun _ ↦ by
        simp [ce1BP, ce1BXf, ce1BMkFeasP, mem_closedBall, dist_zero_right, norm_vec1]; norm_num⟩
    · have p := (isMultiStageFeasible_iff _ _ _ _).mp hf
      have hz0 : ∀ c, z c 0 = vec1 1 := p.2.2.1
      have hnac : ν 1 0 = ν 0 0 := p.2.2.2.1 1 0 0 (by simp [ce1BP]) (by rw [hz0 1, hz0 0])
      have hz1 : ∀ c, z c 1 = vec1 (1 / 2) := fun c ↦ by
        rw [p.2.1 c 0 (by simp [ce1BP])]; ext k; fin_cases k; simp [ce1BP, ce1BPlant, hz0 c]
      rw [multiStageObjective_of_pos (by simp [ce1BP]),
        multiStageObjective_of_pos (by simp [ce1BP])]
      simp only [ce1BP, MultiStageMPCProblem.withHorizon_horizon,
        MultiStageMPCProblem.withHorizon_terminalCost, MultiStageMPCProblem.withHorizon_stageCost,
        MultiStageMPCProblem.withHorizon_tree, MultiStageMPCProblem.nominalEquivalent_terminalCost,
        MultiStageMPCProblem.nominalEquivalent_stageCost,
        MultiStageMPCProblem.nominalEquivalent_tree, MultiStageMPCProblem.ofPlant_terminalCost,
        MultiStageMPCProblem.ofPlant_stageCost, MultiStageMPCProblem.ofPlant_tree, Fin.sum_univ_two,
        Finset.sum_range_one, ce1BTree, Matrix.cons_val_zero, Matrix.cons_val_one,
        ScenarioTree.withNominalDisturbance_weight,
        ScenarioTree.withNominalDisturbance_scenarioDisturbance]
      rw [hz0 0, hz0 1, hz1 0, hz1 1, hnac]
      have h1 : 0 ≤ (δ / 4) * (ν 0 0 0 - 1) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
      have h2 : 0 ≤ (ν 0 0 0 ^ 2 - 1) ^ 2 := sq_nonneg _
      have hobj_simp : (13 / 4 : ℝ) ≤
          13 / 4 + (ν 0 0 0 ^ 2 - 1) ^ 2 + (δ / 4) * (ν 0 0 0 - 1) ^ 2 := by
        linarith only [h1, h2]
      dsimp only [ce1BMkFeasP, ce1BStageCost, ce1BTermCost]
      simp only [↓reduceIte, one_ne_zero, norm_vec1, vec1_zero, PiLp.zero_apply]
      nlinarith [h1, h2, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
  have hfbNom : adaptiveFeedback ((ce1BP δ).nominalEquivalent 0) 1 (vec1 1) = vec1 1 := by
    obtain ⟨z', ν', hopt', hfb'⟩ := adaptiveFeedback_spec ⟨_, _, hoptNom⟩
    have p := (isMultiStageFeasible_iff _ _ _ _).mp ((isMultiStageOptimal_iff _ _ _ _).mp hopt').1
    have hobj_eq : multiStageObjective (((ce1BP δ).nominalEquivalent 0).withHorizon 1) z' ν' =
        multiStageObjective (((ce1BP δ).nominalEquivalent 0).withHorizon 1)
          (ce1BMkFeasP 1).1 (ce1BMkFeasP 1).2 :=
      ((isMultiStageOptimal_iff _ _ _ _).mp hopt').2.trans
        ((isMultiStageOptimal_iff _ _ _ _).mp hoptNom).2.symm
    have hz0 : ∀ c, z' c 0 = vec1 1 := p.2.2.1
    have hnac : ν' 1 0 = ν' 0 0 := p.2.2.2.1 1 0 0 (by simp [ce1BP]) (by rw [hz0 1, hz0 0])
    have hz1 : ∀ c, z' c 1 = vec1 (1 / 2) := fun c ↦ by
      rw [p.2.1 c 0 (by simp [ce1BP])]; ext k; fin_cases k; simp [ce1BP, ce1BPlant, hz0 c]
    rw [multiStageObjective_of_pos (by simp [ce1BP]),
      multiStageObjective_of_pos (by simp [ce1BP])] at hobj_eq
    simp only [ce1BP, MultiStageMPCProblem.withHorizon_horizon,
      MultiStageMPCProblem.withHorizon_terminalCost, MultiStageMPCProblem.withHorizon_stageCost,
      MultiStageMPCProblem.withHorizon_tree, MultiStageMPCProblem.nominalEquivalent_terminalCost,
      MultiStageMPCProblem.nominalEquivalent_stageCost,
      MultiStageMPCProblem.nominalEquivalent_tree, MultiStageMPCProblem.ofPlant_terminalCost,
      MultiStageMPCProblem.ofPlant_stageCost, MultiStageMPCProblem.ofPlant_tree, Fin.sum_univ_two,
      Finset.sum_range_one, ce1BTree, Matrix.cons_val_zero, Matrix.cons_val_one,
      ScenarioTree.withNominalDisturbance_weight,
      ScenarioTree.withNominalDisturbance_scenarioDisturbance] at hobj_eq
    rw [hz0 0, hz0 1, hz1 0, hz1 1, hnac] at hobj_eq
    have hobj_simp : (13 / 4 : ℝ) + (ν' 0 0 0 ^ 2 - 1) ^ 2 + (δ / 4) * (ν' 0 0 0 - 1) ^ 2 =
        13 / 4 := by
      have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      have heq := hobj_eq
      dsimp only [ce1BMkFeasP, ce1BStageCost, ce1BTermCost] at heq
      simp only [↓reduceIte, one_ne_zero, norm_vec1, vec1_zero, PiLp.zero_apply, hhalf] at heq
      linarith only [heq]
    have hmul_le : (δ / 4) * (ν' 0 0 0 - 1) ^ 2 ≤ 0 := by
      linarith only [hobj_simp, sq_nonneg (ν' 0 0 0 ^ 2 - 1)]
    have hsq : (ν' 0 0 0 - 1) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hmul_le (by positivity)
    have hu1 : ν' 0 0 0 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    rw [← hfb' 0]; ext k; fin_cases k; simp [hu1]
  have hfbP_d0 : 4 * (adaptiveFeedback (ce1BP δ) 1 (vec1 1) 0) *
      ((adaptiveFeedback (ce1BP δ) 1 (vec1 1) 0) ^ 2 - 1) +
      (δ / 2) * (adaptiveFeedback (ce1BP δ) 1 (vec1 1) 0 - 1) + 3 * δ / 4 = 0 := by
    obtain ⟨z', ν', hopt', hfb'⟩ := adaptiveFeedback_spec ⟨_, _, hoptP⟩
    have hu_eq : ν' 0 0 0 = adaptiveFeedback (ce1BP δ) 1 (vec1 1) 0 := by rw [← hfb' 0]
    have hmin' : IsMinOn (ce1BPhi δ) (Icc (-2) 2) (adaptiveFeedback (ce1BP δ) 1 (vec1 1) 0) :=
      fun u hu ↦ by
        change ce1BPhi δ (adaptiveFeedback (ce1BP δ) 1 (vec1 1) 0) ≤ ce1BPhi δ u
        have hobj_u := hΦP_obj _ _ (hmkFeasP u hu)
        simp only [ce1BMkFeasP, vec1_zero] at hobj_u
        rw [← hobj_u, ← hu_eq, ← hΦP_obj z' ν' ((isMultiStageOptimal_iff _ _ _ _).mp hopt').1]
        exact ((isMultiStageOptimal_iff _ _ _ _).mp hopt').2 ▸ multiStageValue_le (hmkFeasP u hu)
          ⟨ce1BPhi δ uStar, fun _ ⟨z, ν, hf, hv⟩ ↦ hv ▸ (hΦP_obj z ν hf).symm ▸ huStar_min
            (abs_le.mp (by
              simpa [ce1BP, ce1BPlant, mem_closedBall, dist_zero_right, norm_euc1] using
                ((isMultiStageFeasible_iff _ _ _ _).mp hf).2.2.2.2.2.1 0 0 (by simp [ce1BP])))⟩
    have hlmin : IsLocalMin (ce1BPhi δ) (adaptiveFeedback (ce1BP δ) 1 (vec1 1) 0) :=
      hmin'.isLocalMin (Icc_mem_nhds (by linarith [hfbP_mem.1]) (by linarith [hfbP_mem.2]))
    exact (hΦP_deriv _).unique (hlmin.deriv_eq_zero ▸ (hΦP_deriv _).differentiableAt.hasDerivAt)
  let pms₀ : ℝ → ℝ := fun u ↦ ce1BPhi δ u - 5 / 4
  let pms₁ : ℝ → ℝ := fun u ↦ 4 * u * (u ^ 2 - 1) + (δ / 2) * (u - 1) + 3 * δ / 4
  let pms₂ : ℝ → ℝ := fun u ↦ 4 * (3 * u ^ 2 - 1) + δ / 2
  have hms_kkt : ∃ w lam mu, IsLeConKKTPoint (ce1BJms δ) ce1BH ce1BG w lam mu (vec1 1) ∧
      HasLeConLICQ ce1BH ce1BG w (vec1 1) ∧
      HasLeConStrictComplementarity ce1BG w mu (vec1 1) ∧
      HasLeConSSOSC (ce1BJms δ) ce1BH ce1BG w lam mu (vec1 1) ∧
      w 0 = (adaptiveFeedback (ce1BP δ) 1 (vec1 1)) 0 := by
    refine ce1B_coord0_kkt_ssosc (p₀ := pms₀) (p₁ := pms₁) (p₂ := pms₂) ?_
      (fun s ↦ (hΦP_deriv s).sub_const _) (fun s ↦ ?_)
      (abs_lt.mpr ⟨by linarith [hfbP_mem.1], by linarith [hfbP_mem.2]⟩) hfbP_d0
      (by dsimp [pms₂]; nlinarith [hfbP_mem.1, hfbP_mem.2, hδ_pos])
    · intro y; simp only [ce1BJms, ce1BStageCost, ce1BTermCost, vec1_zero, norm_vec1, sq_abs,
        PiLp.zero_apply, ce1BPhi, pms₀]; ring
    · dsimp only [pms₁, pms₂]
      refine (((((hasDerivAt_pow 3 s).const_mul 4).sub ((hasDerivAt_id s).const_mul 4)).add
        (((hasDerivAt_id s).sub_const 1).const_mul (δ / 2))).add
          (hasDerivAt_const s (3 * δ / 4))).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        simp only [id_eq, Pi.sub_apply, Pi.add_apply]; ring) |>.congr_deriv (by ring)
  let pnom₀ : ℝ → ℝ := fun u ↦ 2 + (u ^ 2 - 1) ^ 2 + (δ / 4) * (u - 1) ^ 2
  let pnom₁ : ℝ → ℝ := fun u ↦ 4 * u * (u ^ 2 - 1) + (δ / 2) * (u - 1)
  let pnom₂ : ℝ → ℝ := fun u ↦ 4 * (3 * u ^ 2 - 1) + δ / 2
  have hnom_kkt : ∃ w lam mu, IsLeConKKTPoint (ce1BJnom δ) ce1BH ce1BG w lam mu (vec1 1) ∧
      HasLeConLICQ ce1BH ce1BG w (vec1 1) ∧
      HasLeConStrictComplementarity ce1BG w mu (vec1 1) ∧
      HasLeConSSOSC (ce1BJnom δ) ce1BH ce1BG w lam mu (vec1 1) ∧
      w 0 = (adaptiveFeedback ((ce1BP δ).nominalEquivalent 0) 1 (vec1 1)) 0 := by
    rw [hfbNom, vec1_zero]
    refine ce1B_coord0_kkt_ssosc (p₀ := pnom₀) (p₁ := pnom₁) (p₂ := pnom₂) ?_
      (fun s ↦ ?_) (fun s ↦ ?_) (by norm_num) (by simp [pnom₁])
      (by dsimp [pnom₂]; linarith)
    · intro y; simp only [ce1BJnom, ce1BStageCost, ce1BTermCost, vec1_zero, norm_vec1, sq_abs,
        PiLp.zero_apply, pnom₀]; ring
    · dsimp only [pnom₀, pnom₁]
      exact (((hasDerivAt_const s (2 : ℝ)).add (((hasDerivAt_pow 2 s).sub_const 1).pow 2)).add
        ((((hasDerivAt_id s).sub_const 1).pow 2).const_mul (δ / 4))).congr_deriv
          (by simp only [id_eq]; ring)
    · dsimp only [pnom₁, pnom₂]
      refine ((((hasDerivAt_pow 3 s).const_mul 4).sub ((hasDerivAt_id s).const_mul 4)).add
        (((hasDerivAt_id s).sub_const 1).const_mul (δ / 2))).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by simp only [id_eq, Pi.sub_apply, Pi.add_apply]; ring)
          |>.congr_deriv (by ring)
  have hdiam : disturbanceDiameter (ce1BP δ).tree.disturbanceParam = δ := by
    refine le_antisymm ((disturbanceDiameter_le_iff _ hδ_pos.le).mpr fun r₁ r₂ ↦ ?_) ?_
    · fin_cases r₁ <;> fin_cases r₂ <;>
        simp [ce1BP, ce1BTree, norm_vec1, abs_of_pos hδ_pos, hδ_pos.le]
    · have h1 := norm_sub_le_disturbanceDiameter (ce1BP δ).tree.disturbanceParam 1 0
      simpa [ce1BP, ce1BTree, norm_vec1, abs_of_pos hδ_pos] using h1
  have hjump : Ls * disturbanceDiameter (ce1BP δ).tree.disturbanceParam <
      ‖adaptiveFeedback (ce1BP δ) 1 (vec1 1) -
        adaptiveFeedback ((ce1BP δ).nominalEquivalent 0) 1 (vec1 1)‖ := by
    rw [hdiam, hfbNom, norm_euc1]
    have hlt : 7 / 4 < |(adaptiveFeedback (ce1BP δ) 1 (vec1 1) - vec1 1) 0| := by
      simp only [PiLp.sub_apply, vec1_zero]
      rw [abs_of_neg (by linarith [hfbP_mem.2])]
      linarith [hfbP_mem.2]
    linarith
  exact ⟨ce1BP δ, ce1BPlant, ce1BStageCost δ, ce1BTermCost, ce1BXf, 0, κ_s, κ_f, fun s ↦ s ^ 2,
    fun s ↦ 5 * s ^ 2, fun s ↦ 5 * s ^ 2, fun s ↦ 5 * s ^ 2, ce1BJms δ, ce1BJnom δ, ce1BH,
    ce1BG, vec1 1, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, ⟨0, rfl⟩, hdyn_cd,
    hℓ_cd, hψ_cd, convex_closedBall 0 _, isCompact_closedBall 0 _,
    interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self (by norm_num)),
    convex_closedBall 0 _, isCompact_closedBall 0 _,
    interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self (by norm_num)),
    convex_closedBall 0 _, isCompact_closedBall 0 _,
    interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self zero_lt_one), hs, ht,
    hx₀_mem, (mem_feasibleHorizons_iff (ce1BP δ) 1 1 (vec1 1) 1).mpr
      ⟨(mem_admissibleHorizons_iff 1 1 1).mpr ⟨le_rfl, le_rfl⟩, _, _, hmkFeasP uStar huStar_mem⟩,
    (mem_feasibleHorizons_iff ((ce1BP δ).nominalEquivalent 0) 1 1 (vec1 1) 1).mpr
      ⟨(mem_admissibleHorizons_iff 1 1 1).mpr ⟨le_rfl, le_rfl⟩, _, _,
        ((isMultiStageOptimal_iff _ _ _ _).mp hoptNom).1⟩,
    hms_kkt, hnom_kkt, hjump⟩

/-- **Counterexample 1B (smooth convex-set basin jump)**: for every candidate feedback Lipschitz
constant $L_s > 0$, there is a $C^\infty$ convex-ball 1D two-scenario MPC problem satisfying
`StageCostProperty`, `TerminalConditionsAssumption`, and KKT, LICQ, SC, and SSOSC at both optimal
solutions, yet `‖adaptiveFeedback P 1 x - adaptiveFeedback (P.nominalEquivalent d₀) 1 x‖ > L_s Δd`
because multi-stage weighting tilts the global minimum between two separate wells of $\ell$. -/
theorem exists_smooth_licq_sc_ssosc_feedback_lipschitz_counterexample :
    ∀ Ls : ℝ, 0 < Ls →
      ∃ (P : MultiStageMPCProblem (Fin 2) (Fin 2) 1 1 1) (plant : UncertainPlant 1 1 1)
        (ℓ : Euc 1 → Euc 1 → Euc 1 → ℝ) (ψ : Euc 1 → Euc 1 → ℝ) (Xf : Set (Euc 1)) (d₀ : Euc 1)
        (κ_s κ_f : Euc 1 → Euc 1) (α_p α_q α_pψ α_qψ : ℝ → ℝ)
        (Jms Jnom : Euc 3 × Euc 1 → ℝ) (h : Fin 2 → Euc 3 × Euc 1 → ℝ)
        (g : Fin 6 → Euc 3 × Euc 1 → ℝ) (x₀ : Euc 1),
        (∀ c, P.plant c = plant) ∧ (∀ c, P.stageCost c = ℓ) ∧ (∀ c, P.terminalCost c = ψ) ∧
        (∀ c, P.terminalSet c = Xf) ∧ d₀ ∈ range P.tree.disturbanceParam ∧
        ContDiff ℝ ⊤ (fun p : Euc 1 × Euc 1 × Euc 1 ↦ plant.dynamics p.1 p.2.1 p.2.2) ∧
        ContDiff ℝ ⊤ (fun p : Euc 1 × Euc 1 × Euc 1 ↦ ℓ p.1 p.2.1 p.2.2) ∧
        ContDiff ℝ ⊤ (fun p : Euc 1 × Euc 1 ↦ ψ p.1 p.2) ∧
        Convex ℝ plant.stateSet ∧ IsCompact plant.stateSet ∧ (0 : Euc 1) ∈ interior plant.stateSet ∧
        Convex ℝ plant.inputSet ∧ IsCompact plant.inputSet ∧ (0 : Euc 1) ∈ interior plant.inputSet ∧
        Convex ℝ Xf ∧ IsCompact Xf ∧ (0 : Euc 1) ∈ interior Xf ∧
        StageCostProperty plant ℓ P.tree.disturbanceParam d₀ κ_s α_p α_q id ∧
        TerminalConditionsAssumption plant ℓ ψ P.tree.disturbanceParam d₀ (fun _ ↦ Xf) Xf κ_f
          α_pψ α_qψ id ∧
        x₀ ∈ plant.stateSet ∧ 1 ∈ feasibleHorizons P 1 1 x₀ ∧
        1 ∈ feasibleHorizons (P.nominalEquivalent d₀) 1 1 x₀ ∧
        (∃ w lam mu, IsLeConKKTPoint Jms h g w lam mu x₀ ∧ HasLeConLICQ h g w x₀ ∧
          HasLeConStrictComplementarity g w mu x₀ ∧ HasLeConSSOSC Jms h g w lam mu x₀ ∧
          w 0 = (adaptiveFeedback P 1 x₀) 0) ∧
        (∃ w lam mu, IsLeConKKTPoint Jnom h g w lam mu x₀ ∧ HasLeConLICQ h g w x₀ ∧
          HasLeConStrictComplementarity g w mu x₀ ∧ HasLeConSSOSC Jnom h g w lam mu x₀ ∧
          w 0 = (adaptiveFeedback (P.nominalEquivalent d₀) 1 x₀) 0) ∧
        Ls * disturbanceDiameter P.tree.disturbanceParam <
          ‖adaptiveFeedback P 1 x₀ - adaptiveFeedback (P.nominalEquivalent d₀) 1 x₀‖ := by
  intro Ls hLs
  let δ : ℝ := min (1 / 4) (1 / (2 * Ls + 2))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_Ls : Ls * δ < 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * Ls + 2) := min_le_right _ _
    calc Ls * δ ≤ Ls * (1 / (2 * Ls + 2)) := mul_le_mul_of_nonneg_left h1 hLs.le
      _ < 1 / 2 := by rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  exact ce1B_for_delta hδ_pos hδ_le hδ_Ls

private noncomputable def ce5Plant : UncertainPlant 1 1 1 :=
  { dynamics := fun _ _ _ ↦ 0, stateSet := closedBall 0 2, inputSet := closedBall 0 4,
    disturbanceSet := closedBall 0 1 }
private noncomputable def ce5ℓ (x u _ : Euc 1) : ℝ := ‖u - x‖ ^ 2
private noncomputable def ce5ψ (x _ : Euc 1) : ℝ := ‖x‖ ^ 2
private noncomputable def ce5Xf : Set (Euc 1) := closedBall 0 1
private noncomputable def ce5Γ : Set (Euc 1) := closedBall 0 2
private noncomputable def ce5Tree : ScenarioTree (Fin 1) (Fin 1) 1 :=
  { weight := fun _ ↦ 1, disturbanceParam := fun _ ↦ 0, scenarioDisturbance := fun _ _ ↦ 0,
    leafRealization := fun _ ↦ 0, robustHorizon := 1 }
private noncomputable def ce5P : MultiStageMPCProblem (Fin 1) (Fin 1) 1 1 1 :=
  MultiStageMPCProblem.ofPlant ce5Plant ce5ℓ ce5ψ (fun _ ↦ ce5Xf) ce5Tree 1
private noncomputable def ce5κs (x : Euc 1) : Euc 1 := (2 : ℝ) • x
private noncomputable def ce5κf : Euc 1 → Euc 1 := id
private noncomputable def ce5α (s : ℝ) : ℝ := s ^ 2
private noncomputable def ce5J (wp : Euc 2 × Euc 1) : ℝ := (wp.1 0 - wp.2 0) ^ 2 + wp.1 1 ^ 2
private noncomputable def ce5H (_ : Fin 1) (wp : Euc 2 × Euc 1) : ℝ := wp.1 1
private noncomputable def ce5G : Fin 4 → Euc 2 × Euc 1 → ℝ :=
  ![fun wp ↦ wp.1 0 - 4, fun wp ↦ -4 - wp.1 0, fun wp ↦ wp.1 1 - 1, fun wp ↦ -1 - wp.1 1]
private noncomputable def ce5WStar (p : Euc 1) : Euc 2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p 0, 0]

private lemma ce5_feas_opt {x : Euc 1} (hx : x ∈ ce5Γ) {N : ℕ} (hN : 1 ≤ N) :
    let z : Fin 1 → ℕ → Euc 1 := fun _ i ↦ if i = 0 then x else 0
    IsMultiStageFeasible (ce5P.withHorizon N) x z z ∧
      multiStageObjective (ce5P.withHorizon N) z z = 0 ∧
      (∀ z' ν', IsMultiStageFeasible (ce5P.withHorizon N) x z' ν' →
        0 ≤ multiStageObjective (ce5P.withHorizon N) z' ν') ∧
      adaptiveValue ce5P N x = 0 := by
  intro z
  have hx2 : ‖x‖ ≤ 2 := by simpa [ce5Γ, mem_closedBall, dist_zero_right] using hx
  have hf : IsMultiStageFeasible (ce5P.withHorizon N) x z z :=
    (isMultiStageFeasible_iff _ _ _ _).mpr ⟨by simp [ce5P]; omega, fun _ i _ ↦ by
      simp [ce5P, ce5Plant, z], fun _ ↦ rfl, fun c c' _ _ _ ↦ by
      fin_cases c; fin_cases c'; rfl, fun _ i _ ↦ by
      by_cases hi : i = 0
      · subst hi; simpa [ce5P, ce5Plant, z, mem_closedBall, dist_zero_right] using hx2
      · simp [ce5P, ce5Plant, z, hi], fun _ i _ ↦ by
      by_cases hi : i = 0
      · subst hi
        simpa [ce5P, ce5Plant, z, mem_closedBall, dist_zero_right] using hx2.trans (by norm_num)
      · simp [ce5P, ce5Plant, z, hi],
    fun _ _ _ ↦ ⟨⟨0, rfl⟩, by simp [ce5P, ce5Plant, ce5Tree]⟩,
    fun _ ↦ by simp [ce5P, ce5Xf, z, Nat.ne_of_gt hN]⟩
  have hobj0 : multiStageObjective (ce5P.withHorizon N) z z = 0 := by
    rw [multiStageObjective_of_pos (by simp [ce5P]; omega)]
    simp [ce5P, ce5Tree, ce5ψ, ce5ℓ, z, Nat.ne_of_gt hN]
  have hnn : ∀ z' ν', IsMultiStageFeasible (ce5P.withHorizon N) x z' ν' →
      0 ≤ multiStageObjective (ce5P.withHorizon N) z' ν' := fun z' ν' _ ↦ by
    rw [multiStageObjective_of_pos (by simp [ce5P]; omega)]
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by simp [ce5P, ce5Tree])
      (add_nonneg (by simp [ce5P, ce5ψ]) (Finset.sum_nonneg fun _ _ ↦ by simp [ce5P, ce5ℓ]))
  have ho := ((isMultiStageOptimal_iff _ _ _ _).mp
    (isMultiStageOptimal_of_le hf fun a b hab ↦ hobj0 ▸ hnn a b hab)).2
  exact ⟨hf, hobj0, hnn, by rw [adaptiveValue_def, ← ho, hobj0]⟩

/-- **Counterexample 2 (literal Assumption 5 fails Equation (22) and `IsISpSLyapunovFun`)**: on a
1D system with everywhere nonnegative stage cost `ℓ(x, u, d) = ‖u - x‖ ^ 2 ≥ 0` satisfying
`BasicStabilityAssumptions`, literal `κ_s`-only Assumption 5 (`∀ x ∈ X, α_p ‖x‖ ≤ ℓ x (κ_s x) d^r`),
`TerminalConditionsAssumption`, `RecursiveFeasibilityAssumption`, Lemma 3 on `Xf`, and
`NominalNonlinearEffectsAssumption`, we still have `adaptiveValue P 1 (vec1 1) = 0 < α_p ‖vec1 1‖`
and `¬ IsISpSLyapunovFun ...`. -/
theorem exists_literal_ass5_counterexample :
    ∃ (P : MultiStageMPCProblem (Fin 1) (Fin 1) 1 1 1) (plant : UncertainPlant 1 1 1)
      (ℓ : Euc 1 → Euc 1 → Euc 1 → ℝ) (ψ : Euc 1 → Euc 1 → ℝ) (Xf Γ : Set (Euc 1)) (d₀ : Euc 1)
      (κ_s κ_f : Euc 1 → Euc 1) (α_p α_q α_pψ α_qψ α_3 : ℝ → ℝ) (x₀ : Euc 1),
      (∀ c, P.plant c = plant) ∧ (∀ c, P.stageCost c = ℓ) ∧ (∀ c, P.terminalCost c = ψ) ∧
      (∀ c, P.terminalSet c = Xf) ∧ d₀ = P.tree.disturbanceParam 0 ∧
      plant.dynamics 0 0 d₀ = 0 ∧ (∀ r : Fin 1, ℓ 0 0 (P.tree.disturbanceParam r) = 0) ∧
      (∀ x ∈ plant.stateSet, ∀ u ∈ plant.inputSet, ∀ r : Fin 1,
        0 ≤ ℓ x u (P.tree.disturbanceParam r)) ∧
      Xf ⊆ Γ ∧ x₀ ≠ 0 ∧ BasicStabilityAssumptions P plant ℓ ψ Xf d₀ 1 1 ∧
      IsClassKInf α_p ∧ IsClassKInf α_q ∧ (∀ x ∈ plant.stateSet, κ_s x ∈ plant.inputSet) ∧
      (∀ x ∈ plant.stateSet, ∀ r : Fin 1,
        α_p ‖x‖ ≤ ℓ x (κ_s x) (P.tree.disturbanceParam r) ∧
        ℓ x (κ_s x) (P.tree.disturbanceParam r) ≤ α_q ‖x‖ + ‖P.tree.disturbanceParam r - d₀‖) ∧
      TerminalConditionsAssumption plant ℓ ψ P.tree.disturbanceParam d₀ (fun _ ↦ Xf) Xf κ_f
        α_pψ α_qψ id ∧
      RecursiveFeasibilityAssumption P plant 1 1 (fun _ _ _ ↦ 1) Γ ∧
      (∀ x ∈ Xf, ∀ N : ℕ, 1 ≤ N →
        0 ≤ adaptiveValue (P.nominalEquivalent d₀) N x ∧
        adaptiveValue (P.nominalEquivalent d₀) N x ≤ nominalLQRCost plant ℓ ψ d₀ κ_f N x ∧
        nominalLQRCost plant ℓ ψ d₀ κ_f N x ≤ ψ x d₀ ∧
        |nominalLQRCost plant ℓ ψ d₀ κ_f N x - ψ x d₀| ≤ α_qψ ‖x‖ ∧
        |ψ x d₀ - adaptiveValue (P.nominalEquivalent d₀) N x| ≤ α_qψ ‖x‖) ∧
      NominalNonlinearEffectsAssumption P plant ℓ ψ Xf d₀ 1 1 (fun _ _ _ ↦ 1) Γ α_p α_qψ α_qψ
        α_3 ∧
      x₀ ∈ Γ ∧ 1 ∈ feasibleHorizons P 1 1 x₀ ∧ adaptiveValue P 1 x₀ < α_p ‖x₀‖ ∧
      ¬ IsISpSLyapunovFun (stateHorizonClosedLoop P (fun _ ↦ 1)) Γ Xf d₀
        (range P.tree.disturbanceParam) (fun x ↦ adaptiveValue P 1 x) := by
  have huniq : ∀ x ∈ ce5Γ, ∀ z' ν', IsMultiStageOptimal (ce5P.withHorizon 1) x z' ν' →
      ν' 0 0 = x := fun x hx z' ν' hopt' ↦ by
    have hval0 := (ce5_feas_opt hx le_rfl).2.2.2
    rw [adaptiveValue_def] at hval0
    have ho' := ((isMultiStageOptimal_iff _ _ _ _).mp hopt').2
    rw [hval0, multiStageObjective_of_pos (by simp [ce5P])] at ho'
    simp only [ce5P, MultiStageMPCProblem.ofPlant_tree, MultiStageMPCProblem.ofPlant_terminalCost,
      MultiStageMPCProblem.ofPlant_stageCost, MultiStageMPCProblem.withHorizon_horizon,
      MultiStageMPCProblem.withHorizon_terminalCost, MultiStageMPCProblem.withHorizon_stageCost,
      MultiStageMPCProblem.withHorizon_tree, Fin.sum_univ_one, Finset.sum_range_one, ce5Tree,
      one_mul] at ho'
    have hz0 := ((isMultiStageFeasible_iff _ _ _ _).mp
      ((isMultiStageOptimal_iff _ _ _ _).mp hopt').1).2.2.1 0
    have hsq : ‖ν' 0 0 - z' 0 0‖ ^ 2 ≤ 0 := by
      have h1 : 0 ≤ ce5ψ (z' 0 1) 0 := by dsimp [ce5ψ]; positivity
      dsimp only [ce5ℓ] at ho'; linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
      |>.trans hz0
  have hnom_eq : ce5P.nominalEquivalent 0 = ce5P := by
    ext c <;> simp [ce5P, ce5Tree, ScenarioTree.withNominalDisturbance_def]
  have hnorm_coord2 : ∀ w : Euc 2, |w 0| ≤ ‖w‖ := fun w ↦ by
    have hsq : |w 0| ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [sq_abs, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
      simp; nlinarith [sq_nonneg (w 1)]
    nlinarith [abs_nonneg (w 0), norm_nonneg w]
  have h_corr : ∀ x ∈ ce5Plant.stateSet,
      let dec := (fun (_ : Fin 1) i ↦ if i = 0 then x else vec1 ((ce5WStar x) 1),
        fun (_ : Fin 1) i ↦ if i = 0 then vec1 ((ce5WStar x) 0) else 0)
      IsMultiStageFeasible (ce5P.withHorizon 1) x dec.1 dec.2 ∧
        multiStageObjective (ce5P.withHorizon 1) dec.1 dec.2 = ce5J (ce5WStar x, x) ∧
        (∀ z ν, IsMultiStageFeasible (ce5P.withHorizon 1) x z ν →
          ce5J (ce5WStar x, x) ≤ multiStageObjective (ce5P.withHorizon 1) z ν) ∧
        (∀ z ν, IsMultiStageOptimal (ce5P.withHorizon 1) x z ν →
          ν (Classical.arbitrary (Fin 1)) 0 = vec1 ((ce5WStar x) 0)) := fun x hx ↦ by
    obtain ⟨hf, hobj0, hnn, _⟩ := ce5_feas_opt hx le_rfl
    have hdz : (fun (_ : Fin 1) i ↦ if i = 0 then x else vec1 ((ce5WStar x) 1)) =
        fun (_ : Fin 1) (i : ℕ) ↦ if i = 0 then x else (0 : Euc 1) :=
      funext fun _ ↦ funext fun i ↦ by
        split_ifs
        · rfl
        · ext k; fin_cases k; simp [ce5WStar]
    have hdν : (fun (_ : Fin 1) i ↦ if i = 0 then vec1 ((ce5WStar x) 0) else 0) =
        fun (_ : Fin 1) (i : ℕ) ↦ if i = 0 then x else (0 : Euc 1) :=
      funext fun _ ↦ funext fun i ↦ by
        split_ifs
        · ext k; fin_cases k; simp [ce5WStar]
        · rfl
    refine ⟨by dsimp; rw [hdz, hdν]; exact hf,
      by dsimp; rw [hdz, hdν, hobj0]; simp [ce5J, ce5WStar],
      fun z' ν' hf' ↦ by
        rw [show ce5J (ce5WStar x, x) = 0 by simp [ce5J, ce5WStar]]; exact hnn z' ν' hf',
      fun z' ν' ho' ↦ by
        rw [Fin.eq_zero (Classical.arbitrary (Fin 1)), huniq x hx z' ν' ho']
        ext k; fin_cases k; simp [ce5WStar]⟩
  have hg_lt : ∀ p ∈ closedBall (0 : Euc 1) 2, ∀ j : Fin 4, ce5G j (ce5WStar p, p) < 0 := by
    intro p hp j
    have hp2 : |p 0| ≤ 2 := by simpa [mem_closedBall, dist_zero_right, norm_euc1] using hp
    fin_cases j <;> simp [ce5G, ce5WStar] <;> linarith [abs_le.mp hp2]
  have hdh : ∀ p, fderiv ℝ (fun y : Euc 2 ↦ ce5H 0 (y, p)) (ce5WStar p) = proj2 1 := fun _ ↦
    (proj2 1).hasFDerivAt.fderiv
  have hb_branch : HorizonNLPBranch ce5P ce5Plant 0 1 :=
    { nw := 2, np := 1, ne := 1, ni := 4, J := ce5J, h := ce5H, g := ce5G,
      encode := fun x _ ↦ x,
      decode := fun p w ↦
        (fun _ i ↦ if i = 0 then p else vec1 (w 1), fun _ i ↦ if i = 0 then vec1 (w 0) else 0),
      extractControl := fun w ↦ vec1 (w 0), K := closedBall 0 2, wStar := ce5WStar,
      lamStar := fun _ _ ↦ 0, muStar := fun _ _ ↦ 0, Lpx := 1, Lpd := 0, Lu := 1,
      Lpx_nonneg := zero_le_one, Lpd_nonneg := le_rfl, Lu_nonneg := zero_le_one,
      encode_lip := fun x₁ x₂ _ _ δ hδ _ ↦ by linarith,
      extractControl_lip := fun w₁ w₂ ↦ by rw [one_mul, norm_euc1]; exact hnorm_coord2 (w₁ - w₂),
      isCompact_K := isCompact_closedBall 0 2, mem_K_ms := fun _ hx _ ↦ hx,
      mem_K_nom := fun _ hx _ ↦ hx,
      wStar_continuousOn := by
        have hw : ce5WStar = fun p ↦ (p 0) • eUnit2 0 := funext fun p ↦ by
          ext i; fin_cases i <;> simp [ce5WStar]
        rw [hw]; exact (proj1.continuous.smul continuous_const).continuousOn,
      J_contDiff :=
        ((((proj2 0).contDiff.comp contDiff_fst).sub (proj1.contDiff.comp contDiff_snd)).pow 2).add
          (((proj2 1).contDiff.comp contDiff_fst).pow 2),
      h_contDiff := fun _ ↦ (proj2 1).contDiff.comp contDiff_fst,
      g_contDiff := fun j ↦ by
        have p0 : ContDiff ℝ 2 (fun wp : Euc 2 × Euc 1 ↦ wp.1 0) :=
          (proj2 0).contDiff.comp contDiff_fst
        have p1 : ContDiff ℝ 2 (fun wp : Euc 2 × Euc 1 ↦ wp.1 1) :=
          (proj2 1).contDiff.comp contDiff_fst
        fin_cases j <;>
          dsimp only [ce5G, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        · exact p0.sub contDiff_const
        · exact contDiff_const.sub p0
        · exact p1.sub contDiff_const
        · exact contDiff_const.sub p1,
      kkt_on_K := fun p hp ↦ by
        refine (isLeConKKTPoint_iff _ _ _ _ _ _ _).mpr ⟨(isLeConFeasible_iff _ _ _ _).mpr
          ⟨fun _ ↦ rfl, fun j ↦ (hg_lt p hp j).le⟩, fun _ ↦ le_rfl, fun _ ↦ zero_mul _, ?_⟩
        have hJe : (fun y : Euc 2 ↦ ce5J (y, p)) = fun y ↦ (y 0 - p 0) ^ 2 + y 1 ^ 2 := rfl
        have hdJ : HasFDerivAt (fun y : Euc 2 ↦ ce5J (y, p)) (0 : Euc 2 →L[ℝ] ℝ) (ce5WStar p) := by
          rw [hJe]
          refine ((((proj2 0).hasFDerivAt.sub_const _).pow 2).add
            ((proj2 1).hasFDerivAt.pow 2)).congr_fderiv (by ext v; simp [ce5WStar])
        simp [hdJ.fderiv],
      licq_on_K := fun p hp ↦ by
        rw [hasLeConLICQ_iff_forall_sum_eq_zero]; intro dlam dmu hz hsum
        have hdmu : dmu = 0 := funext fun j ↦
          hz j fun hj ↦ (hg_lt p hp j).ne ((mem_leConActiveSet_iff _ _ _ _).mp hj)
        rw [hdmu] at hsum; simp only [Fin.sum_univ_one, hdh p, Pi.zero_apply, zero_smul,
          Finset.sum_const_zero, add_zero] at hsum
        have e1 : dlam 0 = 0 := by
          simpa using congr_arg (fun L : StrongDual ℝ (Euc 2) ↦ L (eUnit2 1)) hsum
        exact ⟨funext fun i ↦ by fin_cases i; exact e1, hdmu⟩,
      sc_on_K := fun p hp ↦ (hasLeConStrictComplementarity_iff _ _ _ _).mpr fun j hj ↦
        absurd ((mem_leConActiveSet_iff _ _ _ _).mp hj) (hg_lt p hp j).ne,
      ssosc_on_K := fun p _ ↦ (hasLeConSSOSC_iff _ _ _ _ _ _ _).mpr fun q hq hne ↦ by
        rw [mem_leConStrongActiveKernel_iff] at hq
        have hq1 : q 1 = 0 := by simpa [hdh p] using hq.1 0
        have hq0 : q 0 ≠ 0 := fun h0 ↦ hne (by ext i; fin_cases i <;> assumption)
        let L : Euc 2 → ℝ := fun z ↦ ce5J (z, p)
        have hLeq : L = fun z ↦ (z 0 - p 0) ^ 2 + z 1 ^ 2 := rfl
        have hfL : ∀ y : Euc 2, HasFDerivAt L
            ((2 * (y 0 - p 0)) • proj2 0 + (2 * y 1) • proj2 1) y := fun y ↦ by
          rw [hLeq]
          exact ((((proj2 0).hasFDerivAt.sub_const _).pow 2).add
            ((proj2 1).hasFDerivAt.pow 2)).congr_fderiv (by ext v; simp)
        have hd2 : HasFDerivAt (fderiv ℝ L) (((2 : ℝ) • proj2 0).smulRight (proj2 0) +
            ((2 : ℝ) • proj2 1).smulRight (proj2 1)) (ce5WStar p) := by
          rw [show fderiv ℝ L = _ from funext fun y ↦ (hfL y).fderiv]
          exact (((((proj2 0).hasFDerivAt.sub_const _).const_mul (2 : ℝ)).congr_fderiv
            (by ext v; simp)).smul_const (proj2 0)).add
            ((((proj2 1).hasFDerivAt.const_mul (2 : ℝ)).congr_fderiv
              (by ext v; simp)).smul_const (proj2 1))
        have hsec : leConLagrangianSecondDeriv ce5J ce5H ce5G (ce5WStar p) (fun _ ↦ 0)
            (fun _ ↦ 0) p q q = 2 * q 0 ^ 2 := by
          rw [leConLagrangianSecondDeriv_apply, show (fun z ↦ leConLagrangian ce5J ce5H ce5G z
            (fun _ ↦ 0) (fun _ ↦ 0) p) = L from funext fun z ↦ by simp [L, leConLagrangian_apply]]
          rw [hd2.fderiv]; simp [hq1]; ring
        rw [hsec]; positivity,
      ms_correspondence := fun x hx _ ↦ h_corr x hx,
      nom_correspondence := fun x hx _ ↦ by rw [hnom_eq]; exact h_corr x hx }
  have hL_lip : let Ω_ch := convexHull ℝ (range ce5Tree.disturbanceParam)
      (∀ x₁ ∈ ce5Plant.stateSet, ∀ x₂ ∈ ce5Plant.stateSet, ∀ u₁ ∈ ce5Plant.inputSet,
        ∀ u₂ ∈ ce5Plant.inputSet, ∀ d₁ ∈ Ω_ch, ∀ d₂ ∈ Ω_ch,
        ‖ce5Plant.dynamics x₁ u₁ d₁ - ce5Plant.dynamics x₂ u₂ d₂‖ ≤
          1 * (‖x₁ - x₂‖ + ‖u₁ - u₂‖ + ‖d₁ - d₂‖)) ∧
      (∀ x₁ ∈ ce5Plant.stateSet, ∀ x₂ ∈ ce5Plant.stateSet, ∀ u₁ ∈ ce5Plant.inputSet,
        ∀ u₂ ∈ ce5Plant.inputSet, ∀ d₁ ∈ Ω_ch, ∀ d₂ ∈ Ω_ch,
        |ce5ℓ x₁ u₁ d₁ - ce5ℓ x₂ u₂ d₂| ≤ 12 * (‖x₁ - x₂‖ + ‖u₁ - u₂‖ + ‖d₁ - d₂‖)) ∧
      (∀ x₁ ∈ ce5Plant.stateSet, ∀ x₂ ∈ ce5Plant.stateSet, ∀ d₁ ∈ Ω_ch, ∀ d₂ ∈ Ω_ch,
        |ce5ψ x₁ d₁ - ce5ψ x₂ d₂| ≤ 4 * (‖x₁ - x₂‖ + ‖d₁ - d₂‖)) := by
    refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ by dsimp [ce5Plant]; rw [sub_self, norm_zero]; positivity,
      fun x₁ hx₁ x₂ hx₂ u₁ hu₁ u₂ hu₂ d₁ _ d₂ _ ↦ ?_, fun x₁ hx₁ x₂ hx₂ d₁ _ d₂ _ ↦ ?_⟩
    · have h1 : ‖u₁ - x₁‖ ≤ 6 := (norm_sub_le _ _).trans (by
        linarith [show ‖u₁‖ ≤ 4 by simpa [ce5Plant, mem_closedBall, dist_zero_right] using hu₁,
          show ‖x₁‖ ≤ 2 by simpa [ce5Plant, mem_closedBall, dist_zero_right] using hx₁])
      have h2 : ‖u₂ - x₂‖ ≤ 6 := (norm_sub_le _ _).trans (by
        linarith [show ‖u₂‖ ≤ 4 by simpa [ce5Plant, mem_closedBall, dist_zero_right] using hu₂,
          show ‖x₂‖ ≤ 2 by simpa [ce5Plant, mem_closedBall, dist_zero_right] using hx₂])
      have hnd : |‖u₁ - x₁‖ - ‖u₂ - x₂‖| ≤ ‖u₁ - u₂‖ + ‖x₁ - x₂‖ := by
        have ha := abs_norm_sub_norm_le (u₁ - x₁) (u₂ - x₂)
        rw [sub_sub_sub_comm] at ha; exact ha.trans (norm_sub_le _ _)
      have hab : |‖u₁ - x₁‖ ^ 2 - ‖u₂ - x₂‖ ^ 2| =
          (‖u₁ - x₁‖ + ‖u₂ - x₂‖) * |‖u₁ - x₁‖ - ‖u₂ - x₂‖| := by
        rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
      dsimp only [ce5ℓ]; rw [hab]
      exact (mul_le_mul (show ‖u₁ - x₁‖ + ‖u₂ - x₂‖ ≤ 12 by linarith) hnd (abs_nonneg _)
        (by norm_num)).trans (by linarith [norm_nonneg (d₁ - d₂)])
    · have h1 : ‖x₁‖ ≤ 2 := by simpa [ce5Plant, mem_closedBall, dist_zero_right] using hx₁
      have h2 : ‖x₂‖ ≤ 2 := by simpa [ce5Plant, mem_closedBall, dist_zero_right] using hx₂
      have hab : |‖x₁‖ ^ 2 - ‖x₂‖ ^ 2| = (‖x₁‖ + ‖x₂‖) * |‖x₁‖ - ‖x₂‖| := by
        rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
      dsimp only [ce5ψ]; rw [hab]
      exact (mul_le_mul (show ‖x₁‖ + ‖x₂‖ ≤ 4 by linarith) (abs_norm_sub_norm_le x₁ x₂)
        (abs_nonneg _) (by norm_num)).trans (by linarith [norm_nonneg (d₁ - d₂)])
  have hb : BasicStabilityAssumptions ce5P ce5Plant ce5ℓ ce5ψ ce5Xf 0 1 1 :=
    ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, zero_lt_one, le_rfl,
      ⟨1, 12, 4, zero_lt_one, by norm_num, by norm_num, hL_lip.1, hL_lip.2.1, hL_lip.2.2⟩,
      isCompact_closedBall 0 2, interior_maximal ball_subset_closedBall isOpen_ball
        (mem_ball_self (by norm_num)),
      isCompact_closedBall 0 4, interior_maximal ball_subset_closedBall isOpen_ball
        (mem_ball_self (by norm_num)),
      fun _ ↦ zero_le_one, by simp [ce5P, ce5Tree], ⟨⟨0, rfl⟩, by simp [ce5Plant]⟩,
      fun N hN ↦ by
        rw [(by have := (mem_admissibleHorizons_iff 1 1 N).mp hN; omega : N = 1)]
        exact ⟨hb_branch⟩⟩
  have ht : TerminalConditionsAssumption ce5Plant ce5ℓ ce5ψ ce5Tree.disturbanceParam 0
      (fun _ ↦ ce5Xf) ce5Xf ce5κf ce5α ce5α id :=
    ⟨(iInter_const ce5Xf).symm, fun x hx ↦ by
      have h1 : ‖x‖ ≤ 1 := by simpa [ce5Xf, mem_closedBall, dist_zero_right] using hx
      simpa [ce5Plant, ce5κf, mem_closedBall, dist_zero_right] using h1.trans (by norm_num),
    fun _ _ _ ↦ by simp [ce5Plant, ce5Xf], fun x hx ↦ by
      have h1 : ‖x‖ ≤ 1 := by simpa [ce5Xf, mem_closedBall, dist_zero_right] using hx
      simpa [ce5Plant, mem_closedBall, dist_zero_right] using h1.trans (by norm_num),
    isCompact_closedBall 0 1, interior_maximal ball_subset_closedBall isOpen_ball
      (mem_ball_self zero_lt_one),
    ODE.isClassKInf_pow two_ne_zero, ODE.isClassKInf_pow two_ne_zero, ODE.isClassK_id,
    fun _ _ _ ↦ by simp [ce5ψ, ce5α],
    fun _ _ r ↦ by
      dsimp [ce5ψ, ce5α, id_eq]; linarith [norm_nonneg (ce5Tree.disturbanceParam r - 0)],
    fun x _ _ ↦ by simp [ce5Plant, ce5ψ, ce5ℓ, ce5κf]⟩
  have hrf : RecursiveFeasibilityAssumption ce5P ce5Plant 1 1 (fun _ _ _ ↦ 1) ce5Γ :=
    ⟨Subset.rfl, by simp [ce5Γ], fun x hx ↦ (mem_feasibleHorizons_iff ce5P 1 1 x 1).mpr
      ⟨(mem_admissibleHorizons_iff 1 1 1).mpr ⟨le_rfl, le_rfl⟩,
        ⟨_, _, (ce5_feas_opt hx le_rfl).1⟩⟩,
    fun _ _ _ _ _ ↦ by simp [ce5Plant, ce5Γ],
    fun _ _ _ _ _ ↦ (mem_feasibleHorizons_iff ce5P 1 1 0 1).mpr
      ⟨(mem_admissibleHorizons_iff 1 1 1).mpr ⟨le_rfl, le_rfl⟩,
        _, _, (ce5_feas_opt (by simp [ce5Γ]) le_rfl).1⟩⟩
  have hl3 : ∀ x ∈ ce5Xf, ∀ N : ℕ, 1 ≤ N →
      0 ≤ adaptiveValue (ce5P.nominalEquivalent 0) N x ∧
      adaptiveValue (ce5P.nominalEquivalent 0) N x ≤ nominalLQRCost ce5Plant ce5ℓ ce5ψ 0 ce5κf N x ∧
      nominalLQRCost ce5Plant ce5ℓ ce5ψ 0 ce5κf N x ≤ ce5ψ x 0 ∧
      |nominalLQRCost ce5Plant ce5ℓ ce5ψ 0 ce5κf N x - ce5ψ x 0| ≤ ce5α ‖x‖ ∧
      |ce5ψ x 0 - adaptiveValue (ce5P.nominalEquivalent 0) N x| ≤ ce5α ‖x‖ := fun x hx N hN ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
    have hal := (ce5_feas_opt (closedBall_subset_closedBall (by norm_num) hx) hN).2.2.2
    have hlq : nominalLQRCost ce5Plant ce5ℓ ce5ψ 0 ce5κf (m + 1) x = 0 := by
      rw [nominalLQRCost_def, nominalLQRState_succ]; simp [ce5Plant, ce5ψ, ce5ℓ, ce5κf]
    rw [hnom_eq, hal, hlq]
    simp [ce5ψ, ce5α, abs_of_nonneg (sq_nonneg ‖x‖)]
  have hnl : NominalNonlinearEffectsAssumption ce5P ce5Plant ce5ℓ ce5ψ ce5Xf 0 1 1
      (fun _ _ _ ↦ 1) ce5Γ ce5α ce5α ce5α ce5α :=
    ⟨ODE.isClassKInf_pow two_ne_zero, fun x_k _ N_k hNk z₀ _ hopt _ _ ↦ by
      have hN1 : N_k = 1 := by
        have hb := (mem_admissibleHorizons_iff 1 1 N_k).mp
          ((mem_feasibleHorizons_iff ce5P 1 1 x_k N_k).mp hNk).1
        omega
      have hz1 : z₀ 1 = 0 := by
        have p := ((isNominalOptimal_iff _ _ _ _).mp hopt).1
        simpa [ce5Plant] using ((isNominalFeasible_iff _ _ _ _).mp p).2.2.1 0 (by simp [hN1])
      rw [hN1, hz1]; simp [ce5α],
    fun _ _ N_k hNk _ _ _ _ hlt ↦ by
      have hb := (mem_admissibleHorizons_iff 1 1 N_k).mp
        ((mem_feasibleHorizons_iff ce5P 1 1 _ N_k).mp hNk).1
      omega⟩
  have hx1_mem : vec1 1 ∈ ce5Γ := by simp [ce5Γ, mem_closedBall, dist_zero_right, norm_vec1]
  have hval_zero : adaptiveValue ce5P 1 (vec1 1) = 0 := (ce5_feas_opt hx1_mem le_rfl).2.2.2
  refine ⟨ce5P, ce5Plant, ce5ℓ, ce5ψ, ce5Xf, ce5Γ, 0, ce5κs, ce5κf, ce5α, ce5α, ce5α, ce5α, ce5α,
    vec1 1, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, rfl, rfl,
    fun _ ↦ by simp [ce5ℓ], fun _ _ _ _ _ ↦ by dsimp [ce5ℓ]; positivity,
    closedBall_subset_closedBall (by norm_num),
    fun h ↦ by have := congrArg (fun v : Euc 1 ↦ v 0) h; simp at this,
    hb, ODE.isClassKInf_pow two_ne_zero, ODE.isClassKInf_pow two_ne_zero,
    fun x hx ↦ by
      have h2 : ‖x‖ ≤ 2 := by simpa [ce5Plant, mem_closedBall, dist_zero_right] using hx
      simpa [ce5Plant, ce5κs, mem_closedBall, dist_zero_right, norm_smul] using by linarith,
    fun x _ r ↦ by
      have hsub : ce5κs x - x = x := by dsimp [ce5κs]; rw [two_smul, add_sub_cancel_right]
      dsimp only [ce5ℓ, ce5α]; rw [hsub]
      exact ⟨le_rfl, by linarith only [norm_nonneg (ce5P.tree.disturbanceParam r - 0)]⟩,
    ht, hrf, hl3, hnl, hx1_mem, hrf.init_feasible (vec1 1) hx1_mem,
    by rw [hval_zero, norm_vec1]; simp [ce5α], ?_⟩
  intro hlyap
  rcases (isISpSLyapunovFun_iff.mp hlyap).2.2.2.2.2 with
    ⟨α₁, _, _, _, _, _, hα₁, _, _, _, _, _, hlo, _, _⟩
  have hpos : 0 < α₁ ‖vec1 1‖ := hα₁.isClassK.2.1 ▸
    hα₁.isClassK.2.2 (by simp : (0 : ℝ) ∈ Ici 0) (by simp [norm_vec1]) (by simp [norm_vec1])
  linarith [hlo (vec1 1) hx1_mem, hval_zero]
end AssumptionCounterexamples
end Papers.arxiv_2305_19448
