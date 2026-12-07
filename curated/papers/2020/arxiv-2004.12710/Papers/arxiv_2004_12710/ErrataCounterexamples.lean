module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Pavlov, Iman Shames, Chris Manzie,
   "Interior Point Differential Dynamic Programming", arXiv:2004.12710 (v1),
   https://arxiv.org/abs/2004.12710v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_12710.NonVacuity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Counterexamples for Assumption 2 Omission and Contraction Boundary

Compiling counterexamples backing the remaining source discrepancies in
`README.md#formalization-notes`
(`arXiv:2004.12710v1`):

1. **Omission of Assumption 2 (`problemDegenerate`, Theorems 2 and 3, `ms.tex` lines 396–398,
   449–458, 626–635)**:
   The smooth ($C^\infty$) 1-stage problem `problemDegenerate` satisfies `IsC3`, Assumption 1 at
   $\mu = 0$, strict feasibility, and $F(w^\star, 1) = 0$ with $\hat Q_{uu}^0(w^\star) = 0$; nearby
   iterates have positive-definite $\hat Q_{uu}^0(w) > 0$ and strictly feasible forward
   passes $w^+$, yet converge only linearly (`counterexample_thm2_requires_assumption2`,
   `counterexample_thm3_requires_assumption2`).
2. **Strict contraction boundary (`w = w^\star`, Theorems 2 and 3, `\eqref{thm1:eq}`,
   `\eqref{lem1:eq}`, lines 450–456, 512, 627–634)**:
   At $w = w^\star$ on `nonlinearHorizon2Problem`, every un-repaired hypothesis of Theorems 2 and 3
   holds, yet $\|w^+ - w^\star\| < \|w - w^\star\|$ reduces to $0 < 0$
   (`counterexample_thm2_boundary_eq`, `counterexample_thm3_boundary_eq`).

## Main declarations

- `Papers.arxiv_2004_12710.problemDegenerate`
- `Papers.arxiv_2004_12710.counterexample_thm2_requires_assumption2`
- `Papers.arxiv_2004_12710.counterexample_thm3_requires_assumption2`
- `Papers.arxiv_2004_12710.counterexample_thm2_boundary_eq`
- `Papers.arxiv_2004_12710.counterexample_thm3_boundary_eq`
-/

@[expose] public section

open Matrix Finset Filter Set
open scoped BigOperators Topology ContDiff

namespace Papers.arxiv_2004_12710

open OptimalControlProblem

/-! ### 1. Counterexample 2: Assumption 2 Omission (`problemDegenerate`) -/

section CounterexampleAssumption2

/-- Smooth ($C^\infty$) 1-stage optimal control problem ($n = m = l = N = 1$): $f(x, u) = 0$,
$c(x, u) = u - 1$, $p(x) = 0$, and $q(x, u) = \frac{1}{2} u^2 - \frac{20}{3} u^3 + 5 u^4$.
At $\mu = 0$, $(0, 0, 0, 0)$ satisfies Assumption 1; at $\mu = 1$, $u^\star = 1/2,
s^\star = 2$ solves $F(w^\star, 1) = 0$ with $\hat Q_{uu}^0(w^\star) = 0$. -/
noncomputable def problemDegenerate : OptimalControlProblem 1 1 1 1 where
  f := fun _ _ _ ↦ 0
  c := fun _ u _ ↦ u 0 - 1
  q := fun _ u ↦ (1 / 2 : ℝ) * (u 0) ^ 2 - (20 / 3 : ℝ) * (u 0) ^ 3 + 5 * (u 0) ^ 4
  p := fun _ ↦ 0

private lemma problemDegenerate_isC3 : problemDegenerate.IsC3 := by
  refine ⟨contDiff_const, ?_, ?_, contDiff_const⟩
  · change ContDiff ℝ 3 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ fun _ : Fin 1 ↦ p.2 0 - 1)
    rw [contDiff_pi]; intro _; fun_prop
  · change ContDiff ℝ 3 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      (1 / 2 : ℝ) * (p.2 0) ^ 2 - (20 / 3 : ℝ) * (p.2 0) ^ 3 + 5 * (p.2 0) ^ 4)
    fun_prop

private lemma problemDegenerate_derivs (x u : Fin 1 → ℝ) :
    gradVec problemDegenerate.p x = 0 ∧ hessianMat problemDegenerate.p x = 0 ∧
      jacobianX problemDegenerate.c x u = 0 ∧
      jacobianU problemDegenerate.c x u = Matrix.of (fun _ _ ↦ 1) ∧
      tensorXX problemDegenerate.c x u = 0 ∧ tensorUU problemDegenerate.c x u = 0 ∧
      jacobianX problemDegenerate.f x u = 0 ∧ jacobianU problemDegenerate.f x u = 0 ∧
      tensorXX problemDegenerate.f x u = 0 ∧ tensorUU problemDegenerate.f x u = 0 ∧
      partialGradX problemDegenerate.q x u = 0 ∧
      partialGradU problemDegenerate.q x u =
        (fun _ ↦ u 0 - 20 * (u 0) ^ 2 + 20 * (u 0) ^ 3) ∧
      partialHessUU problemDegenerate.q x u =
        Matrix.of (fun _ _ ↦ 1 - 40 * u 0 + 60 * (u 0) ^ 2) := by
  have hc1 : ∀ p : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      HasFDerivAt (Function.uncurry fun x' u' ↦ problemDegenerate.c x' u' 0)
        ((0 : ℝ) • projX1 + (1 : ℝ) • projU1) p := fun p ↦ by
    have h := (projU1.hasFDerivAt (x := p)).sub (hasFDerivAt_const (1 : ℝ) p)
    refine h.congr_fderiv ?_
    rw [ContinuousLinearMap.ext_iff]; rintro ⟨v1, v2⟩; simp [projU1_apply]
  have hc2 : HasFDerivAt
      (fderiv ℝ (Function.uncurry fun x' u' ↦ problemDegenerate.c x' u' 0))
      (((0 : ℝ) • projX1 + (0 : ℝ) • projU1).smulRight projX1 +
        ((0 : ℝ) • projX1 + (0 : ℝ) • projU1).smulRight projU1) (x, u) := by
    rw [show fderiv ℝ (Function.uncurry fun x' u' ↦ problemDegenerate.c x' u' 0) =
      fun _ ↦ projU1 from funext fun p ↦ by
        simpa [zero_smul, zero_add] using (hc1 p).fderiv]
    refine (hasFDerivAt_const projU1 (x, u)).congr_fderiv ?_
    rw [ContinuousLinearMap.ext_iff]; rintro ⟨v1, v2⟩
    rw [ContinuousLinearMap.ext_iff]; rintro ⟨w1, w2⟩
    simp
  have hq1 : ∀ p : (Fin 1 → ℝ) × (Fin 1 → ℝ), HasFDerivAt (Function.uncurry problemDegenerate.q)
      ((0 : ℝ) • projX1 + (p.2 0 - 20 * (p.2 0) ^ 2 + 20 * (p.2 0) ^ 3) • projU1) p := fun p ↦ by
    have h1 := ((projU1.hasFDerivAt (x := p)).pow 2).const_smul (1 / 2 : ℝ)
    have h2 := ((projU1.hasFDerivAt (x := p)).pow 3).const_smul (20 / 3 : ℝ)
    have h3 := ((projU1.hasFDerivAt (x := p)).pow 4).const_smul (5 : ℝ)
    refine ((h1.sub h2).add h3).congr_fderiv ?_
    rw [ContinuousLinearMap.ext_iff]; rintro ⟨v1, v2⟩; simp [projU1_apply]; ring
  have hq2 : HasFDerivAt (fderiv ℝ (Function.uncurry problemDegenerate.q))
      (((0 : ℝ) • projX1 + (0 : ℝ) • projU1).smulRight projX1 +
        ((0 : ℝ) • projX1 + (1 - 40 * u 0 + 60 * (u 0) ^ 2) • projU1).smulRight projU1)
      (x, u) := by
    rw [show fderiv ℝ (Function.uncurry problemDegenerate.q) =
      fun p ↦ (p.2 0 - 20 * (p.2 0) ^ 2 + 20 * (p.2 0) ^ 3) • projU1 from
      funext fun p ↦ by simpa [zero_smul, zero_add] using (hq1 p).fderiv]
    have hdq : HasFDerivAt (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        p.2 0 - 20 * (p.2 0) ^ 2 + 20 * (p.2 0) ^ 3)
        ((1 - 40 * u 0 + 60 * (u 0) ^ 2) • projU1) (x, u) := by
      have h1 := projU1.hasFDerivAt (x := (x, u))
      have h2 := ((projU1.hasFDerivAt (x := (x, u))).pow 2).const_smul (20 : ℝ)
      have h3 := ((projU1.hasFDerivAt (x := (x, u))).pow 3).const_smul (20 : ℝ)
      refine ((h1.sub h2).add h3).congr_fderiv ?_
      rw [ContinuousLinearMap.ext_iff]; rintro ⟨v1, v2⟩; simp [projU1_apply]; ring
    refine (hdq.smul_const projU1).congr_fderiv ?_
    rw [ContinuousLinearMap.ext_iff]; rintro ⟨v1, v2⟩
    rw [ContinuousLinearMap.ext_iff]; rintro ⟨w1, w2⟩
    simp [projU1_apply]
  obtain ⟨hjcx, hjcu⟩ := jacobian1_eq (hasFDerivAt_liftVec1 (hc1 (x, u)))
  obtain ⟨htcxx, _, htcuu⟩ := tensor1_eq hc2
  obtain ⟨hgqx, hgqu⟩ := partialGrad1_eq (hq1 (x, u))
  obtain ⟨_, _, hquu⟩ := partialHess1_eq hq2
  refine ⟨?_, ?_, ?_, hjcu, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hgqu, hquu⟩
  · ext i; simp [gradVec_apply, problemDegenerate]
  · ext i j; simp [hessianMat_apply, problemDegenerate]
  · rw [hjcx]; ext a i; simp
  · rw [htcxx]; ext a i j; simp
  · rw [htcuu]; ext a i j; simp
  · ext a i; simp [jacobianX_apply, problemDegenerate, Function.uncurry_def]
  · ext a j; simp [jacobianU_apply, problemDegenerate, Function.uncurry_def]
  · ext a i j; simp [tensorXX_apply, partialHessXX_apply, problemDegenerate, Function.uncurry_def]
  · ext a j l; simp [tensorUU_apply, partialHessUU_apply, problemDegenerate, Function.uncurry_def]
  · rw [hgqx]; ext i; simp

private lemma problemDegenerate_as1 : problemDegenerate.SatisfiesAssumption1 0 0 0 0 0 := by
  have hC2 := problemDegenerate_isC3.isC2
  have hD := problemDegenerate_derivs 0 0
  have hq1 := hC2.2.2.1.differentiable (by norm_num) (0, 0)
  have hc1 := hC2.2.1.differentiable (by norm_num) (0, 0)
  have hlX : problemDegenerate.stageLagrangianX 0 0 0 = 0 := by
    rw [problemDegenerate.stageLagrangianX_eq 0 hq1 hc1, hD.2.2.2.2.2.2.2.2.2.2.1, hD.2.2.1]; simp
  have hlU : problemDegenerate.stageLagrangianU 0 0 0 = 0 := by
    rw [problemDegenerate.stageLagrangianU_eq 0 hq1 hc1, hD.2.2.2.2.2.2.2.2.2.2.2.1]
    ext i; simp
  have hlUU : problemDegenerate.stageLagrangianUU 0 0 0 = Matrix.of (fun _ _ ↦ 1) := by
    rw [problemDegenerate.stageLagrangianUU_eq hC2, hD.2.2.2.2.2.2.2.2.2.2.2.2]; ext i j; simp
  refine ⟨?_, fun _ _ ↦ by simp [problemDegenerate], fun dx du hcrit hne ↦ ?_⟩
  · rw [isKKT_iff, isPerturbedKKT_iff]
    refine ⟨fun _ ↦ by simp [gradLagrangianX_def, hlX, hD.2.2.2.2.2.2.1],
      by simp [gradLagrangianXN_def, hD.1],
      fun _ ↦ by simp [gradLagrangianU_def, hlU, hD.2.2.2.2.2.2.2.1],
      by simp [gradLagrangianLambda0_def],
      fun _ ↦ by ext i; simp [gradLagrangianLambdaSucc_def, problemDegenerate],
      fun _ ↦ by ext i; simp [compResidual_apply],
      fun _ _ ↦ by simp [problemDegenerate], fun _ ↦ le_rfl⟩
  · have hdx0 : dx = 0 := funext fun t ↦ by
      fin_cases t
      · exact hcrit.1
      · change dx (0 : Fin 1).succ = 0
        rw [hcrit.2.1 0, show (0 : Fin 2 → Fin 1 → ℝ) (0 : Fin 1).castSucc = 0 from rfl,
          show (0 : Fin 1 → Fin 1 → ℝ) 0 = 0 from rfl,
          hD.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.1]; simp
    have hdu : du ≠ 0 := hne.elim (fun h ↦ absurd hdx0 h) id
    have hdu0 : du 0 0 ≠ 0 := fun h0 ↦ hdu (funext fun t ↦ funext fun i ↦ by
      rw [Fin.eq_zero t, Fin.eq_zero i]; exact h0)
    rw [lagrangianQuadForm_def, hdx0]
    suffices du 0 0 ≠ 0 by simpa [hlUU, dotProduct, Matrix.mulVec]
    exact hdu0

/-- **Erratum 2 (Feasible-IPDDP, `ms.tex` lines 396–398, 449–458)**: On smooth `problemDegenerate`
satisfying Assumption 1 at $\mu = 0$, strict feasibility, and $F(w^\star, 1) = 0$, Assumption 2
fails ($\hat Q_{uu}^0(w^\star) = 0$) and nearby iterates with positive-definite
$\hat Q_{uu}^0(w) > 0$ and strictly feasible $w^+$ converge only linearly. -/
theorem counterexample_thm2_requires_assumption2 :
    let wStar : FeasTuple 1 1 1 1 := (0, fun _ _ ↦ 1 / 2, fun _ _ ↦ 2)
    problemDegenerate.IsC3 ∧
    problemDegenerate.SatisfiesAssumption1 0 0 0 0 0 ∧
    problemDegenerate.IsStrictPrimalDualFeasible wStar ∧
    problemDegenerate.feasStationarityMap 1 wStar = 0 ∧
    ¬ problemDegenerate.SatisfiesAssumption2Feas 1 wStar ∧
    ¬ ∃ M ≥ 0, ∃ ε > 0, ∀ w : FeasTuple 1 1 1 1,
      problemDegenerate.IsStrictPrimalDualFeasible w → w.x 0 = wStar.x 0 → ‖w - wStar‖ ≤ ε →
      let wPlus := problemDegenerate.feasForwardPass 1 w
      (problemDegenerate.feasHatQ 1 w 0).hatQuu.PosDef →
      problemDegenerate.IsStrictPrimalDualFeasible wPlus →
        ‖wPlus - wStar‖ ≤ M * ‖w - wStar‖ ^ 2 := by
  intro wStar
  have hC3 := problemDegenerate_isC3
  have hS_stage : ∀ u0 : ℝ,
      let uVec : Fin 1 → ℝ := fun _ ↦ u0
      let Q := problemDegenerate.stageQModel 0 uVec (fun _ ↦ 2) 0 0
      Q.Qs = (fun _ ↦ u0 - 1) ∧ Q.Qsu = Matrix.of (fun _ _ ↦ 1) ∧
      Q.Qu = (fun _ ↦ u0 - 20 * u0 ^ 2 + 20 * u0 ^ 3 + 2) ∧
      Q.Quu = Matrix.of (fun _ _ ↦ 1 - 40 * u0 + 60 * u0 ^ 2) := by
    intro u0 uVec Q
    have hD := problemDegenerate_derivs 0 uVec
    have hq1 := hC3.isC2.2.2.1.differentiable (by norm_num) (0, uVec)
    have hc1 := hC3.isC2.2.1.differentiable (by norm_num) (0, uVec)
    refine ⟨rfl, hD.2.2.2.1, ?_, ?_⟩
    · ext i; simp [Q, stageQModel, problemDegenerate.stageLagrangianU_eq _ hq1 hc1,
        hD.2.2.2.2.2.2.2.2.2.2.2.1, hD.2.2.2.1, hD.2.2.2.2.2.2.2.1, mulVec, dotProduct]; rfl
    · rw [show Q.Quu = (problemDegenerate.stageQModel 0 uVec (fun _ ↦ 2) 0 0).Quu from rfl,
        stageQModel_Quu, problemDegenerate.stageLagrangianUU_eq hC3.isC2,
        hD.2.2.2.2.2.2.2.2.2.2.2.2, hD.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.1,
        hD.2.2.2.2.2.2.2.2.2.1]
      ext i j; simp; rfl
  have hV_last : ∀ w : FeasTuple 1 1 1 1,
      problemDegenerate.feasValueModel 1 w (Fin.last 1) = (0, 0) := fun w ↦ by
    have hD := problemDegenerate_derivs (w.x (Fin.last 1)) 0
    rw [feasValueModel_last]
    exact Prod.ext hD.1 hD.2.1
  have hstat : problemDegenerate.feasStationarityMap 1 wStar = 0 := by
    rw [feasStationarityMap_eq_zero_iff]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [Fin.eq_zero t, feasQ_def, show (0 : Fin 1).succ = Fin.last 1 from rfl, hV_last]
      have hS := hS_stage (1 / 2 : ℝ)
      change (problemDegenerate.stageQModel 0 (fun _ ↦ 1 / 2) (fun _ ↦ 2) 0 0).Qu = 0
      rw [hS.2.2.1]; ext i; norm_num
    · ext i; simp [wStar, compResidual_apply, problemDegenerate]; norm_num
  have hnot_as2 : ¬ problemDegenerate.SatisfiesAssumption2Feas 1 wStar := by
    intro has
    have hpd := has 0
    rw [feasHatQ_def, feasHatQOfQ_def, feasQ_def, show (0 : Fin 1).succ = Fin.last 1 from rfl,
      hV_last, posDef_fin1_iff] at hpd
    have hS := hS_stage (1 / 2 : ℝ)
    have hx : wStar.x (0 : Fin 1).castSucc = 0 := rfl
    have hu : wStar.u 0 = fun _ ↦ 1 / 2 := rfl
    have hs : wStar.s 0 = fun _ ↦ 2 := rfl
    rw [hx, hu, hs] at hpd
    dsimp only at hpd
    have hCinv : (diagMat (problemDegenerate.stageQModel 0 (fun _ ↦ 1 / 2) (fun _ ↦ 2) 0 0).Qs)⁻¹ =
        Matrix.of (fun _ _ ↦ -2) := by
      rw [hS.1, inv_diagMat (fun _ ↦ by norm_num)]
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp; norm_num
    rw [StageQModel.Qus_def, hS.2.2.2, hS.2.1, hCinv] at hpd
    simp [diagMat_def, Matrix.mul_apply] at hpd; norm_num at hpd
  refine ⟨hC3, problemDegenerate_as1, ⟨fun _ _ ↦ by change ((1 / 2 : ℝ) - 1) < 0; norm_num,
      fun _ _ ↦ by change (0 : ℝ) < 2; norm_num,
      fun _ ↦ by ext i; simp [problemDegenerate, wStar]⟩, hstat, hnot_as2, ?_⟩
  rintro ⟨M, hM0, ε, hε, hconv⟩
  let δ : ℝ := min ε (min (1 / 100) (1 / (10 * (M + 1))))
  have hδ : 0 < δ := lt_min hε (lt_min (by norm_num) (by positivity))
  have hδ_small : δ ≤ 1 / 100 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_M : δ ≤ 1 / (10 * (M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  let w : FeasTuple 1 1 1 1 := (0, fun _ _ ↦ 1 / 2 + δ, fun _ _ ↦ 2)
  have hnorm_w : ‖w - wStar‖ = δ := by
    have hu : ‖(fun _ _ : Fin 1 ↦ 1 / 2 + δ) - fun _ _ ↦ (1 / 2 : ℝ)‖ = δ := by
      have hsub : ((fun _ _ : Fin 1 ↦ 1 / 2 + δ) - fun _ _ ↦ (1 / 2 : ℝ)) = fun _ _ ↦ δ := by
        ext _ _; dsimp; ring
      rw [hsub, Pi.norm_def]
      simp [Real.norm_of_nonneg hδ.le]
    change max ‖(0 : Fin 2 → Fin 1 → ℝ) - 0‖
      (max ‖(fun _ _ : Fin 1 ↦ 1 / 2 + δ) - fun _ _ ↦ (1 / 2 : ℝ)‖
        ‖(fun _ _ : Fin 1 ↦ (2 : ℝ)) - fun _ _ ↦ 2‖) = δ
    rw [hu]; simp [hδ.le]
  have hw_strict : problemDegenerate.IsStrictPrimalDualFeasible w :=
    ⟨fun _ _ ↦ by change (1 / 2 + δ - 1) < 0; linarith,
      fun _ _ ↦ by change (0 : ℝ) < 2; norm_num,
      fun _ ↦ by ext i; simp [problemDegenerate, w]⟩
  have hS := hS_stage (1 / 2 + δ)
  have hx0' : w.x (0 : Fin 1).castSucc = 0 := rfl
  have hu0' : w.u 0 = fun _ ↦ 1 / 2 + δ := rfl
  have hs0' : w.s 0 = fun _ ↦ 2 := rfl
  have hC_unit : IsUnit (diagMat (problemDegenerate.stageQModel 0 (fun _ ↦ 1 / 2 + δ) (fun _ ↦ 2)
      0 0).Qs) := by
    rw [hS.1]; exact (isUnit_diagMat_iff _).2 fun _ ↦ by linarith
  have hden_pos : 0 < 1 - 2 * δ := by linarith
  have hCinv : (diagMat (problemDegenerate.stageQModel 0 (fun _ ↦ 1 / 2 + δ) (fun _ ↦ 2)
      0 0).Qs)⁻¹ = Matrix.of (fun _ _ ↦ (-2) / (1 - 2 * δ)) := by
    rw [hS.1]; refine Matrix.inv_eq_right_inv ?_
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    have hne2 : 1 - 2 * δ ≠ 0 := hden_pos.ne'
    have halg : (1 / 2 + δ - 1) * ((-2) / (1 - 2 * δ)) = 1 := by field_simp; ring
    simpa [diagMat_def, Matrix.mul_apply] using halg
  have hhat_val : (problemDegenerate.feasHatQ 1 w 0).hatQuu =
      Matrix.of (fun _ _ ↦ (28 * δ + 20 * δ ^ 2 - 120 * δ ^ 3) / (1 - 2 * δ)) := by
    rw [feasHatQ_def, feasHatQOfQ_def, feasQ_def, show (0 : Fin 1).succ = Fin.last 1 from rfl,
      hV_last, hx0', hu0', hs0']
    dsimp only
    rw [StageQModel.Qus_def, hS.2.2.2, hS.2.1, hCinv]
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    have hne2 : 1 - 2 * δ ≠ 0 := hden_pos.ne'
    have halg : (1 - 40 * (1 / 2 + δ) + 60 * (1 / 2 + δ) ^ 2) -
        1 * ((-2) / (1 - 2 * δ)) * 2 * 1 =
        (28 * δ + 20 * δ ^ 2 - 120 * δ ^ 3) / (1 - 2 * δ) := by field_simp; ring
    simpa [diagMat_def, Matrix.mul_apply] using halg
  have hnum_pos : 0 < 28 * δ + 20 * δ ^ 2 - 120 * δ ^ 3 := by
    have : 120 * δ ^ 3 ≤ 120 * (1 / 100) ^ 2 * δ := by nlinarith
    nlinarith
  have hH_pd : (problemDegenerate.feasHatQ 1 w 0).hatQuu.PosDef := by
    rw [hhat_val, posDef_fin1_iff]; exact div_pos hnum_pos hden_pos
  have hH_pd' : (feasHatQOfQ (problemDegenerate.stageQModel 0 (fun _ ↦ 1 / 2 + δ) (fun _ ↦ 2) 0 0)
      (fun _ ↦ 2) (problemDegenerate.compResidual 1 0 (fun _ ↦ 1 / 2 + δ)
        (fun _ ↦ 2))).hatQuu.PosDef := by
    have hpd := hH_pd
    rw [feasHatQ_def, feasQ_def, show (0 : Fin 1).succ = Fin.last 1 from rfl, hV_last,
      hx0', hu0', hs0'] at hpd
    exact hpd
  have hhat_eq : (feasHatQOfQ (problemDegenerate.stageQModel 0 (fun _ ↦ 1 / 2 + δ) (fun _ ↦ 2) 0 0)
      (fun _ ↦ 2) (problemDegenerate.compResidual 1 0 (fun _ ↦ 1 / 2 + δ) (fun _ ↦ 2))).hatQuu =
      Matrix.of (fun _ _ ↦ (28 * δ + 20 * δ ^ 2 - 120 * δ ^ 3) / (1 - 2 * δ)) := by
    have hv := hhat_val
    rw [feasHatQ_def, feasQ_def, show (0 : Fin 1).succ = Fin.last 1 from rfl, hV_last,
      hx0', hu0', hs0'] at hv
    exact hv
  have halpha : (problemDegenerate.feasCoeffs 1 w 0).alpha 0 =
      -(18 * δ ^ 2 - 40 * δ ^ 4) / (28 * δ + 20 * δ ^ 2 - 120 * δ ^ 3) := by
    rw [feasCoeffs_def, feasQ_def, show (0 : Fin 1).succ = Fin.last 1 from rfl, hV_last,
      hx0', hu0', hs0']
    dsimp only
    rw [feasCoeffsOfQ_alpha_eq hC_unit hH_pd'.isUnit]
    have hhatu : (feasHatQOfQ (problemDegenerate.stageQModel 0 (fun _ ↦ 1 / 2 + δ) (fun _ ↦ 2) 0 0)
        (fun _ ↦ 2) (problemDegenerate.compResidual 1 0 (fun _ ↦ 1 / 2 + δ) (fun _ ↦ 2))).hatQu 0 =
        (18 * δ ^ 2 - 40 * δ ^ 4) / (1 - 2 * δ) := by
      rw [feasHatQOfQ_def]
      dsimp only
      rw [StageQModel.Qus_def, hS.2.1, hS.2.2.1, hCinv]
      have hne2 : 1 - 2 * δ ≠ 0 := hden_pos.ne'
      have halg : (1 / 2 + δ - 20 * (1 / 2 + δ) ^ 2 + 20 * (1 / 2 + δ) ^ 3 + 2) -
          (1 * ((-2) / (1 - 2 * δ))) * (2 * (1 / 2 + δ - 1) + 1) =
          (18 * δ ^ 2 - 40 * δ ^ 4) / (1 - 2 * δ) := by field_simp; ring
      simpa [problemDegenerate, compResidual_apply, mulVec, dotProduct, Matrix.mul_apply] using halg
    have hinv_H : ((feasHatQOfQ (problemDegenerate.stageQModel 0 (fun _ ↦ 1 / 2 + δ)
        (fun _ ↦ 2) 0 0) (fun _ ↦ 2)
        (problemDegenerate.compResidual 1 0 (fun _ ↦ 1 / 2 + δ) (fun _ ↦ 2))).hatQuu)⁻¹ =
        Matrix.of (fun _ _ ↦ (1 - 2 * δ) / (28 * δ + 20 * δ ^ 2 - 120 * δ ^ 3)) := by
      rw [hhat_eq]
      refine Matrix.inv_eq_right_inv ?_
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
      have h1 : 28 + δ * 20 - δ ^ 2 * 120 ≠ 0 := by nlinarith
      have h2 : 1 - 2 * δ ≠ 0 := hden_pos.ne'
      have h3 : 28 * δ + 20 * δ ^ 2 - 120 * δ ^ 3 ≠ 0 := hnum_pos.ne'
      have h4 : 1 - δ * 2 ≠ 0 := by linarith
      have halg : ((28 * δ + 20 * δ ^ 2 - 120 * δ ^ 3) / (1 - 2 * δ)) *
          ((1 - 2 * δ) / (28 * δ + 20 * δ ^ 2 - 120 * δ ^ 3)) = 1 := by field_simp
      simpa [Matrix.mul_apply] using halg
    rw [hinv_H]
    simp only [mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.neg_apply, Matrix.of_apply]
    rw [hhatu]
    have h1 : 28 + δ * 20 - δ ^ 2 * 120 ≠ 0 := by nlinarith
    have h2 : 1 - 2 * δ ≠ 0 := hden_pos.ne'
    have h3 : 28 * δ + 20 * δ ^ 2 - 120 * δ ^ 3 ≠ 0 := hnum_pos.ne'
    field_simp
  have hδ2 : δ ^ 2 ≤ (1 / 100) ^ 2 := by nlinarith
  have halpha_le : (problemDegenerate.feasCoeffs 1 w 0).alpha 0 ≤ 0 := by
    rw [halpha, div_nonpos_iff]
    right
    refine ⟨?_, hnum_pos.le⟩
    have : 40 * δ ^ 4 ≤ 40 * (1 / 100) ^ 2 * δ ^ 2 := by nlinarith [sq_nonneg δ]
    nlinarith [sq_nonneg δ]
  have halpha_lb : -(3 / 4 : ℝ) * δ ≤ (problemDegenerate.feasCoeffs 1 w 0).alpha 0 := by
    rw [halpha, neg_mul, le_div_iff₀ hnum_pos]
    have : δ ^ 4 ≤ (1 / 100) ^ 2 * δ ^ 2 := by nlinarith [sq_nonneg δ]
    nlinarith [sq_nonneg δ]
  have hfp := problemDegenerate.feasForwardPass_eq 1 w
  have hbw : (problemDegenerate.feasForwardPass 1 w).x 0 - w.x 0 = 0 := by
    rw [hfp.1, sub_self]
  have hwPlus_strict : problemDegenerate.IsStrictPrimalDualFeasible
      (problemDegenerate.feasForwardPass 1 w) := by
    refine ⟨fun t i ↦ ?_, fun t i ↦ ?_, hfp.2.2.2⟩
    · rw [Fin.eq_zero t, Fin.eq_zero i]
      have hu_eq : (problemDegenerate.feasForwardPass 1 w).u 0 0 =
          1 / 2 + δ + (problemDegenerate.feasCoeffs 1 w 0).alpha 0 := by
        rw [hfp.2.1 0, feasControlPolicy_def, show (0 : Fin 1).castSucc = 0 from rfl, hbw]
        simp [w]
      change (problemDegenerate.feasForwardPass 1 w).u 0 0 - 1 < 0
      linarith
    · rw [Fin.eq_zero t, Fin.eq_zero i, hfp.2.2.1 0, feasDualPolicy_def,
        show (0 : Fin 1).castSucc = 0 from rfl, hbw, Matrix.mulVec_zero, add_zero, one_smul]
      have heta : (problemDegenerate.feasCoeffs 1 w 0).eta 0 =
          (2 / (1 - 2 * δ)) * (2 * δ + 2 * (problemDegenerate.feasCoeffs 1 w 0).alpha 0) := by
        rw [feasCoeffs_def, feasQ_def, show (0 : Fin 1).succ = Fin.last 1 from rfl, hV_last,
          hx0', hu0', hs0']
        dsimp only
        rw [feasCoeffsOfQ_eta_eq hC_unit hH_pd'.isUnit, hCinv, hS.2.1]
        generalize (feasCoeffsOfQ (problemDegenerate.stageQModel 0 (fun _ ↦ 1 / 2 + δ)
          (fun _ ↦ 2) 0 0) (fun _ ↦ 2) (problemDegenerate.compResidual 1 0
          (fun _ ↦ 1 / 2 + δ) (fun _ ↦ 2))).alpha = aVec
        have hne2 : 1 - 2 * δ ≠ 0 := hden_pos.ne'
        have halg : -(((-2) / (1 - 2 * δ)) * ((2 * (1 / 2 + δ - 1) + 1) + (2 * 1) * aVec 0)) =
            (2 / (1 - 2 * δ)) * (2 * δ + 2 * aVec 0) := by field_simp; ring
        simpa [problemDegenerate, compResidual_apply, diagMat_def, mulVec, dotProduct] using halg
      have heta_pos : 0 < (problemDegenerate.feasCoeffs 1 w 0).eta 0 := by
        rw [heta]
        exact mul_pos (div_pos (by norm_num) hden_pos) (by linarith)
      change w.s 0 0 + (problemDegenerate.feasCoeffs 1 w 0).eta 0 > 0
      have hws : w.s 0 0 = 2 := rfl
      linarith
  have hnorm_u : (1 / 4 : ℝ) * δ ≤ ‖problemDegenerate.feasForwardPass 1 w - wStar‖ := by
    have hcomp : ‖(problemDegenerate.feasForwardPass 1 w - wStar).u 0 0‖ ≤
        ‖problemDegenerate.feasForwardPass 1 w - wStar‖ :=
      (norm_le_pi_norm ((problemDegenerate.feasForwardPass 1 w - wStar).u 0) 0).trans
        ((norm_le_pi_norm (problemDegenerate.feasForwardPass 1 w - wStar).u 0).trans
          ((le_max_left _ _).trans (le_max_right _ _)))
    change |(problemDegenerate.feasForwardPass 1 w).u 0 0 - 1 / 2| ≤ _ at hcomp
    have hwu : (problemDegenerate.feasForwardPass 1 w).u 0 0 - 1 / 2 =
        δ + (problemDegenerate.feasCoeffs 1 w 0).alpha 0 := by
      rw [hfp.2.1 0, feasControlPolicy_def, show (0 : Fin 1).castSucc = 0 from rfl, hbw]
      simp [w]; ring
    have hval : (1 / 4 : ℝ) * δ ≤ |(problemDegenerate.feasForwardPass 1 w).u 0 0 - 1 / 2| :=
      (by linarith : (1 / 4 : ℝ) * δ ≤ (problemDegenerate.feasForwardPass 1 w).u 0 0 - 1 / 2).trans
        (le_abs_self _)
    exact hval.trans hcomp
  have hquad := hconv w hw_strict rfl (hnorm_w ▸ min_le_left _ _) hH_pd hwPlus_strict
  have hM_lt : M * δ ^ 2 < (1 / 4 : ℝ) * δ := by
    have hMd : M * δ < 1 / 10 := by
      calc M * δ ≤ M * (1 / (10 * (M + 1))) := mul_le_mul_of_nonneg_left hδ_M hM0
        _ = M / (10 * (M + 1)) := by ring
        _ < 1 / 10 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  rw [hnorm_w] at hquad
  linarith

/-- **Erratum 2 (Infeasible-IPDDP, `ms.tex` lines 396–398, 626–635)**: On `problemDegenerate`
at $\mu = 1$ with $y^\star = 1/2$, Assumption 2 fails ($\hat Q_{uu}^0(w^\star) = 0$) and nearby
strictly dual feasible iterates with $\hat Q_{uu}^0(w) > 0$ and strictly dual feasible $w^+$
converge only linearly. -/
theorem counterexample_thm3_requires_assumption2 :
    let wStar : InfeasTuple 1 1 1 1 := (0, fun _ _ ↦ 1 / 2, fun _ _ ↦ 2, fun _ _ ↦ 1 / 2)
    problemDegenerate.IsC3 ∧
    problemDegenerate.SatisfiesAssumption1 0 0 0 0 0 ∧
    problemDegenerate.IsStrictDualFeasible wStar ∧
    problemDegenerate.infeasStationarityMap 1 wStar = 0 ∧
    ¬ problemDegenerate.SatisfiesAssumption2Infeas 1 wStar ∧
    ¬ ∃ M ≥ 0, ∃ ε > 0, ∀ w : InfeasTuple 1 1 1 1,
      problemDegenerate.IsStrictDualFeasible w → w.x 0 = wStar.x 0 → ‖w - wStar‖ ≤ ε →
      let wPlus := problemDegenerate.infeasForwardPass 1 w
      (problemDegenerate.infeasHatQ 1 w 0).hatQuu.PosDef →
      problemDegenerate.IsStrictDualFeasible wPlus →
        ‖wPlus - wStar‖ ≤ M * ‖w - wStar‖ ^ 2 := by
  intro wStar
  have hC3 := problemDegenerate_isC3
  have hIQ : ∀ x u s vx vxx, problemDegenerate.infeasStageQModel x u s vx vxx =
      problemDegenerate.stageQModel x u s vx vxx := fun _ _ _ _ _ ↦ rfl
  have hS_stage : ∀ u0 : ℝ,
      let uVec : Fin 1 → ℝ := fun _ ↦ u0
      let Q := problemDegenerate.stageQModel 0 uVec (fun _ ↦ 2) 0 0
      Q.Qsu = Matrix.of (fun _ _ ↦ 1) ∧
      Q.Qu = (fun _ ↦ u0 - 20 * u0 ^ 2 + 20 * u0 ^ 3 + 2) ∧
      Q.Quu = Matrix.of (fun _ _ ↦ 1 - 40 * u0 + 60 * u0 ^ 2) := by
    intro u0 uVec Q
    have hD := problemDegenerate_derivs 0 uVec
    have hq1 := hC3.isC2.2.2.1.differentiable (by norm_num) (0, uVec)
    have hc1 := hC3.isC2.2.1.differentiable (by norm_num) (0, uVec)
    refine ⟨hD.2.2.2.1, ?_, ?_⟩
    · ext i; simp [Q, stageQModel, problemDegenerate.stageLagrangianU_eq _ hq1 hc1,
        hD.2.2.2.2.2.2.2.2.2.2.2.1, hD.2.2.2.1, hD.2.2.2.2.2.2.2.1, mulVec, dotProduct]; rfl
    · rw [show Q.Quu = (problemDegenerate.stageQModel 0 uVec (fun _ ↦ 2) 0 0).Quu from rfl,
        stageQModel_Quu, problemDegenerate.stageLagrangianUU_eq hC3.isC2,
        hD.2.2.2.2.2.2.2.2.2.2.2.2, hD.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.1,
        hD.2.2.2.2.2.2.2.2.2.1]
      ext i j; simp; rfl
  have hV_last : ∀ w : InfeasTuple 1 1 1 1,
      problemDegenerate.infeasValueModel 1 w (Fin.last 1) = (0, 0) := fun w ↦ by
    have hD := problemDegenerate_derivs (w.x (Fin.last 1)) 0
    rw [infeasValueModel_last]
    exact Prod.ext hD.1 hD.2.1
  have hYinv : (diagMat (fun _ : Fin 1 ↦ (1 / 2 : ℝ)))⁻¹ = Matrix.of (fun _ _ ↦ 2) := by
    rw [inv_diagMat (fun _ ↦ by norm_num)]
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
  have hstat : problemDegenerate.infeasStationarityMap 1 wStar = 0 := by
    rw [infeasStationarityMap_eq_zero_iff]
    refine ⟨fun t ↦ ?_,
      fun _ ↦ by ext i; simp [wStar, primalResidual_apply, problemDegenerate]; norm_num,
      fun _ ↦ by ext i; simp [wStar, dualResidual_apply]⟩
    rw [Fin.eq_zero t, infeasQ, hIQ, show (0 : Fin 1).succ = Fin.last 1 from rfl, hV_last]
    have hS := hS_stage (1 / 2 : ℝ)
    change (problemDegenerate.stageQModel 0 (fun _ ↦ 1 / 2) (fun _ ↦ 2) 0 0).Qu = 0
    rw [hS.2.1]; ext i; norm_num
  have hnot_as2 : ¬ problemDegenerate.SatisfiesAssumption2Infeas 1 wStar := by
    intro has
    have hpd := has 0
    rw [infeasHatQ, infeasHatQOfQ, infeasQ, hIQ,
      show (0 : Fin 1).succ = Fin.last 1 from rfl, hV_last, posDef_fin1_iff] at hpd
    have hS := hS_stage (1 / 2 : ℝ)
    have hx : wStar.x (0 : Fin 1).castSucc = 0 := rfl
    have hu : wStar.u 0 = fun _ ↦ 1 / 2 := rfl
    have hs : wStar.s 0 = fun _ ↦ 2 := rfl
    have hy : wStar.y 0 = fun _ ↦ 1 / 2 := rfl
    rw [hx, hu, hs, hy] at hpd
    dsimp only at hpd
    rw [StageQModel.Qus_def, hS.2.2, hS.1, hYinv] at hpd
    simp [diagMat_def, Matrix.mul_apply] at hpd; norm_num at hpd
  refine ⟨hC3, problemDegenerate_as1, ⟨fun _ _ ↦ by change (0 : ℝ) < 2; norm_num,
      fun _ _ ↦ by change (0 : ℝ) < 1 / 2; norm_num,
      fun _ ↦ by ext i; simp [problemDegenerate, wStar]⟩, hstat, hnot_as2, ?_⟩
  rintro ⟨M, hM0, ε, hε, hconv⟩
  let δ : ℝ := min ε (min (1 / 100) (1 / (10 * (M + 1))))
  have hδ : 0 < δ := lt_min hε (lt_min (by norm_num) (by positivity))
  have hδ_small : δ ≤ 1 / 100 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_M : δ ≤ 1 / (10 * (M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  let w : InfeasTuple 1 1 1 1 := (0, fun _ _ ↦ 1 / 2 + δ, fun _ _ ↦ 2, fun _ _ ↦ 1 / 2)
  have hnorm_w : ‖w - wStar‖ = δ := by
    have hu : ‖(fun _ _ : Fin 1 ↦ 1 / 2 + δ) - fun _ _ ↦ (1 / 2 : ℝ)‖ = δ := by
      have hsub : ((fun _ _ : Fin 1 ↦ 1 / 2 + δ) - fun _ _ ↦ (1 / 2 : ℝ)) = fun _ _ ↦ δ := by
        ext _ _; dsimp; ring
      rw [hsub, Pi.norm_def]
      simp [Real.norm_of_nonneg hδ.le]
    change max ‖(0 : Fin 2 → Fin 1 → ℝ) - 0‖
      (max ‖(fun _ _ : Fin 1 ↦ 1 / 2 + δ) - fun _ _ ↦ (1 / 2 : ℝ)‖
        (max ‖(fun _ _ : Fin 1 ↦ (2 : ℝ)) - fun _ _ ↦ 2‖
          ‖(fun _ _ : Fin 1 ↦ (1 / 2 : ℝ)) - fun _ _ ↦ 1 / 2‖)) = δ
    rw [hu]; simp [hδ.le]
  have hw_strict : problemDegenerate.IsStrictDualFeasible w :=
    ⟨fun _ _ ↦ by change (0 : ℝ) < 2; norm_num,
      fun _ _ ↦ by change (0 : ℝ) < 1 / 2; norm_num,
      fun _ ↦ by ext i; simp [problemDegenerate, w]⟩
  have hS := hS_stage (1 / 2 + δ)
  have hx0' : w.x (0 : Fin 1).castSucc = 0 := rfl
  have hu0' : w.u 0 = fun _ ↦ 1 / 2 + δ := rfl
  have hs0' : w.s 0 = fun _ ↦ 2 := rfl
  have hy0' : w.y 0 = fun _ ↦ 1 / 2 := rfl
  have hhat_val : (problemDegenerate.infeasHatQ 1 w 0).hatQuu =
      Matrix.of (fun _ _ ↦ 20 * δ + 60 * δ ^ 2) := by
    rw [infeasHatQ, infeasHatQOfQ, infeasQ, hIQ,
      show (0 : Fin 1).succ = Fin.last 1 from rfl, hV_last, hx0', hu0', hs0', hy0']
    dsimp only
    rw [StageQModel.Qus_def, hS.2.2, hS.1, hYinv]
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [diagMat_def, Matrix.mul_apply]; ring
  have hden_pos : 0 < 20 * δ + 60 * δ ^ 2 := by positivity
  have hH_pd : (problemDegenerate.infeasHatQ 1 w 0).hatQuu.PosDef := by
    rw [hhat_val, posDef_fin1_iff]; exact hden_pos
  have hH_pd' : (infeasHatQOfQ (problemDegenerate.stageQModel 0 (fun _ ↦ 1 / 2 + δ) (fun _ ↦ 2) 0 0)
      (fun _ ↦ 2) (fun _ ↦ 1 / 2) (infeasElimResidual (fun _ ↦ 2)
        (problemDegenerate.primalResidual 0 (fun _ ↦ 1 / 2 + δ) (fun _ ↦ 1 / 2))
        (dualResidual 1 (fun _ ↦ 2) (fun _ ↦ 1 / 2)))).hatQuu.PosDef := by
    have hpd := hH_pd
    rw [infeasHatQ, infeasQ, hIQ, show (0 : Fin 1).succ = Fin.last 1 from rfl,
      hV_last, hx0', hu0', hs0', hy0'] at hpd
    exact hpd
  have hhat_eq : (infeasHatQOfQ (problemDegenerate.stageQModel 0 (fun _ ↦ 1 / 2 + δ) (fun _ ↦ 2)
        0 0) (fun _ ↦ 2) (fun _ ↦ 1 / 2) (infeasElimResidual (fun _ ↦ 2)
        (problemDegenerate.primalResidual 0 (fun _ ↦ 1 / 2 + δ) (fun _ ↦ 1 / 2))
        (dualResidual 1 (fun _ ↦ 2) (fun _ ↦ 1 / 2)))).hatQuu =
      Matrix.of (fun _ _ ↦ 20 * δ + 60 * δ ^ 2) := by
    have hv := hhat_val
    rw [infeasHatQ, infeasQ, hIQ, show (0 : Fin 1).succ = Fin.last 1 from rfl,
      hV_last, hx0', hu0', hs0', hy0'] at hv
    exact hv
  have halpha : (problemDegenerate.infeasCoeffs 1 w 0).alpha 0 =
      -(10 * δ ^ 2 + 20 * δ ^ 3) / (20 * δ + 60 * δ ^ 2) := by
    rw [infeasCoeffs, infeasQ, hIQ, show (0 : Fin 1).succ = Fin.last 1 from rfl,
      hV_last, hx0', hu0', hs0', hy0']
    dsimp only
    rw [infeasCoeffsOfQ_alpha_eq _ _ _ _ _ (fun _ ↦ by norm_num) hH_pd']
    have hhatu : (infeasHatQOfQ (problemDegenerate.stageQModel 0 (fun _ ↦ 1 / 2 + δ) (fun _ ↦ 2)
        0 0) (fun _ ↦ 2) (fun _ ↦ 1 / 2) (infeasElimResidual (fun _ ↦ 2)
          (problemDegenerate.primalResidual 0 (fun _ ↦ 1 / 2 + δ) (fun _ ↦ 1 / 2))
          (dualResidual 1 (fun _ ↦ 2) (fun _ ↦ 1 / 2)))).hatQu 0 =
        10 * δ ^ 2 + 20 * δ ^ 3 := by
      rw [infeasHatQOfQ]
      dsimp only
      rw [StageQModel.Qus_def, hS.1, hS.2.1, hYinv]
      simp [problemDegenerate, infeasElimResidual_def, primalResidual_apply, dualResidual_apply,
        mulVec, dotProduct, Matrix.mul_apply]
      ring
    have hinv_H : ((infeasHatQOfQ (problemDegenerate.stageQModel 0 (fun _ ↦ 1 / 2 + δ) (fun _ ↦ 2)
        0 0) (fun _ ↦ 2) (fun _ ↦ 1 / 2) (infeasElimResidual (fun _ ↦ 2)
          (problemDegenerate.primalResidual 0 (fun _ ↦ 1 / 2 + δ) (fun _ ↦ 1 / 2))
          (dualResidual 1 (fun _ ↦ 2) (fun _ ↦ 1 / 2)))).hatQuu)⁻¹ =
        Matrix.of (fun _ _ ↦ (20 * δ + 60 * δ ^ 2)⁻¹) := by
      rw [hhat_eq]
      refine Matrix.inv_eq_right_inv ?_
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
      simp [Matrix.mul_apply, mul_inv_cancel₀ hden_pos.ne']
    rw [hinv_H, Matrix.neg_mulVec]
    simp only [mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.of_apply, Pi.neg_apply]
    rw [hhatu]; simp only [div_eq_mul_inv]; ring
  have halpha_le : (problemDegenerate.infeasCoeffs 1 w 0).alpha 0 ≤ 0 := by
    rw [halpha, div_nonpos_iff]; right; exact ⟨neg_nonpos.mpr (by positivity), hden_pos.le⟩
  have halpha_lb : -(1 / 2 : ℝ) * δ ≤ (problemDegenerate.infeasCoeffs 1 w 0).alpha 0 := by
    rw [halpha, neg_mul, le_div_iff₀ hden_pos]; nlinarith [sq_nonneg δ]
  have hfp := problemDegenerate.infeasForwardPass_eq 1 w
  have hbw : (problemDegenerate.infeasForwardPass 1 w).x 0 - w.x 0 = 0 := by
    rw [hfp.1, sub_self]
  have hwPlus_strict : problemDegenerate.IsStrictDualFeasible
      (problemDegenerate.infeasForwardPass 1 w) := by
    have hunit : IsUnit (infeasSystemMatrix (problemDegenerate.infeasQ 1 w 0) (w.s 0) (w.y 0)) := by
      refine isUnit_infeasSystemMatrix _
        (rhat := infeasElimResidual (fun _ ↦ 2)
          (problemDegenerate.primalResidual 0 (fun _ ↦ 1 / 2 + δ) (fun _ ↦ 1 / 2))
          (dualResidual 1 (fun _ ↦ 2) (fun _ ↦ 1 / 2)))
        (fun _ ↦ by change (0 : ℝ) < 1 / 2; norm_num) ?_
      rw [infeasQ, hIQ, show (0 : Fin 1).succ = Fin.last 1 from rfl, hV_last,
        hx0', hu0', hs0', hy0']
      exact hH_pd'
    have hx00 : w.x 0 = 0 := rfl
    refine ⟨fun t i ↦ ?_, fun t i ↦ ?_, hfp.2.2.2.2⟩
    · rw [Fin.eq_zero t, Fin.eq_zero i, hfp.2.2.1 0, infeasDualPolicy,
        show (0 : Fin 1).castSucc = 0 from rfl, hbw, Matrix.mulVec_zero, add_zero, one_smul]
      have heta : (problemDegenerate.infeasCoeffs 1 w 0).eta 0 =
          2 * (2 * δ + 2 * (problemDegenerate.infeasCoeffs 1 w 0).alpha 0) := by
        rw [infeasQ, hIQ, show (0 : Fin 1).succ = Fin.last 1 from rfl, hV_last] at hunit
        rw [infeasCoeffs, infeasQ, hIQ,
          show (0 : Fin 1).succ = Fin.last 1 from rfl, hV_last]
        dsimp only
        have heq := infeasCoeffsOfQ_eta_eq (problemDegenerate.stageQModel 0 (w.u 0) (w.s 0) 0 0)
          (w.s 0) (w.y 0) (problemDegenerate.primalResidual (w.x 0) (w.u 0) (w.y 0))
          (dualResidual 1 (w.s 0) (w.y 0)) (fun _ ↦ by change (0 : ℝ) < 1 / 2; norm_num) hunit
        change (infeasCoeffsOfQ (problemDegenerate.stageQModel 0 (w.u 0) (w.s 0) 0 0)
          (w.s 0) (w.y 0) (problemDegenerate.primalResidual (w.x 0) (w.u 0) (w.y 0))
          (dualResidual 1 (w.s 0) (w.y 0))).eta 0 = _
        rw [heq, hx0', hx00, hu0', hs0', hy0', hYinv, hS.1]
        generalize (infeasCoeffsOfQ (problemDegenerate.stageQModel 0 (fun _ ↦ 1 / 2 + δ) (fun _ ↦ 2)
          0 0) (fun _ ↦ 2) (fun _ ↦ 1 / 2) (problemDegenerate.primalResidual 0
          (fun _ ↦ 1 / 2 + δ) (fun _ ↦ 1 / 2))
          (dualResidual 1 (fun _ ↦ 2) (fun _ ↦ 1 / 2))).alpha = aVec
        simp [problemDegenerate, infeasElimResidual_def, primalResidual_apply, dualResidual_apply,
          diagMat_def, mulVec, dotProduct, Matrix.mul_apply]
        ring
      have heta_pos : 0 < (problemDegenerate.infeasCoeffs 1 w 0).eta 0 := by
        rw [heta]; linarith
      change w.s 0 0 + (problemDegenerate.infeasCoeffs 1 w 0).eta 0 > 0
      have hws : w.s 0 0 = 2 := rfl
      linarith
    · rw [Fin.eq_zero t, Fin.eq_zero i, hfp.2.2.2.1 0, infeasSlackPolicy,
        show (0 : Fin 1).castSucc = 0 from rfl, hbw, Matrix.mulVec_zero, add_zero, one_smul]
      have hchi : (problemDegenerate.infeasCoeffs 1 w 0).chi 0 =
          -δ - (problemDegenerate.infeasCoeffs 1 w 0).alpha 0 := by
        rw [infeasQ, hIQ, show (0 : Fin 1).succ = Fin.last 1 from rfl, hV_last] at hunit
        rw [infeasCoeffs, infeasQ, hIQ,
          show (0 : Fin 1).succ = Fin.last 1 from rfl, hV_last]
        dsimp only
        have heq := infeasCoeffsOfQ_chi_eq (problemDegenerate.stageQModel 0 (w.u 0) (w.s 0) 0 0)
          (w.s 0) (w.y 0) (problemDegenerate.primalResidual (w.x 0) (w.u 0) (w.y 0))
          (dualResidual 1 (w.s 0) (w.y 0)) hunit
        change (infeasCoeffsOfQ (problemDegenerate.stageQModel 0 (w.u 0) (w.s 0) 0 0)
          (w.s 0) (w.y 0) (problemDegenerate.primalResidual (w.x 0) (w.u 0) (w.y 0))
          (dualResidual 1 (w.s 0) (w.y 0))).chi 0 = _
        rw [heq, hx0', hx00, hu0', hs0', hy0', hS.1]
        generalize (infeasCoeffsOfQ (problemDegenerate.stageQModel 0 (fun _ ↦ 1 / 2 + δ) (fun _ ↦ 2)
          0 0) (fun _ ↦ 2) (fun _ ↦ 1 / 2) (problemDegenerate.primalResidual 0
          (fun _ ↦ 1 / 2 + δ) (fun _ ↦ 1 / 2))
          (dualResidual 1 (fun _ ↦ 2) (fun _ ↦ 1 / 2))).alpha = aVec
        simp [problemDegenerate, primalResidual_apply, mulVec, dotProduct]
        ring
      change w.y 0 0 + (problemDegenerate.infeasCoeffs 1 w 0).chi 0 > 0
      have hwy : w.y 0 0 = 1 / 2 := rfl
      linarith
  have hnorm_u : (1 / 2 : ℝ) * δ ≤ ‖problemDegenerate.infeasForwardPass 1 w - wStar‖ := by
    have hcomp : ‖(problemDegenerate.infeasForwardPass 1 w - wStar).u 0 0‖ ≤
        ‖problemDegenerate.infeasForwardPass 1 w - wStar‖ :=
      (norm_le_pi_norm ((problemDegenerate.infeasForwardPass 1 w - wStar).u 0) 0).trans
        ((norm_le_pi_norm (problemDegenerate.infeasForwardPass 1 w - wStar).u 0).trans
          ((le_max_left _ _).trans (le_max_right _ _)))
    change |(problemDegenerate.infeasForwardPass 1 w).u 0 0 - 1 / 2| ≤ _ at hcomp
    have hwu : (problemDegenerate.infeasForwardPass 1 w).u 0 0 - 1 / 2 =
        δ + (problemDegenerate.infeasCoeffs 1 w 0).alpha 0 := by
      rw [hfp.2.1 0, infeasControlPolicy, show (0 : Fin 1).castSucc = 0 from rfl, hbw]
      simp [w]; ring
    have hval : (1 / 2 : ℝ) * δ ≤ |(problemDegenerate.infeasForwardPass 1 w).u 0 0 - 1 / 2| :=
      (by linarith :
        (1 / 2 : ℝ) * δ ≤ (problemDegenerate.infeasForwardPass 1 w).u 0 0 - 1 / 2).trans
        (le_abs_self _)
    exact hval.trans hcomp
  have hquad := hconv w hw_strict rfl (hnorm_w ▸ min_le_left _ _) hH_pd hwPlus_strict
  have hM_lt : M * δ ^ 2 < (1 / 2 : ℝ) * δ := by
    have hMd : M * δ < 1 / 10 := by
      calc M * δ ≤ M * (1 / (10 * (M + 1))) := mul_le_mul_of_nonneg_left hδ_M hM0
        _ = M / (10 * (M + 1)) := by ring
        _ < 1 / 10 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  rw [hnorm_w] at hquad
  linarith

end CounterexampleAssumption2

/-! ### 2. Counterexample 3: Strict Contraction Boundary (`w = wStar`) -/

section BoundaryCounterexamples

/-- **Erratum 3 (Feasible-IPDDP, `\eqref{thm1:eq}`, lines 450–456, 512)**:
At $w = w^\star$ on `nonlinearHorizon2Problem` (which satisfies `IsC3`, strict primal-dual
feasibility, $F(w^\star, 1) = 0$, and Assumption 2), every un-repaired hypothesis of Theorem 2
holds, yet $\|w^+ - w^\star\| < \|w - w^\star\|$ reduces to $0 < 0$. -/
theorem counterexample_thm2_boundary_eq :
    let wStar := nonlinearHorizon2FeasStar
    nonlinearHorizon2Problem.IsC3 ∧
    nonlinearHorizon2Problem.IsStrictPrimalDualFeasible wStar ∧
    nonlinearHorizon2Problem.feasStationarityMap 1 wStar = 0 ∧
    nonlinearHorizon2Problem.SatisfiesAssumption2Feas 1 wStar ∧
    ∀ M ≥ 0, ∀ ε > 0, ∃ w : FeasTuple 1 1 1 2,
      nonlinearHorizon2Problem.IsStrictPrimalDualFeasible w ∧
      w.x 0 = wStar.x 0 ∧ ‖w - wStar‖ ≤ ε ∧
      let wPlus := nonlinearHorizon2Problem.feasForwardPass 1 w
      nonlinearHorizon2Problem.IsStrictPrimalDualFeasible wPlus ∧
      ‖wPlus - wStar‖ ≤ M * ‖w - wStar‖ ^ 2 ∧
      ¬ (‖wPlus - wStar‖ < ‖w - wStar‖) := by
  obtain ⟨hC3, hstrict, hstat, has2, _⟩ := nonvacuous_nonlinear_horizon2
  refine ⟨hC3, hstrict, hstat, has2, fun M _ ε hε ↦ ?_⟩
  refine ⟨nonlinearHorizon2FeasStar, hstrict, rfl, ?_, ?_, ?_, ?_⟩
  · simpa using hε.le
  · rw [nonlinearHorizon2Problem.feasForwardPass_fixedPoint_of_stationarity 1
      hstrict.isPrimalDualFeasible hstat]
    exact hstrict
  · rw [nonlinearHorizon2Problem.feasForwardPass_fixedPoint_of_stationarity 1
      hstrict.isPrimalDualFeasible hstat]
    simp
  · rw [nonlinearHorizon2Problem.feasForwardPass_fixedPoint_of_stationarity 1
      hstrict.isPrimalDualFeasible hstat]
    simp

/-- **Erratum 3 (Infeasible-IPDDP, `\eqref{lem1:eq}`, lines 627–634)**:
At $w = w^\star$ on `nonlinearHorizon2Problem` (which satisfies `IsC3`, strict dual feasibility,
$F(w^\star, 1) = 0$, and Assumption 2), every un-repaired hypothesis of Theorem 3 holds, yet
$\|w^+ - w^\star\| < \|w - w^\star\|$ reduces to $0 < 0$. -/
theorem counterexample_thm3_boundary_eq :
    let wStar := nonlinearHorizon2InfeasStar
    nonlinearHorizon2Problem.IsC3 ∧
    nonlinearHorizon2Problem.IsStrictDualFeasible wStar ∧
    nonlinearHorizon2Problem.infeasStationarityMap 1 wStar = 0 ∧
    nonlinearHorizon2Problem.SatisfiesAssumption2Infeas 1 wStar ∧
    ∀ M ≥ 0, ∀ ε > 0, ∃ w : InfeasTuple 1 1 1 2,
      nonlinearHorizon2Problem.IsStrictDualFeasible w ∧
      w.x 0 = wStar.x 0 ∧ ‖w - wStar‖ ≤ ε ∧
      let wPlus := nonlinearHorizon2Problem.infeasForwardPass 1 w
      nonlinearHorizon2Problem.IsStrictDualFeasible wPlus ∧
      ‖wPlus - wStar‖ ≤ M * ‖w - wStar‖ ^ 2 ∧
      ¬ (‖wPlus - wStar‖ < ‖w - wStar‖) := by
  obtain ⟨hC3, _, _, _, hstrict, hstat, has2⟩ := nonvacuous_nonlinear_horizon2
  refine ⟨hC3, hstrict, hstat, has2, fun M _ ε hε ↦ ?_⟩
  refine ⟨nonlinearHorizon2InfeasStar, hstrict, rfl, ?_, ?_, ?_, ?_⟩
  · simpa using hε.le
  · rw [nonlinearHorizon2Problem.infeasForwardPass_fixedPoint_of_stationarity 1
      hstrict.isDualFeasible.2.2 hstat]
    exact hstrict
  · rw [nonlinearHorizon2Problem.infeasForwardPass_fixedPoint_of_stationarity 1
      hstrict.isDualFeasible.2.2 hstat]
    simp
  · rw [nonlinearHorizon2Problem.infeasForwardPass_fixedPoint_of_stationarity 1
      hstrict.isDualFeasible.2.2 hstat]
    simp

end BoundaryCounterexamples

end Papers.arxiv_2004_12710
