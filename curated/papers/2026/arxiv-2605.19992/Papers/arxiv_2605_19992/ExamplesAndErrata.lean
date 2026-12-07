module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchun Bi, Jun Zheng, Guchuan Zhu, Jiye
   Zhang, "Robust synchronization for multi-agent systems governed by PDEs with observable and
   unobservable disturbances", arXiv:2605.19992 (v1), https://arxiv.org/abs/2605.19992. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19992.ClosedLoopISS
public import Papers.arxiv_2605_19992.H2Evolution

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Section 3 Counterexamples and Section 6 Non-Vacuity Benchmark

Formalizes the compiling counterexamples to literal statements in Section 3 (Equations (12) and
(15)) of `arXiv:2605.19992v1` and verifies simultaneous satisfaction of Theorems 3.1–3.4 on the
Section 6 five-agent closed-loop benchmark under standard Lean axioms. Section 4 well-posedness
and compatibility counterexamples live in `ErratumForcing`, `WellPosednessErrata`,
`ClosedLoopErrata`, and `OmittedObsErrata`.
-/

public section
noncomputable section
open Set
namespace Papers.arxiv_2605_19992

private lemma isC1Ici_const (c : ℝ) : IsC1Ici (fun _ : ℝ ↦ c) :=
  ⟨continuousOn_const, differentiable_const c, by
    rw [show deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ c]
    exact continuousOn_const⟩

private lemma isC1Ici_exp_scaled (c₀ γ : ℝ) : IsC1Ici (fun t : ℝ ↦ c₀ * Real.exp (γ * t)) := by
  refine ⟨by fun_prop, by fun_prop, ?_⟩
  rw [show deriv (fun t : ℝ ↦ c₀ * Real.exp (γ * t)) =
      fun t ↦ c₀ * (Real.exp (γ * t) * γ) from funext fun t ↦
    (((((hasDerivAt_id' t).const_mul γ).exp).const_mul c₀).congr_deriv (by ring)).deriv]
  fun_prop

private lemma isC2On_affine (c a b : ℝ) : IsC2On (Icc 0 1) (fun x : ℝ ↦ c * (a + b * x)) := by
  have hd1 : deriv (fun x : ℝ ↦ c * (a + b * x)) = fun _ ↦ c * b := funext fun x ↦
    ((((hasDerivAt_const x a).add ((hasDerivAt_id' x).const_mul b)).const_mul c).congr_deriv
      (by ring)).deriv
  refine ⟨by fun_prop, by rw [hd1]; exact differentiable_const _, ?_⟩
  rw [hd1, show deriv (fun _ : ℝ ↦ c * b) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ _]
  exact continuousOn_const

private lemma isC2On_sub {f g : ℝ → ℝ} {S : Set ℝ} (hf : IsC2On S f) (hg : IsC2On S g) :
    IsC2On S (fun x ↦ f x - g x) := by
  have hd1 : deriv (fun x ↦ f x - g x) = fun x ↦ deriv f x - deriv g x :=
    funext fun x ↦ deriv_sub (hf.1 x) (hg.1 x)
  have hd2 : deriv (deriv (fun x ↦ f x - g x)) = fun x ↦ deriv (deriv f) x - deriv (deriv g) x := by
    rw [hd1]; exact funext fun x ↦ deriv_sub (hf.2.1 x) (hg.2.1 x)
  refine ⟨hf.1.sub hg.1, ?_, ?_⟩
  · rw [hd1]; exact hf.2.1.sub hg.2.1
  · rw [hd2]; exact hf.2.2.sub hg.2.2

/-! ### Section 1: Erratum #1 — Literal middle term in Theorem 3.1 (Equation (12)) -/

/-- Counterexample demonstrating the statement erratum in the middle term of Theorem 3.1
(Equation (12)) on a two-agent system ($N = 2$) satisfying all standing regularity and
compatibility hypotheses. -/
theorem theorem_3_1_middle_term_counterexample :
    ∃ (P : MASParams 2) (u v qHat : Fin 2 → ℝ → ℝ → ℝ) (uRef : ℝ → ℝ → ℝ)
      (f : Fin 2 → ℝ → ℝ → ℝ) (q d₀ d₁ : Fin 2 → ℝ → ℝ) (r : ℝ → ℝ)
      (u₀ v₀ qHat₀ : Fin 2 → ℝ → ℝ) (uRef₀ : ℝ → ℝ),
      IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀ ∧
      SatisfiesCompatibilityConditions P u₀ v₀ qHat₀ uRef₀ q d₀ d₁ r ∧
      IsC1Ici r ∧ (∀ i, IsC1Ici (q i)) ∧ (∀ i, IsC1Ici (d₀ i)) ∧ (∀ i, IsC1Ici (d₁ i)) ∧
      IsC2On (Icc 0 1) uRef₀ ∧ (∀ i, IsC2On (Icc 0 1) (u₀ i)) ∧
      (∀ i, IsC2On (Icc 0 1) (v₀ i)) ∧ (∀ i, IsC2On (Icc 0 1) (qHat₀ i)) ∧
      MemH2 (toScalarL2 uRef₀) ∧ (∀ i, MemH2 (toScalarL2 (u₀ i))) ∧
      (∀ i, MemH2 (toScalarL2 (v₀ i))) ∧ (∀ i, MemH2 (toScalarL2 (qHat₀ i))) ∧
      (∀ i, MemH2 (toScalarL2 (trackingErrorInit u₀ uRef₀ i))) ∧
      ∀ σ ∈ Ioo (0 : ℝ) P.lam, ∀ t > 0,
        Real.exp (-σ * t) * normC01 (observerErrorInit u₀ v₀ qHat₀ 0) +
          (1 / (P.lam - σ)) * normCQt t (f 0) < normC01 (fun x ↦ q 0 t - qHat 0 x t) := by
  let P : MASParams 2 := ⟨1, 1, 1, ![1 / 2, 1 / 2], zero_lt_one, zero_lt_one, zero_lt_one,
    fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩
  obtain ⟨hcl, hcc⟩ := closedLoop_exp_linear_family P rfl 0 (-1) 1 (by norm_num)
  have huRef_c2 : IsC2On (Icc 0 1) (fun x : ℝ ↦ (0 : ℝ) * (1 + (-1 / 2) * x)) :=
    isC2On_affine 0 1 (-1 / 2)
  have hu_c2 : IsC2On (Icc 0 1) (fun x : ℝ ↦ (0 : ℝ) * (1 + (-1 / 2) * x)) :=
    isC2On_affine 0 1 (-1 / 2)
  have hv_c2 : IsC2On (Icc 0 1) (fun x : ℝ ↦ (-1 : ℝ) * (1 + (-1 / 2) * x)) :=
    isC2On_affine (-1) 1 (-1 / 2)
  have hqHat_c2 : IsC2On (Icc 0 1) (fun x : ℝ ↦ (1 : ℝ) * (1 + (-1 / 2) * x)) :=
    isC2On_affine 1 1 (-1 / 2)
  have htr_c2 (i : Fin 2) : IsC2On (Icc 0 1) (trackingErrorInit
      (fun (_ : Fin 2) x ↦ (0 : ℝ) * (1 + (-1 / 2) * x))
      (fun x ↦ (0 : ℝ) * (1 + (-1 / 2) * x)) i) := by
    rw [show trackingErrorInit (fun (_ : Fin 2) x ↦ (0 : ℝ) * (1 + (-1 / 2) * x))
      (fun x ↦ (0 : ℝ) * (1 + (-1 / 2) * x)) i = fun x ↦
        (0 : ℝ) * (1 + (-1 / 2) * x) - (0 : ℝ) * (1 + (-1 / 2) * x) from
      funext fun x ↦ trackingErrorInit_def _ _ i x]
    exact isC2On_sub hu_c2 huRef_c2
  refine ⟨P, _, _, _, _, _, _, _, _, _, _, _, _, _, hcl, hcc,
    isC1Ici_exp_scaled 0 (-P.lam), fun _ ↦ isC1Ici_exp_scaled 1 (-P.lam),
    fun _ ↦ isC1Ici_const 0, fun _ ↦ isC1Ici_const 0,
    huRef_c2, fun _ ↦ hu_c2, fun _ ↦ hv_c2, fun _ ↦ hqHat_c2,
    mem_H2_of_c2 huRef_c2.1 huRef_c2.2.1 huRef_c2.2.2,
    fun _ ↦ mem_H2_of_c2 hu_c2.1 hu_c2.2.1 hu_c2.2.2,
    fun _ ↦ mem_H2_of_c2 hv_c2.1 hv_c2.2.1 hv_c2.2.2,
    fun _ ↦ mem_H2_of_c2 hqHat_c2.1 hqHat_c2.2.1 hqHat_c2.2.2,
    fun i ↦ mem_H2_of_c2 (htr_c2 i).1 (htr_c2 i).2.1 (htr_c2 i).2.2,
    fun σ _ t ht ↦ ?_⟩
  have hinit : observerErrorInit (fun (_ : Fin 2) x ↦ (0 : ℝ) * (1 + (-1 / 2) * x))
      (fun (_ : Fin 2) x ↦ (-1 : ℝ) * (1 + (-1 / 2) * x))
      (fun (_ : Fin 2) x ↦ (1 : ℝ) * (1 + (-1 / 2) * x)) (0 : Fin 2) = fun _ ↦ 0 := by
    ext x; rw [observerErrorInit_def]; ring
  rw [hinit, normC01_zero, mul_zero, zero_add, normCQt_zero ht.le, mul_zero]
  have hc : ContinuousOn (fun x ↦ (1 : ℝ) * Real.exp (-P.lam * t) -
      (1 : ℝ) * Real.exp (-P.lam * t) * (1 + (-1 / 2) * x)) (Icc 0 1) := by fun_prop
  have hpos : 0 < |(1 : ℝ) * Real.exp (-P.lam * t) -
      (1 : ℝ) * Real.exp (-P.lam * t) * (1 + (-1 / 2) * (1 : ℝ))| := by
    rw [show (1 : ℝ) * Real.exp (-P.lam * t) - (1 : ℝ) * Real.exp (-P.lam * t) *
      (1 + (-1 / 2) * (1 : ℝ)) = (1 / 2) * Real.exp (-P.lam * t) by ring]
    exact abs_pos.mpr (mul_pos (by norm_num) (Real.exp_pos _)).ne'
  exact hpos.trans_le (abs_le_normC01 hc ⟨zero_le_one, le_rfl⟩)

/-! ### Section 2: Erratum #2 — Unmaximized $\widetilde{\mathcal{C}}_i$ in Theorem 3.3 (Eq. (15)) -/

private lemma hasDerivAt_sinh_scaled (B x : ℝ) : HasDerivAt
    (fun y ↦ B * (Real.exp y - Real.exp (-y))) (B * (Real.exp x + Real.exp (-x))) x :=
  (((Real.hasDerivAt_exp x).sub (hasDerivAt_neg x).exp).const_mul B).congr_deriv (by ring)

private lemma hasDerivAt_cosh_scaled (B x : ℝ) : HasDerivAt
    (fun y ↦ B * (Real.exp y + Real.exp (-y))) (B * (Real.exp x - Real.exp (-x))) x :=
  (((Real.hasDerivAt_exp x).add (hasDerivAt_neg x).exp).const_mul B).congr_deriv (by ring)

private lemma isC2On_sinh_scaled (B : ℝ) :
    IsC2On (Icc 0 1) (fun x ↦ B * (Real.exp x - Real.exp (-x))) := by
  have hd1 : deriv (fun x ↦ B * (Real.exp x - Real.exp (-x))) =
      fun x ↦ B * (Real.exp x + Real.exp (-x)) :=
    funext fun x ↦ (hasDerivAt_sinh_scaled B x).deriv
  have hd2 : deriv (deriv (fun x ↦ B * (Real.exp x - Real.exp (-x)))) =
      fun x ↦ B * (Real.exp x - Real.exp (-x)) := by
    rw [hd1]; exact funext fun x ↦ (hasDerivAt_cosh_scaled B x).deriv
  refine ⟨fun x ↦ (hasDerivAt_sinh_scaled B x).differentiableAt, ?_, ?_⟩
  · rw [hd1]; exact fun x ↦ (hasDerivAt_cosh_scaled B x).differentiableAt
  · rw [hd2]; fun_prop

private lemma isClassicalParabolicField_sinh_scaled (B : ℝ) :
    IsClassicalParabolicField (fun x _ ↦ B * (Real.exp x - Real.exp (-x))) where
  continuousOn := by fun_prop
  differentiable_x _ _ := fun y _ ↦
    (hasDerivAt_sinh_scaled B y).differentiableAt.differentiableWithinAt
  differentiable_xx _ _ :=
    have hd1 : Set.EqOn (partialX (fun x _ ↦ B * (Real.exp x - Real.exp (-x))) · _)
        (fun y ↦ B * (Real.exp y + Real.exp (-y))) (Icc 0 1) := fun y hy ↦
      partialX_eq_of_hasDerivAt hy (hasDerivAt_sinh_scaled B y)
    (show DifferentiableOn ℝ (fun y ↦ B * (Real.exp y + Real.exp (-y))) (Icc 0 1) from
      fun y _ ↦ (hasDerivAt_cosh_scaled B y).differentiableAt.differentiableWithinAt).congr hd1
  differentiable_t _ _ := differentiableOn_const _
  continuousOn_partialX := by
    have hc : ContinuousOn (fun p : ℝ × ℝ ↦ B * (Real.exp p.1 + Real.exp (-p.1))) qBarInfty := by
      fun_prop
    exact hc.congr fun p hp ↦ by
      dsimp only [Function.uncurry]
      exact partialX_eq_of_hasDerivAt (u := fun x _ ↦ B * (Real.exp x - Real.exp (-x)))
        (t := p.2) hp.1 (hasDerivAt_sinh_scaled B p.1)
  continuousOn_partialXX := by
    have hc : ContinuousOn (fun p : ℝ × ℝ ↦ B * (Real.exp p.1 - Real.exp (-p.1))) qBarInfty := by
      fun_prop
    refine hc.congr fun p hp ↦ ?_
    dsimp only [Function.uncurry]; rw [partialXX_def]
    have hd1 : Set.EqOn (fun y ↦ partialX (fun z _ ↦ B * (Real.exp z - Real.exp (-z))) y p.2)
        (fun y ↦ B * (Real.exp y + Real.exp (-y))) (Icc 0 1) := fun y hy ↦
      partialX_eq_of_hasDerivAt (u := fun x _ ↦ B * (Real.exp x - Real.exp (-x)))
        hy (hasDerivAt_sinh_scaled B y)
    rw [derivWithin_congr hd1 (hd1 hp.1)]
    exact (hasDerivAt_cosh_scaled B p.1).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one p.1 hp.1)
  continuousOn_partialT := by
    refine (continuousOn_const (s := qBarInfty) (c := (0 : ℝ))).congr fun p hp ↦ ?_
    dsimp only [Function.uncurry]
    exact partialT_eq_of_hasDerivAt (u := fun x _ ↦ B * (Real.exp x - Real.exp (-x)))
      (x := p.1) hp.2 (hasDerivAt_const p.2 _)

private lemma normC01_sinh_scaled (B : ℝ) :
    normC01 (fun x ↦ B * (Real.exp x - Real.exp (-x))) = |B| * (Real.exp 1 - Real.exp (-1)) := by
  have he1 : 0 ≤ Real.exp 1 - Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_exp.mpr (by norm_num))
  refine le_antisymm (normC01_le fun x hx ↦ ?_) ?_
  · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [hx.1])))]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (Real.exp_le_exp.mpr hx.2)
      (Real.exp_le_exp.mpr (by linarith [hx.2]))) (abs_nonneg B)
  · have hc : ContinuousOn (fun x ↦ B * (Real.exp x - Real.exp (-x))) (Icc 0 1) := by fun_prop
    simpa [abs_mul, abs_of_nonneg he1] using abs_le_normC01 hc ⟨zero_le_one, le_rfl⟩

/-- Counterexample demonstrating the statement erratum in Theorem 3.3 (Equation (15)) under all
standing regularity and compatibility hypotheses. -/
theorem theorem_3_3_unmaximized_tildeCalC_counterexample :
    ∃ (P : MASParams 4) (u v qHat : Fin 4 → ℝ → ℝ → ℝ) (uRef : ℝ → ℝ → ℝ)
      (f : Fin 4 → ℝ → ℝ → ℝ) (q d₀ d₁ : Fin 4 → ℝ → ℝ) (r : ℝ → ℝ)
      (u₀ v₀ qHat₀ : Fin 4 → ℝ → ℝ) (uRef₀ : ℝ → ℝ) (i j : Fin 4) (σ t : ℝ),
      IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀ ∧
      SatisfiesCompatibilityConditions P u₀ v₀ qHat₀ uRef₀ q d₀ d₁ r ∧
      IsC1Ici r ∧ (∀ r', IsC1Ici (q r')) ∧ (∀ r', IsC1Ici (d₀ r')) ∧
      (∀ r', IsC1Ici (d₁ r')) ∧ IsC2On (Icc 0 1) uRef₀ ∧
      (∀ r', IsC2On (Icc 0 1) (u₀ r')) ∧ (∀ r', IsC2On (Icc 0 1) (v₀ r')) ∧
      (∀ r', IsC2On (Icc 0 1) (qHat₀ r')) ∧ MemH2 (toScalarL2 uRef₀) ∧
      (∀ r', MemH2 (toScalarL2 (u₀ r'))) ∧ (∀ r', MemH2 (toScalarL2 (v₀ r'))) ∧
      (∀ r', MemH2 (toScalarL2 (qHat₀ r'))) ∧
      (∀ r', MemH2 (toScalarL2 (trackingErrorInit u₀ uRef₀ r'))) ∧
      0 < σ ∧ σ < P.lam ∧ 0 < t ∧
      P.tildeCalC j * tildeCalD P σ f d₀ d₁ t + P.tildeCalC j * Real.exp (-σ * t) *
          (maxAgentPair (fun r s ↦ normC01 (syncErrorInit u₀ r s)) + maxAgentPair (fun r s ↦
            normC01 (fun x ↦ observerErrorInit u₀ v₀ qHat₀ r x -
              observerErrorInit u₀ v₀ qHat₀ s x))) +
        P.tildeCalH i j * P.tildeCalC i * (calD P σ f d₀ d₁ t + Real.exp (-σ * t) *
          (maxAgent (fun r ↦ normC01 (trackingErrorInit u₀ uRef₀ r)) +
            maxAgent (fun r ↦ normC01 (observerErrorInit u₀ v₀ qHat₀ r)))) <
      normC01 (fun x ↦ syncError u i j x t) := by
  let P : MASParams 4 := ⟨1, 1, 20, ![1 / 10, 1 / 10, 19, 19], zero_lt_one, zero_lt_one,
    by norm_num, fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩
  let S := Real.exp 1 - Real.exp (-1); let C := Real.exp 1 + Real.exp (-1)
  let c := C / S; let L := 20 + c; let D := L ^ 4 - 361 / 100
  let U : Fin 4 → ℝ :=
    ![20 * (L ^ 3 + (1 / 10) * L ^ 2 + (19 / 10) * L + 361 / 10) / D,
      20 * (L ^ 3 + (1 / 10) * L ^ 2 + (1 / 100) * L + 19 / 100) / D,
      20 * (L ^ 3 + 19 * L ^ 2 + (19 / 10) * L + 19 / 100) / D,
      20 * (L ^ 3 + 19 * L ^ 2 + 361 * L + 361 / 10) / D]
  let B : Fin 4 → ℝ := fun idx ↦ U idx / S
  let u : Fin 4 → ℝ → ℝ → ℝ := fun idx x _ ↦ B idx * (Real.exp x - Real.exp (-x))
  let f0 : Fin 4 → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0; let s0 : Fin 4 → ℝ → ℝ := fun _ _ ↦ 0
  let d₁ : Fin 4 → ℝ → ℝ := fun _ _ ↦ 20
  let u₀ : Fin 4 → ℝ → ℝ := fun idx x ↦ B idx * (Real.exp x - Real.exp (-x))
  have he_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he_inv_pos := Real.exp_pos (-1)
  have he_inv_le : Real.exp (-1) ≤ 1 / 2 :=
    (Real.exp_neg 1).symm ▸ (one_div (2 : ℝ) ▸ inv_anti₀ zero_lt_two he_ge2)
  have hS_pos : 0 < S := by dsimp only [S]; linarith
  have hc_gt1 : 1 < c := by dsimp only [c, C, S]; rw [lt_div_iff₀ hS_pos]; linarith
  have hc_le : c ≤ 5 / 3 := by dsimp only [c, C, S]; rw [div_le_iff₀ hS_pos]; linarith
  have hL_gt : 21 < L := by dsimp only [L]; linarith
  have hL_lt : L < 22 := by dsimp only [L]; linarith
  have hD_pos : 0 < D := by
    have h21 : 0 < L - 21 := sub_pos.mpr hL_gt
    rw [show D = (L - 21) * (L ^ 3 + 21 * L ^ 2 + 441 * L + 9261) + 19447739 / 100 by
      dsimp only [D]; ring]; positivity
  have hfin4 : ∀ idx : Fin 4, idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 :=
    fun idx ↦ by fin_cases idx <;> simp
  have hprev : prevAgent (0 : Fin 4) = 3 ∧ prevAgent (1 : Fin 4) = 0 ∧
      prevAgent (2 : Fin 4) = 1 ∧ prevAgent (3 : Fin 4) = 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> rw [prevAgent_def] <;> norm_num
  have hU_rec (idx : Fin 4) : L * U idx = P.k idx * U (prevAgent idx) + 20 := by
    rcases hfin4 idx with rfl | rfl | rfl | rfl <;>
      simp only [hprev, U, P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      (rw [← mul_div_assoc, div_eq_iff hD_pos.ne']
       conv_rhs => rw [add_mul, mul_assoc, div_mul_cancel₀ _ hD_pos.ne']
       dsimp only [D]; ring)
  have hbc_idx (idx : Fin 4) :
      B idx * C = -20 * (B idx * S) + P.k idx * (B (prevAgent idx) * S) + 20 := by
    rw [show B idx * S = U idx from div_mul_cancel₀ _ hS_pos.ne',
      show B (prevAgent idx) * S = U (prevAgent idx) from div_mul_cancel₀ _ hS_pos.ne',
      show B idx * C = c * U idx by dsimp only [B, c]; ring]
    have hrec := hU_rec idx; dsimp only [L] at hrec; linarith
  have h0_reg : IsClassicalParabolicField (fun _ _ ↦ (0 : ℝ)) := by
    simpa [zero_mul] using isClassicalParabolicField_sinh_scaled 0
  have h_pde (idx : Fin 4) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
      partialT (u idx) x t = P.α * partialXX (u idx) x t - P.lam * u idx x t + 0 := by
    have hd1 : Set.EqOn (fun y ↦ partialX (u idx) y t)
        (fun y ↦ B idx * (Real.exp y + Real.exp (-y))) (Icc 0 1) := fun y hy ↦
      partialX_eq_of_hasDerivAt hy (hasDerivAt_sinh_scaled (B idx) y)
    have hxx : partialXX (u idx) x t = B idx * (Real.exp x - Real.exp (-x)) := by
      rw [partialXX_def, derivWithin_congr hd1 (hd1 hx)]
      exact (hasDerivAt_cosh_scaled (B idx) x).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one x hx)
    have htt : partialT (u idx) x t = 0 := partialT_eq_of_hasDerivAt ht (hasDerivAt_const t _)
    dsimp only [u, P] at hxx htt ⊢; rw [htt, hxx]; ring
  have h_bc1 (idx : Fin 4) {t : ℝ} : partialX (u idx) 1 t =
      -P.l * u idx 1 t + (P.k idx * (u (prevAgent idx) 1 t - (0 : ℝ)) + d₁ idx t) := by
    rw [partialX_eq_of_hasDerivAt ⟨zero_le_one, le_rfl⟩ (hasDerivAt_sinh_scaled (B idx) 1)]
    dsimp only [u, d₁]; linarith [hbc_idx idx, show P.l = 20 from rfl]
  have hbc0 (idx : Fin 4) : deriv (u₀ idx) 1 =
      -P.l * u₀ idx 1 + P.k idx * (u₀ (prevAgent idx) 1 - 0) + d₁ idx 0 := by
    have h := h_bc1 idx (t := 0)
    rw [partialX_eq_of_hasDerivAt ⟨zero_le_one, le_rfl⟩ (hasDerivAt_sinh_scaled (B idx) 1)] at h
    rw [(hasDerivAt_sinh_scaled (B idx) 1).deriv]
    dsimp only [u, u₀] at h ⊢; linarith
  have hc2_0 : IsC2On (Icc 0 1) (fun _ : ℝ ↦ (0 : ℝ)) := by
    simpa [mul_zero, zero_add] using isC2On_affine 0 0 0
  have hu_c2 (idx : Fin 4) : IsC2On (Icc 0 1) (u₀ idx) := isC2On_sinh_scaled (B idx)
  have htr_c2 (idx : Fin 4) : IsC2On (Icc 0 1) (trackingErrorInit u₀ 0 idx) := by
    rw [show trackingErrorInit u₀ 0 idx = fun x ↦ u₀ idx x - 0 from
      funext fun x ↦ trackingErrorInit_def u₀ 0 idx x]
    exact isC2On_sub (hu_c2 idx) hc2_0
  refine ⟨P, u, u, f0, 0, f0, s0, s0, d₁, 0, u₀, u₀, s0, 0, 0, 1, 1 / 2, 30, ?_, ?_,
    isC1Ici_const 0, fun _ ↦ isC1Ici_const 0, fun _ ↦ isC1Ici_const 0, fun _ ↦ isC1Ici_const 20,
    hc2_0, hu_c2, hu_c2, fun _ ↦ hc2_0,
    mem_H2_of_c2 hc2_0.1 hc2_0.2.1 hc2_0.2.2,
    fun idx ↦ mem_H2_of_c2 (hu_c2 idx).1 (hu_c2 idx).2.1 (hu_c2 idx).2.2,
    fun idx ↦ mem_H2_of_c2 (hu_c2 idx).1 (hu_c2 idx).2.1 (hu_c2 idx).2.2,
    fun _ ↦ mem_H2_of_c2 hc2_0.1 hc2_0.2.1 hc2_0.2.2,
    fun idx ↦ mem_H2_of_c2 (htr_c2 idx).1 (htr_c2 idx).2.1 (htr_c2 idx).2.2,
    by norm_num, by dsimp only [P]; norm_num, by norm_num, ?_⟩
  · exact
      { agent_sol := fun idx ↦ ⟨isClassicalParabolicField_sinh_scaled (B idx), continuousOn_const,
          fun x hx t ht ↦ h_pde idx (Ioo_subset_Icc_self hx) ht.le,
          fun _ _ ↦ by rw [controlU0_def]; dsimp only [u, f0, s0]; simp,
          fun t _ ↦ by rw [controlU1_def]; exact h_bc1 idx, fun _ _ ↦ rfl⟩
        ref_sol := ⟨h0_reg, continuousOn_const, fun _ _ _ _ ↦ by
            simp [partialT_def, partialXX_def, partialX_def],
          fun _ _ ↦ rfl, fun _ _ ↦ by simp [partialX_def], fun _ _ ↦ rfl⟩
        aux_sol := fun idx ↦ ⟨isClassicalParabolicField_sinh_scaled (B idx),
          fun x hx t ht ↦ by simpa using h_pde idx (Ioo_subset_Icc_self hx) ht.le,
          fun _ _ ↦ by rw [controlU0_def]; dsimp only [u, f0, s0]; simp,
          fun t _ ↦ by rw [controlU1_def]; exact h_bc1 idx, fun _ _ ↦ rfl⟩
        obs_sol := fun _ ↦ ⟨h0_reg, fun _ _ _ _ ↦ by
            simp [partialT_def, partialXX_def, partialX_def, f0],
          fun _ _ ↦ by simp [agentOutputY_def, auxVOutputY_def, partialX_def, f0],
          fun _ _ ↦ by simp [partialX_def, f0], fun _ _ ↦ rfl⟩
        continuousOn_q := fun _ ↦ continuousOn_const, continuousOn_d₀ := fun _ ↦ continuousOn_const
        continuousOn_d₁ := fun _ ↦ continuousOn_const }
  · refine ⟨fun _ ↦ by rw [trackingErrorInit_def]; dsimp only [u₀, s0]; simp, fun idx ↦ ?_, rfl,
      by simp, fun _ ↦ by dsimp only [u₀, s0]; simp, hbc0⟩
    rw [show trackingErrorInit u₀ 0 idx = u₀ idx from
      funext fun _ ↦ by rw [trackingErrorInit_def]; simp]
    simp_rw [trackingErrorInit_def, Pi.zero_apply, sub_zero]
    simpa using hbc0 idx
  · have hpair0 {g : Fin 4 → Fin 4 → ℝ} (hg : ∀ a b, g a b = 0) : maxAgentPair g = 0 :=
      le_antisymm (maxAgentPair_le fun a b ↦ (hg a b).le)
        (maxAgentPair_nonneg fun a b ↦ (hg a b).ge)
    have hmax_c (val : ℝ) : maxAgent (fun _ : Fin 4 ↦ val) = val :=
      le_antisymm (maxAgent_le fun _ ↦ le_rfl) (le_maxAgent (fun _ : Fin 4 ↦ val) 0)
    have htildeD0 : tildeCalD P (1 / 2) f0 s0 d₁ 30 = 0 := by
      rw [tildeCalD_def,
        hpair0 (fun a b ↦ by rw [show fieldDiff f0 a b = fun _ _ ↦ 0 from funext fun _ ↦
          funext fun _ ↦ by rw [fieldDiff_def]; dsimp only [f0]; ring, normCQt_zero (by norm_num)]),
        hpair0 (fun a b ↦ by rw [show signalDiff s0 a b = fun _ ↦ 0 from funext fun _ ↦ by
          rw [signalDiff_def]; dsimp only [s0]; ring, normC0T_zero (by norm_num)]),
        hpair0 (fun a b ↦ by rw [show signalDiff d₁ a b = fun _ ↦ 0 from funext fun _ ↦ by
          rw [signalDiff_def]; dsimp only [d₁]; ring, normC0T_zero (by norm_num)])]; ring
    have hD1 : calD P (1 / 2) f0 s0 d₁ 30 = 1 := by
      have h20 : normC0T 30 (fun _ ↦ (20 : ℝ)) = 20 := le_antisymm
        (normC0T_le (by norm_num) fun _ _ ↦ by norm_num) <| by
          have h := abs_le_normC0T (d := fun _ ↦ (20 : ℝ)) (T := 30) continuousOn_const
            (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Icc 0 30)
          norm_num at h; exact h
      rw [calD_def]; dsimp only [f0, s0, d₁, P]
      rw [normCQt_zero (by norm_num), normC0T_zero (by norm_num), h20, hmax_c, hmax_c]; norm_num
    have hobs_init0 (a : Fin 4) : observerErrorInit u₀ u₀ s0 a = fun _ ↦ 0 :=
      funext fun _ ↦ by rw [observerErrorInit_def]; dsimp only [u₀, s0]; ring
    have hobs_max0 : maxAgent (fun a ↦ normC01 (observerErrorInit u₀ u₀ s0 a)) = 0 := by
      simp_rw [hobs_init0, normC01_zero]; exact hmax_c 0
    have hobs_pair0 : maxAgentPair (fun a b ↦ normC01 (fun x ↦
        observerErrorInit u₀ u₀ s0 a x - observerErrorInit u₀ u₀ s0 b x)) = 0 :=
      hpair0 fun a b ↦ by simp only [hobs_init0, sub_zero, normC01_zero]
    have hU_bounds (idx : Fin 4) : 0 ≤ U idx ∧ U idx ≤ 10 := by
      have h21 : 0 < L - 21 := sub_pos.mpr hL_gt
      have hU3 : 20 * (L ^ 3 + 19 * L ^ 2 + 361 * L + 361 / 10) / D ≤ 10 := by
        rw [div_le_iff₀ hD_pos]
        have h1 : 0 < 10 * D - 20 * (L ^ 3 + 19 * L ^ 2 + 361 * L + 361 / 10) := by
          rw [show 10 * D - 20 * (L ^ 3 + 19 * L ^ 2 + 361 * L + 361 / 10) =
            10 * (L - 21) * (L ^ 3 + 19 * L ^ 2 + 361 * L + 6859) + 14396319 / 10 by
              dsimp only [D]; ring]; positivity
        linarith
      rcases hfin4 idx with rfl | rfl | rfl | rfl <;>
        simp only [U, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        exact ⟨div_nonneg (by positivity) hD_pos.le,
          (div_le_div_of_nonneg_right (by nlinarith) hD_pos.le).trans hU3⟩
    have hBS_diff (a b : Fin 4) : |B a - B b| * S = |U a - U b| := by
      dsimp only [B]; rw [← sub_div, abs_div, abs_of_pos hS_pos, div_mul_cancel₀ _ hS_pos.ne']
    have htr_max_le : maxAgent (fun a ↦ normC01 (trackingErrorInit u₀ 0 a)) ≤ 10 :=
      maxAgent_le fun idx ↦ by
        rw [show trackingErrorInit u₀ 0 idx = fun x ↦ (B idx - 0) * (Real.exp x - Real.exp (-x))
          from funext fun _ ↦ by rw [trackingErrorInit_def]; dsimp only [u₀]; simp,
          normC01_sinh_scaled, sub_zero, show |B idx| * S = U idx by
            dsimp only [B]; rw [abs_div, abs_of_nonneg (hU_bounds idx).1, abs_of_pos hS_pos,
              div_mul_cancel₀ _ hS_pos.ne']]
        exact (hU_bounds idx).2
    have hsync_max_le : maxAgentPair (fun a b ↦ normC01 (syncErrorInit u₀ a b)) ≤ 10 :=
      maxAgentPair_le fun a b ↦ by
        rw [show syncErrorInit u₀ a b = fun x ↦ (B a - B b) * (Real.exp x - Real.exp (-x))
          from funext fun _ ↦ by rw [syncErrorInit_def]; dsimp only [u₀]; ring,
          normC01_sinh_scaled, hBS_diff, abs_le]
        constructor <;> linarith [hU_bounds a, hU_bounds b]
    have hexp_le : Real.exp (-(1 / 2) * 30) ≤ 1 / 32768 := by
      rw [show -(1 / 2 : ℝ) * 30 = -((15 : ℕ) * (1 : ℝ)) by norm_num, Real.exp_neg,
        Real.exp_nat_mul, one_div]
      exact inv_anti₀ (by norm_num) ((by norm_num : (32768 : ℝ) = 2 ^ 15).le.trans
        (pow_le_pow_left₀ zero_le_two he_ge2 15))
    have hfin : Finset.range 2 = {0, 1} ∧ Finset.range 3 = {0, 1, 2} ∧
        Finset.range 4 = {0, 1, 2, 3} := by decide
    have hIcc : Finset.Icc (1 : ℕ) 1 = {1} ∧ Finset.Icc (2 : ℕ) 3 = {2, 3} ∧
        Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} ∧ Finset.Icc (5 : ℕ) 3 = ∅ := ⟨rfl, rfl, rfl, rfl⟩
    have hC1_le : P.tildeCalC 1 ≤ 2 := by
      rw [MASParams.tildeCalC_def, MASParams.calC_def, MASParams.calM_def, MASParams.calN_def]
      simp only [prevAgent_def, shiftAgent_def, Fin.val_one]; dsimp only [P]
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, hIcc.1, hIcc.2.1,
        Finset.sum_singleton, Finset.prod_range_succ, Finset.prod_range_zero]
      norm_num [Fin.prod_univ_four]; simp only [hfin.1]; norm_num
    have hHC0_le : P.tildeCalH 0 1 * P.tildeCalC 0 ≤ 49 / 10000 := by
      simp only [MASParams.tildeCalH_def, MASParams.calH_def, MASParams.calK_def,
        MASParams.tildeCalC_def, MASParams.calC_def, MASParams.calM_def, MASParams.calN_def,
        prevAgent_def, shiftAgent_def, Fin.val_zero, Fin.val_one]; dsimp only [P]
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, hIcc.1, hIcc.2.1, hIcc.2.2.1,
        hIcc.2.2.2, Finset.sum_singleton, Finset.sum_empty, Finset.prod_range_succ,
        Finset.prod_range_zero]
      norm_num [Fin.prod_univ_four]; simp only [hfin.1, hfin.2.1, hfin.2.2]; norm_num
    have hlhs_gt : (1 / 160 : ℝ) < normC01 (fun x ↦ syncError u 0 1 x 30) := by
      rw [show (fun x ↦ syncError u 0 1 x 30) = fun x ↦ (B 0 - B 1) * (Real.exp x - Real.exp (-x))
        from funext fun _ ↦ by rw [syncError_def]; dsimp only [u]; ring,
        normC01_sinh_scaled, hBS_diff]
      have hdiff : U 0 - U 1 = (378 * L + 7182) / (10 * D) := by
        simp only [U, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [div_sub_div_same, div_eq_div_iff hD_pos.ne' (mul_pos (by norm_num) hD_pos).ne']; ring
      have h22 : 0 < 22 - L := sub_pos.mpr hL_lt
      have hpos_diff : 1 / 160 < U 0 - U 1 := by
        rw [hdiff, lt_div_iff₀ (mul_pos (by norm_num) hD_pos)]
        have h1 : 0 < 160 * (378 * L + 7182) - 10 * D := by
          rw [show 160 * (378 * L + 7182) - 10 * D =
            10 * (22 - L) * (L ^ 3 + 22 * L ^ 2 + 484 * L + 4600) + 1371561 / 10 by
              dsimp only [D]; ring]; positivity
        linarith
      exact hpos_diff.trans_le (le_abs_self _)
    rw [htildeD0, hD1, hobs_max0, hobs_pair0, mul_zero, zero_add, add_zero, add_zero]
    have ht1 : P.tildeCalC 1 * Real.exp (-(1 / 2) * 30) *
        maxAgentPair (fun r s ↦ normC01 (syncErrorInit u₀ r s)) ≤ 2 * (1 / 32768) * 10 :=
      mul_le_mul (mul_le_mul hC1_le hexp_le (Real.exp_pos _).le zero_le_two) hsync_max_le
        (maxAgentPair_nonneg fun _ _ ↦ normC01_nonneg _) (by norm_num)
    have ht2 : Real.exp (-(1 / 2) * 30) *
        maxAgent (fun r ↦ normC01 (trackingErrorInit u₀ 0 r)) ≤ (1 / 32768) * 10 :=
      mul_le_mul hexp_le htr_max_le (maxAgent_nonneg fun _ ↦ normC01_nonneg _) (by norm_num)
    have ht3 : P.tildeCalH 0 1 * P.tildeCalC 0 * (1 + Real.exp (-(1 / 2) * 30) *
        maxAgent (fun r ↦ normC01 (trackingErrorInit u₀ 0 r))) ≤
        (49 / 10000) * (1 + (1 / 32768) * 10) :=
      mul_le_mul hHC0_le (by linarith [ht2]) (add_nonneg zero_le_one
        (mul_nonneg (Real.exp_pos _).le (maxAgent_nonneg fun _ ↦ normC01_nonneg _))) (by norm_num)
    linarith

/-! ### Section 3: Section 6 five-agent closed-loop benchmark -/

/-- The 5-agent parabolic PDE parameters from Section 6 (lines 1667–1671):
$N = 5$, $\alpha = 1$, $\lambda = 5$, $l = 1$, and $(k_1,\dots,k_5) = (0.1,\dots,0.5)$. -/
@[expose] def section6Params : MASParams 5 :=
  { α := 1, lam := 5, l := 1, k := ![1 / 10, 2 / 10, 3 / 10, 4 / 10, 5 / 10]
    α_pos := zero_lt_one, lam_pos := by norm_num, l_pos := zero_lt_one
    k_pos := fun i ↦ by fin_cases i <;> norm_num, k_lt_l := fun i ↦ by fin_cases i <;> norm_num }

/-- Exact cyclic loop gain product $\mathcal{N} = \frac{3}{2500}$ for `section6Params`. -/
theorem section6Params_calN : section6Params.calN = 3 / 2500 := by
  rw [section6Params.calN_def]; dsimp only [section6Params]; norm_num [Fin.prod_univ_five]

/-- Non-vacuity and simultaneous satisfaction of Theorems 3.1–3.4 on `section6Params`. -/
theorem section6_closed_loop_nonvacuity :
    ∃ (u v qHat : Fin 5 → ℝ → ℝ → ℝ) (uRef : ℝ → ℝ → ℝ)
      (f : Fin 5 → ℝ → ℝ → ℝ) (q d₀ d₁ : Fin 5 → ℝ → ℝ) (r : ℝ → ℝ)
      (u₀ v₀ qHat₀ : Fin 5 → ℝ → ℝ) (uRef₀ : ℝ → ℝ),
      IsClosedLoopSolution section6Params u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀ ∧
      SatisfiesCompatibilityConditions section6Params u₀ v₀ qHat₀ uRef₀ q d₀ d₁ r ∧
      IsC1Ici r ∧ (∀ i, IsC1Ici (q i)) ∧ (∀ i, IsC1Ici (d₀ i)) ∧ (∀ i, IsC1Ici (d₁ i)) ∧
      IsC2On (Icc 0 1) uRef₀ ∧ (∀ i, IsC2On (Icc 0 1) (u₀ i)) ∧
      (∀ i, IsC2On (Icc 0 1) (v₀ i)) ∧ (∀ i, IsC2On (Icc 0 1) (qHat₀ i)) ∧
      MemH2 (toScalarL2 uRef₀) ∧ (∀ i, MemH2 (toScalarL2 (u₀ i))) ∧
      (∀ i, MemH2 (toScalarL2 (v₀ i))) ∧ (∀ i, MemH2 (toScalarL2 (qHat₀ i))) ∧
      (∀ i, MemH2 (toScalarL2 (trackingErrorInit u₀ uRef₀ i))) ∧
      u 0 0 0 ≠ 0 ∧
      ∀ (i j : Fin 5) {σ t : ℝ}, 0 < σ → σ < section6Params.lam → 0 < t →
        |q i t - qHat i 0 t| ≤
          Real.exp (-σ * t) * normC01 (observerErrorInit u₀ v₀ qHat₀ i) +
            (1 / (section6Params.lam - σ)) * normCQt t (f i) ∧
        normC01 (fun x ↦ trackingError u uRef i x t) ≤
          section6Params.tildeCalC i * calD section6Params σ f d₀ d₁ t +
            section6Params.tildeCalC i * Real.exp (-σ * t) *
              (maxAgent (fun r ↦ normC01 (trackingErrorInit u₀ uRef₀ r)) +
                maxAgent (fun r ↦ normC01 (observerErrorInit u₀ v₀ qHat₀ r))) ∧
        normC01 (fun x ↦ syncError u i j x t) ≤
          section6Params.tildeCalC j * tildeCalD section6Params σ f d₀ d₁ t +
            section6Params.tildeCalC j * Real.exp (-σ * t) *
              (maxAgentPair (fun r s ↦ normC01 (syncErrorInit u₀ r s)) +
                maxAgentPair (fun r s ↦ normC01 (fun x ↦
                  observerErrorInit u₀ v₀ qHat₀ r x - observerErrorInit u₀ v₀ qHat₀ s x))) +
            section6Params.tildeCalH i j * maxAgent section6Params.tildeCalC *
              (calD section6Params σ f d₀ d₁ t + Real.exp (-σ * t) *
                (maxAgent (fun r ↦ normC01 (trackingErrorInit u₀ uRef₀ r)) +
                  maxAgent (fun r ↦ normC01 (observerErrorInit u₀ v₀ qHat₀ r)))) ∧
        normC01 (fun x ↦ u i x t) + normC01 (fun x ↦ uRef x t) +
            normC01 (fun x ↦ v i x t) + normC01 (fun x ↦ qHat i x t) ≤
          (1 + 2 * section6Params.tildeCalC i) * Real.exp (-σ * t) *
              (2 * maxAgent (fun r ↦ normC01 (u₀ r)) + normC01 uRef₀) +
            (4 + 2 * section6Params.tildeCalC i) * Real.exp (-σ * t) *
              (maxAgent (fun r ↦ normC01 (v₀ r)) + maxAgent (fun r ↦ normC01 (qHat₀ r))) +
            3 * normC0T t r + 2 * normC0T t (q i) +
            (1 + 2 * section6Params.tildeCalC i) * calD section6Params σ f d₀ d₁ t := by
  obtain ⟨hcl, hcc⟩ := closedLoop_exp_linear_family section6Params rfl 1 1 0 (by norm_num)
  have huRef_c2 : IsC2On (Icc 0 1) (fun x : ℝ ↦ (1 : ℝ) * (1 + (-1 / 2) * x)) :=
    isC2On_affine 1 1 (-1 / 2)
  have hqHat_c2 : IsC2On (Icc 0 1) (fun x : ℝ ↦ (0 : ℝ) * (1 + (-1 / 2) * x)) :=
    isC2On_affine 0 1 (-1 / 2)
  have htr_c2 (i : Fin 5) : IsC2On (Icc 0 1) (trackingErrorInit
      (fun (_ : Fin 5) x ↦ (1 : ℝ) * (1 + (-1 / 2) * x))
      (fun x ↦ (1 : ℝ) * (1 + (-1 / 2) * x)) i) := by
    rw [show trackingErrorInit (fun (_ : Fin 5) x ↦ (1 : ℝ) * (1 + (-1 / 2) * x))
      (fun x ↦ (1 : ℝ) * (1 + (-1 / 2) * x)) i = fun x ↦
        (1 : ℝ) * (1 + (-1 / 2) * x) - (1 : ℝ) * (1 + (-1 / 2) * x) from
      funext fun x ↦ trackingErrorInit_def _ _ i x]
    exact isC2On_sub huRef_c2 huRef_c2
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hcl, hcc,
    isC1Ici_exp_scaled 1 (-section6Params.lam), fun _ ↦ isC1Ici_exp_scaled 0 (-section6Params.lam),
    fun _ ↦ isC1Ici_const 0, fun _ ↦ isC1Ici_const 0,
    huRef_c2, fun _ ↦ huRef_c2, fun _ ↦ huRef_c2, fun _ ↦ hqHat_c2,
    mem_H2_of_c2 huRef_c2.1 huRef_c2.2.1 huRef_c2.2.2,
    fun _ ↦ mem_H2_of_c2 huRef_c2.1 huRef_c2.2.1 huRef_c2.2.2,
    fun _ ↦ mem_H2_of_c2 huRef_c2.1 huRef_c2.2.1 huRef_c2.2.2,
    fun _ ↦ mem_H2_of_c2 hqHat_c2.1 hqHat_c2.2.1 hqHat_c2.2.2,
    fun i ↦ mem_H2_of_c2 (htr_c2 i).1 (htr_c2 i).2.1 (htr_c2 i).2.2,
    by simp, fun i j σ t h0 hlam ht ↦ ?_⟩
  exact ⟨theorem_3_1_observer_error_bound section6Params hcl i h0 hlam ht,
    theorem_3_2_tracking_error_bound section6Params hcl i h0 hlam ht,
    theorem_3_3_sync_error_bound_repaired section6Params hcl i j h0 hlam ht,
    theorem_3_4_closed_loop_iss section6Params hcl i h0 hlam ht⟩

attribute [nolint defsWithUnderscore] section6Params

end Papers.arxiv_2605_19992
end
