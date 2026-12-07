/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. S. Shalgin, "Local identifiability of a
   parameter function in a system of differential equations", arXiv:2512.22053v1,
   https://arxiv.org/abs/2512.22053v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22053.GramClassH

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Per-Parameter Existential Class Variants and Smooth Nonlinear Counterexamples

This module formalizes the quantifier-order clarification for the subinterval parameter classes
$K(\tau_k, \tau_{k+1})$ and $H(\tau_k, \tau_{k+1})$ in $\dot{x}(t) = f(t, x(t), p(t))$ on $[0, T]$
with $x(0) = x_0$, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Per-parameter existential class variants**: `existentialClassPK` and `existentialClassPH`,
   quantifying $(\alpha, \beta, \gamma, \kappa)$ existentially per parameter $p$, together with
   `classPK_subset_existentialClassPK`, `classPH_subset_existentialClassPH`, and self-membership.
2. **Smooth scalar nonlinear ODE counterexample (`n = l = 1`, `T = 1`, `\dot{x} = p + p^2`)**:
   `quadParamField` on `Set.univ` at `x₀ = 0`, `p₀ = 0`, verification of all standing regularity,
   global solvability, `InClassK`, and `InClassH` hypotheses with `thetaK = thetaH = {0, 1}`, and
   the disproofs `not_isLocallyIdentifiable_existentialClassPK` and
   `not_isLocallyIdentifiable_existentialClassPH`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2512_22053`:

* `existentialClassPK`, `existentialClassPK_def`, `mem_existentialClassPK_iff`,
  `classPK_subset_existentialClassPK`, `mem_existentialClassPK_self`.
* `existentialClassPH`, `existentialClassPH_def`, `mem_existentialClassPH_iff`,
  `classPH_subset_existentialClassPH`, `mem_existentialClassPH_self`.
* `quadParamField`, `isRegularField_quadParamField`, `contDiffOn_dfdpMatrix_quadParamField`,
  `exists_isCauchySolOn_quadParamField`, `dmat_quadParamField`,
  `bmat_quadParamField`, `inClassK_quadParamField`, `inClassH_quadParamField`,
  `thetaK_quadParamField`, `thetaH_quadParamField`, `standingHypotheses_quadParamField`.
* `not_isLocallyIdentifiable_existentialClassPK`, `not_isLocallyIdentifiable_existentialClassPH`.

## Source correspondence

* `main.tex` (`arXiv:2512.22053v1`, V. S. Shalgin):
  * Lines 226–253, 288, 333–339, 528–554: quantifier structure of $K(\tau_k, \tau_{k+1})$ and
    $\mathcal{P}_K$.
  * Lines 597–624 and 631–637: quantifier structure of
    $H(\tau_k, \tau_{k+1})$ and $\mathcal{P}_H$.

## Formalization Notes

* Quantifier-order clarification for $(\alpha, \beta, \gamma, \kappa)$ in $K(\tau, \theta)$ and
  $H(\tau, \theta)$ (`main.tex` lines 226–253 and 597–624, `arXiv:2512.22053v1`): the prose
  introducing membership of $p \in C^1(\mathcal{I})$ quantifies $(\alpha, \beta, \gamma, \kappa)$
  existentially without displaying them in the class notation, whereas lines 288 and 528–554 treat
  $(\alpha_k, \beta_k, \gamma_k, \kappa_k)$ as fixed interval constants. Allowing $\beta$ to vary
  per parameter $p$ permits $\beta(p) \to 0$ as $\|p - p_0\|_{0, T} \to 0$, refuting local
  identifiability on $\Theta_{\mathcal{K}}(p_0)$ and $\Theta(p_0)$ for $\dot{x} = p + p^2$ on
  $[0, 1]$ at $p_0 = 0$. See `README.md#formalization-notes`.
-/

public section

open Filter Set Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2512_22053

/-! ## 1. Per-Parameter Existential Class Variants -/

section ExistentialClassPK

variable {n : ℕ}
  (f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  (D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
  (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ) (p₀ : ℝ → EuclideanSpace ℝ (Fin n))

/-- Per-parameter existential variant of $\mathcal{P}_K$ in which the interval constants
`α, β, γ, κ` are quantified existentially for each parameter `p` and subinterval `k`. -/
@[nolint defsWithUnderscore]
def existentialClassPK : Set (ℝ → EuclideanSpace ℝ (Fin n)) :=
  {p | (∃ x, IsCauchySolOn f D x₀ T p x) ∧ ∀ k : Fin (thetaKCount f D x₀ T p₀ + 1),
    ∃ α β γ κ : ℝ, InKInterval f D x₀ T p₀ (tauK f D x₀ T p₀ k.castSucc) (tauK f D x₀ T p₀ k.succ)
      (max (varthetaK f D x₀ T p₀ k.castSucc) (varthetaK f D x₀ T p₀ k.succ)) α β γ κ p}

/-- Definitional unfolding of `Papers.arxiv_2512_22053.existentialClassPK`. -/
theorem existentialClassPK_def : existentialClassPK f D x₀ T p₀ =
    {p | (∃ x, IsCauchySolOn f D x₀ T p x) ∧ ∀ k : Fin (thetaKCount f D x₀ T p₀ + 1),
      ∃ α β γ κ : ℝ,
        InKInterval f D x₀ T p₀ (tauK f D x₀ T p₀ k.castSucc) (tauK f D x₀ T p₀ k.succ)
          (max (varthetaK f D x₀ T p₀ k.castSucc) (varthetaK f D x₀ T p₀ k.succ)) α β γ κ p} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2512_22053.existentialClassPK`. -/
@[grind =] theorem mem_existentialClassPK_iff {p : ℝ → EuclideanSpace ℝ (Fin n)} :
    p ∈ existentialClassPK f D x₀ T p₀ ↔
      (∃ x, IsCauchySolOn f D x₀ T p x) ∧ ∀ k : Fin (thetaKCount f D x₀ T p₀ + 1),
        ∃ α β γ κ : ℝ,
          InKInterval f D x₀ T p₀ (tauK f D x₀ T p₀ k.castSucc) (tauK f D x₀ T p₀ k.succ)
            (max (varthetaK f D x₀ T p₀ k.castSucc) (varthetaK f D x₀ T p₀ k.succ)) α β γ κ p := by
  rfl

/-- Every fixed-constant parameter class `classPK ... α β γ κ` is contained in
`existentialClassPK`. -/
theorem classPK_subset_existentialClassPK
    (α β γ κ : Fin (thetaKCount f D x₀ T p₀ + 1) → ℝ) :
    classPK f D x₀ T p₀ α β γ κ ⊆ existentialClassPK f D x₀ T p₀ := fun _ hp ↦ by
  rw [mem_classPK_iff] at hp; rw [mem_existentialClassPK_iff]
  exact ⟨hp.1, fun k ↦ ⟨α k, β k, γ k, κ k, hp.2 k⟩⟩

variable {f D x₀ T p₀}

/-- Self-membership `p₀ ∈ existentialClassPK f D x₀ T p₀` under `InClassK`. -/
theorem mem_existentialClassPK_self
    (hf : IsRegularField f D) (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) (hK : InClassK f D x₀ T p₀) :
    p₀ ∈ existentialClassPK f D x₀ T p₀ :=
  classPK_subset_existentialClassPK f D x₀ T p₀ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
    (mem_classPK_self hf hp₀ hx₀ hK (fun _ ↦ one_pos) (fun _ ↦ one_pos)
      (fun _ ↦ one_pos) (fun _ ↦ one_pos))

end ExistentialClassPK

section ExistentialClassPH

variable {n l : ℕ}
  (f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n))
  (D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l)))
  (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ) (p₀ : ℝ → EuclideanSpace ℝ (Fin l))

/-- Per-parameter existential variant of $\mathcal{P}_H$ in which the interval constants
`α, β, γ, κ` are quantified existentially for each parameter `p` and subinterval `k`. -/
@[nolint defsWithUnderscore]
def existentialClassPH : Set (ℝ → EuclideanSpace ℝ (Fin l)) :=
  {p | (∃ x, IsCauchySolOn f D x₀ T p x) ∧ ∀ k : Fin (thetaHCount f D x₀ T p₀ + 1),
    ∃ α β γ κ : ℝ,
      InHInterval f D x₀ T p₀ (tauH f D x₀ T p₀ k.castSucc) (tauH f D x₀ T p₀ k.succ) α β γ κ p}

/-- Definitional unfolding of `Papers.arxiv_2512_22053.existentialClassPH`. -/
theorem existentialClassPH_def : existentialClassPH f D x₀ T p₀ =
    {p | (∃ x, IsCauchySolOn f D x₀ T p x) ∧ ∀ k : Fin (thetaHCount f D x₀ T p₀ + 1),
      ∃ α β γ κ : ℝ,
        InHInterval f D x₀ T p₀ (tauH f D x₀ T p₀ k.castSucc) (tauH f D x₀ T p₀ k.succ)
          α β γ κ p} := by rfl

/-- Membership characterization for `Papers.arxiv_2512_22053.existentialClassPH`. -/
@[grind =] theorem mem_existentialClassPH_iff {p : ℝ → EuclideanSpace ℝ (Fin l)} :
    p ∈ existentialClassPH f D x₀ T p₀ ↔
      (∃ x, IsCauchySolOn f D x₀ T p x) ∧ ∀ k : Fin (thetaHCount f D x₀ T p₀ + 1),
        ∃ α β γ κ : ℝ,
          InHInterval f D x₀ T p₀ (tauH f D x₀ T p₀ k.castSucc) (tauH f D x₀ T p₀ k.succ)
            α β γ κ p := by rfl

/-- Every fixed-constant parameter class `classPH ... α β γ κ` is contained in
`existentialClassPH`. -/
theorem classPH_subset_existentialClassPH
    (α β γ κ : Fin (thetaHCount f D x₀ T p₀ + 1) → ℝ) :
    classPH f D x₀ T p₀ α β γ κ ⊆ existentialClassPH f D x₀ T p₀ := fun _ hp ↦ by
  rw [mem_classPH_iff] at hp; rw [mem_existentialClassPH_iff]
  exact ⟨hp.1, fun k ↦ ⟨α k, β k, γ k, κ k, hp.2 k⟩⟩

variable {f D x₀ T p₀}

/-- Self-membership `p₀ ∈ existentialClassPH f D x₀ T p₀` under `InClassH`. -/
theorem mem_existentialClassPH_self
    (hf : IsRegularField f D) (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) (hH : InClassH f D x₀ T p₀) :
    p₀ ∈ existentialClassPH f D x₀ T p₀ :=
  classPH_subset_existentialClassPH f D x₀ T p₀ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
    (mem_classPH_self hf hp₀ hx₀ hH (fun _ ↦ one_pos) (fun _ ↦ one_pos)
      (fun _ ↦ one_pos) (fun _ ↦ one_pos))

end ExistentialClassPH

/-! ## 2. Smooth Nonlinear ODE Counterexample (`\dot{x} = p + p^2`) -/

section QuadParamCounterexample

private noncomputable def unitVecFin1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
private noncomputable def coord0CLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0

@[simp] private lemma norm_unitVecFin1 : ‖unitVecFin1‖ = 1 := by simp [unitVecFin1]

private lemma toLp_fin1_eq_smul (r : ℝ) :
    (WithLp.toLp 2 ![r] : EuclideanSpace ℝ (Fin 1)) = r • unitVecFin1 := by
  ext i; rw [Subsingleton.elim i 0]; simp [unitVecFin1]

private lemma norm_toLp_fin1 (r : ℝ) :
    ‖(WithLp.toLp 2 ![r] : EuclideanSpace ℝ (Fin 1))‖ = |r| := by
  rw [toLp_fin1_eq_smul, norm_smul, norm_unitVecFin1, Real.norm_eq_abs, mul_one]

/-- Smooth scalar parameter-dependent ODE vector field $f(t, x, p) = p + p^2$ on
`ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def quadParamField :
    ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun z ↦ WithLp.toLp 2 ![z.2.2 0 + (z.2.2 0) ^ 2]

/-- Definitional unfolding of `Papers.arxiv_2512_22053.quadParamField`. -/
theorem quadParamField_def (z : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    quadParamField z = WithLp.toLp 2 ![z.2.2 0 + (z.2.2 0) ^ 2] := by rfl

/-- Evaluation of `quadParamField` on a triple `(t, x, p)`. -/
@[simp] theorem quadParamField_apply (t : ℝ) (x p : EuclideanSpace ℝ (Fin 1)) :
    quadParamField (t, x, p) = WithLp.toLp 2 ![p 0 + (p 0) ^ 2] := by rfl

private lemma hasFDerivAt_quadParamField_param (t : ℝ) (x p : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun q ↦ quadParamField (t, x, q))
      (((1 + 2 * p 0) • coord0CLM).smulRight unitVecFin1) p := by
  have hfun : (fun q : EuclideanSpace ℝ (Fin 1) ↦ quadParamField (t, x, q)) =
      fun q ↦ (coord0CLM q + (coord0CLM q) ^ 2) • unitVecFin1 := by
    ext q i; rw [quadParamField_apply, toLp_fin1_eq_smul]; rfl
  rw [hfun]
  have hL : HasFDerivAt coord0CLM coord0CLM p := coord0CLM.hasFDerivAt
  have hsq : HasFDerivAt (fun q ↦ (coord0CLM q) ^ 2) ((2 * coord0CLM p) • coord0CLM) p := by
    simpa [pow_one, mul_comm] using hL.pow 2
  refine ((hL.add hsq).congr_fderiv ?_).smul_const unitVecFin1
  exact ContinuousLinearMap.ext fun v ↦ by simp [coord0CLM, add_mul]

/-- Global ODE regularity `IsRegularField quadParamField Set.univ`. -/
theorem isRegularField_quadParamField : IsRegularField quadParamField Set.univ := by
  rw [isRegularField_iff]
  let sndCLM := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
  let M := (coord0CLM.smulRight unitVecFin1).comp sndCLM
  have hsnd : ∀ z : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (fun w ↦ quadParamField (z.1, w))
        ((((1 + 2 * z.2.2 0) • coord0CLM).smulRight unitVecFin1).comp sndCLM) z.2 := fun z ↦
    (hasFDerivAt_quadParamField_param z.1 z.2.1 z.2.2).comp z.2 sndCLM.hasFDerivAt
  have hp0_cont : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      z.2.2 0) := coord0CLM.continuous.comp (continuous_snd.comp continuous_snd)
  refine ⟨isOpen_univ, ?_, fun z _ ↦ (hsnd z).differentiableAt, ?_⟩
  · have hfun : quadParamField = fun z ↦ (z.2.2 0 + (z.2.2 0) ^ 2) • unitVecFin1 := by
      ext z i; rw [quadParamField_def, toLp_fin1_eq_smul]
    rw [hfun]; exact ((hp0_cont.add (hp0_cont.pow 2)).smul continuous_const).continuousOn
  · have hfderiv : (fun z : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        fderiv ℝ (fun w ↦ quadParamField (z.1, w)) z.2) = fun z ↦ (1 + 2 * z.2.2 0) • M :=
      funext fun z ↦ ContinuousLinearMap.ext fun v ↦ by
        rw [(hsnd z).fderiv]; simp [M, ContinuousLinearMap.smulRight_apply, mul_smul]
    rw [hfderiv]
    exact ((continuous_const.add (continuous_const.mul hp0_cont)).smul
      continuous_const).continuousOn

private lemma dfdpMatrix_quadParamField
    (z : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (i j : Fin 1) :
    dfdpMatrix quadParamField z i j = 1 + 2 * z.2.2 0 := by
  rw [dfdpMatrix_apply, (hasFDerivAt_quadParamField_param z.1 z.2.1 z.2.2).fderiv,
    Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [coord0CLM, unitVecFin1, ContinuousLinearMap.smulRight_apply]

/-- Global `C¹` regularity of every entry of `dfdpMatrix quadParamField` on `Set.univ`. -/
theorem contDiffOn_dfdpMatrix_quadParamField (i j : Fin 1) :
    ContDiffOn ℝ 1 (fun z ↦ dfdpMatrix quadParamField z i j) Set.univ := by
  have hfun : (fun z ↦ dfdpMatrix quadParamField z i j) =
      fun z : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ 1 + 2 * z.2.2 0 :=
    funext fun z ↦ dfdpMatrix_quadParamField z i j
  rw [hfun]
  let projZ : (ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    coord0CLM.comp ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1))).comp (ContinuousLinearMap.snd ℝ ℝ _))
  exact (contDiff_const.add (contDiff_const.mul (projZ.contDiff (n := 1)))).contDiffOn

private lemma contDiffOn_zero_param :
    ContDiffOn ℝ 1 (0 : ℝ → EuclideanSpace ℝ (Fin 1)) (Set.Icc 0 1) := contDiffOn_const

private noncomputable def quadParamTrajectory (p : ℝ → EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![∫ s in 0..t, (p s 0 + (p s 0) ^ 2)]

private lemma isCauchySolOn_quadParamTrajectory {p : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hp : ContinuousOn p (Set.Icc 0 1)) :
    IsCauchySolOn quadParamField Set.univ 0 1 p (quadParamTrajectory p) := by
  rw [isCauchySolOn_iff]
  refine ⟨by rw [quadParamTrajectory, intervalIntegral.integral_same, toLp_fin1_eq_smul, zero_smul],
    fun _ _ ↦ Set.mem_univ _, fun t ht ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦ p s 0 + (p s 0) ^ 2
  have hp0 : ContinuousOn (fun s ↦ p s 0) (Set.Icc 0 1) :=
    coord0CLM.continuous.comp_continuousOn hp
  let gExt : ℝ → ℝ := TauCeti.extendIcc 0 1 zero_le_one g
  have hgExt_cont : Continuous gExt :=
    TauCeti.continuous_extendIcc_of_continuousOn zero_le_one (hp0.add (hp0.pow 2))
  have hftc : HasDerivAt (fun u ↦ ∫ s in 0..u, gExt s) (gExt t) t :=
    intervalIntegral.integral_hasDerivAt_right (hgExt_cont.intervalIntegrable 0 t)
      (hgExt_cont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 t)) hgExt_cont.continuousAt
  have hvec : HasDerivWithinAt (fun u ↦ (∫ s in 0..u, gExt s) • unitVecFin1)
      (g t • unitVecFin1) (Set.Icc 0 1) t := by
    rw [← TauCeti.extendIcc_of_mem zero_le_one g ht]
    exact (hftc.smul_const unitVecFin1).hasDerivWithinAt
  have heq_on : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      quadParamTrajectory p u = (∫ s in 0..u, gExt s) • unitVecFin1 := fun u hu ↦ by
    rw [quadParamTrajectory, toLp_fin1_eq_smul]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hu.1] at hs
    exact (TauCeti.extendIcc_of_mem zero_le_one g ⟨hs.1, hs.2.trans hu.2⟩).symm
  rw [quadParamField_apply, toLp_fin1_eq_smul]
  exact hvec.congr heq_on (heq_on t ht)

/-- Global Cauchy solvability of `quadParamField` on `[0, 1]` for every continuous parameter `p`. -/
theorem exists_isCauchySolOn_quadParamField {p : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hp : ContinuousOn p (Set.Icc 0 1)) :
    ∃ x, IsCauchySolOn quadParamField Set.univ 0 1 p x :=
  ⟨quadParamTrajectory p, isCauchySolOn_quadParamTrajectory hp⟩

/-- Along `p₀ = 0`, the parameter-Jacobian matrix `dmat` of `quadParamField` equals `1`. -/
theorem dmat_quadParamField (t : ℝ) : dmat quadParamField Set.univ 0 1 0 t = 1 := by
  ext i j; rw [dmat_def, dfdpMatrix_quadParamField, Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp

/-- Along `p₀ = 0`, the Gram matrix `bmat` of `quadParamField` equals `1`. -/
theorem bmat_quadParamField (t : ℝ) : bmat quadParamField Set.univ 0 1 0 t = 1 := by
  rw [bmat_def, dmat_quadParamField, Matrix.transpose_one, one_mul]

private lemma psiOp_quadParamField (τ θ : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 1)) :
    psiOp quadParamField Set.univ 0 1 0 τ θ q = ∫ s in τ..θ, q s := by
  have hamat : ∀ s, amat quadParamField Set.univ 0 1 0 s = 0 := fun s ↦ by
    ext i j; rw [amat_def, dfdxMatrix_apply]
    have hc : (fun y ↦ quadParamField (s, y, (0 : ℝ → EuclideanSpace ℝ (Fin 1)) s)) =
        fun _ ↦ quadParamField (s, 0, 0) := rfl
    rw [hc, fderiv_const_apply]; simp
  have hfund : ∀ s, fundamentalMatrix quadParamField Set.univ 0 1 0 τ s = 1 := fun s ↦ by
    rw [fundamentalMatrix_def]
    have hext : TauCeti.extendIcc 0 (max 0 1) (le_max_left 0 1)
        (fun r ↦ Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)
          (amat quadParamField Set.univ 0 1 0 r)) =
        fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
      ext r v i; rw [TauCeti.extendIcc_apply, hamat, map_zero]
    rw [hext, TauCeti.linearPropagator_const, smul_zero, NormedSpace.exp_zero, map_one]
  rw [psiOp_def]; refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [hfund, inv_one, dmat_quadParamField]; simp [Matrix.toLpLin_one]

/-- Verification of `InClassK quadParamField Set.univ 0 1 0`. -/
theorem inClassK_quadParamField : InClassK quadParamField Set.univ 0 1 0 := by
  rw [inClassK_iff]; intro τ _ hdet
  rw [dmat_quadParamField, Matrix.det_one] at hdet; exact (one_ne_zero hdet).elim

/-- Verification of `InClassH quadParamField Set.univ 0 1 0`. -/
theorem inClassH_quadParamField : InClassH quadParamField Set.univ 0 1 0 := by
  rw [inClassH_iff]; intro τ _ hdet
  rw [bmat_quadParamField, Matrix.det_one] at hdet; exact (one_ne_zero hdet).elim

private lemma thetaKCount_quadParamField : thetaKCount quadParamField Set.univ 0 1 0 = 0 := by
  have hint : interiorZeros (fun t ↦ (dmat quadParamField Set.univ 0 1 0 t).det) 1 = ∅ := by
    ext t; simp [mem_interiorZeros_iff, dmat_quadParamField]
  rw [thetaKCount_def, zeroPartitionCount_def, hint, Set.ncard_empty]

/-- The observation set `thetaK` of `quadParamField` at `p₀ = 0` equals `{0, 1}`. -/
theorem thetaK_quadParamField : thetaK quadParamField Set.univ 0 1 0 = {0, 1} := by
  have hint : interiorZeros (fun t ↦ (dmat quadParamField Set.univ 0 1 0 t).det) 1 = ∅ := by
    ext t; simp [mem_interiorZeros_iff, dmat_quadParamField]
  have hrng : Set.range (tauK quadParamField Set.univ 0 1 0) =
      Set.range (zeroPartition (fun t ↦ (dmat quadParamField Set.univ 0 1 0 t).det) 1) := by
    ext x; simp only [Set.mem_range]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.cast (by rw [thetaKCount_def]), (tauK_apply _ _ _ _ _ k).symm.trans hk⟩,
      fun ⟨k, hk⟩ ↦ ⟨k.cast (by rw [thetaKCount_def]), (tauK_apply _ _ _ _ _ _).trans hk⟩⟩
  rw [thetaK_def, hrng, range_zeroPartition (hint ▸ Set.finite_empty), hint, Set.union_empty]

/-- The observation set `thetaH` of `quadParamField` at `p₀ = 0` equals `{0, 1}`. -/
theorem thetaH_quadParamField : thetaH quadParamField Set.univ 0 1 0 = {0, 1} := by
  rw [thetaH_eq_thetaK, thetaK_quadParamField]

/-- Joint verification of all standing regularity, Cauchy solvability, and class hypotheses on
`(quadParamField, Set.univ, 0, 1, 0)`. -/
theorem standingHypotheses_quadParamField :
    (0 : ℝ) < 1 ∧ IsRegularField quadParamField Set.univ ∧
      (∀ i j, ContDiffOn ℝ 1 (fun z ↦ dfdpMatrix quadParamField z i j) Set.univ) ∧
      ContDiffOn ℝ 1 (0 : ℝ → EuclideanSpace ℝ (Fin 1)) (Set.Icc 0 1) ∧
      (∀ p, ContinuousOn p (Set.Icc 0 1) → ∃ x, IsCauchySolOn quadParamField Set.univ 0 1 p x) ∧
      InClassK quadParamField Set.univ 0 1 0 ∧ InClassH quadParamField Set.univ 0 1 0 :=
  ⟨zero_lt_one, isRegularField_quadParamField, contDiffOn_dfdpMatrix_quadParamField,
    contDiffOn_zero_param, fun _ hp ↦ exists_isCauchySolOn_quadParamField hp,
    inClassK_quadParamField, inClassH_quadParamField⟩

/-! ## 3. Counterexample Family and Failure of Existential-Class Identifiability -/

private noncomputable def perturbScale (ε : ℝ) : ℝ := min (1 / 2) (ε / 2)
private noncomputable def perturbShift (ε : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - perturbScale ε ^ 2 / 3)) / 2

private noncomputable def quadParamPerturb (ε : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![perturbScale ε * (t - 1 / 2) - perturbShift ε]

private lemma perturbScale_Shift_bounds {ε : ℝ} (hε : 0 < ε) :
    0 < perturbScale ε ∧ perturbScale ε ≤ 1 / 2 ∧ perturbScale ε ≤ ε / 2 ∧
      0 < perturbShift ε ∧ perturbShift ε < perturbScale ε / 2 ∧
      perturbScale ε ^ 2 / 12 + perturbShift ε ^ 2 - perturbShift ε = 0 := by
  set r := perturbScale ε
  have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hε)
  have hr_half : r ≤ 1 / 2 := min_le_left _ _
  have hrad_pos : 0 < 1 - r ^ 2 / 3 := by nlinarith
  set s := Real.sqrt (1 - r ^ 2 / 3)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad_pos
  have hs_sq : s ^ 2 = 1 - r ^ 2 / 3 := Real.sq_sqrt hrad_pos.le
  have hs_lt_one : s < 1 := by nlinarith [sq_pos_of_pos hr_pos]
  have hc_eq : perturbShift ε = (1 - s) / 2 := rfl
  exact ⟨hr_pos, hr_half, min_le_right _ _, by linarith,
    by nlinarith [show (1 - s) * (1 + s) = r ^ 2 / 3 by nlinarith], by rw [hc_eq]; nlinarith⟩

private lemma contDiffOn_quadParamPerturb (ε : ℝ) :
    ContDiffOn ℝ 1 (quadParamPerturb ε) (Set.Icc 0 1) := by
  have hfun : quadParamPerturb ε =
      fun t ↦ (perturbScale ε * (t - 1 / 2) - perturbShift ε) • unitVecFin1 := by
    ext t i; rw [quadParamPerturb, toLp_fin1_eq_smul]
  rw [hfun]
  exact (((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const).smul
    contDiff_const).contDiffOn

private lemma supNormOn_quadParamPerturb_bounds {ε : ℝ} (hε : 0 < ε) :
    0 < supNormOn 0 1 (quadParamPerturb ε) ∧ supNormOn 0 1 (quadParamPerturb ε) < ε ∧
      0 < l1NormOn 0 1 (quadParamPerturb ε) := by
  obtain ⟨hr_pos, _, hr_eps, hc_pos, hc_lt, _⟩ := perturbScale_Shift_bounds hε
  have hp_cont := (contDiffOn_quadParamPerturb ε).continuousOn
  have hp0_ne : quadParamPerturb ε 0 ≠ 0 := fun h0 ↦ by
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp only [quadParamPerturb, PiLp.toLp_apply, Matrix.cons_val_zero, PiLp.zero_apply] at hcoord
    linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hsup_le : supNormOn 0 1 (quadParamPerturb ε) ≤ perturbScale ε / 2 + perturbShift ε := by
    rw [supNormOn_le_iff zero_le_one hp_cont]; intro t ht
    rw [quadParamPerturb, norm_toLp_fin1, abs_le]
    exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  exact ⟨(supNormOn_pos_iff zero_le_one hp_cont).mpr ⟨0, h0_mem, hp0_ne⟩, by linarith,
    (l1NormOn_pos_iff zero_lt_one hp_cont).mpr ⟨0, h0_mem, hp0_ne⟩⟩

private lemma norm_psiOp_quadParamPerturb {ε : ℝ} (hε : 0 < ε) :
    ‖psiOp quadParamField Set.univ 0 1 0 0 1 (quadParamPerturb ε)‖ = perturbShift ε := by
  obtain ⟨_, _, _, hc_pos, _, _⟩ := perturbScale_Shift_bounds hε
  rw [psiOp_quadParamField]
  set r := perturbScale ε; set c := perturbShift ε
  have hfun : quadParamPerturb ε = fun t ↦ (r * (t - 1 / 2) - c) • unitVecFin1 := by
    ext t i; rw [quadParamPerturb, toLp_fin1_eq_smul]
  rw [hfun, intervalIntegral.integral_smul_const]
  let F : ℝ → ℝ := fun t ↦ r * (t - 1 / 2) ^ 2 / 2 - c * t
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (r * (t - 1 / 2) - c) t := fun t _ ↦ by
    have ht : HasDerivAt (fun u : ℝ ↦ u - 1 / 2) 1 t := (hasDerivAt_id t).sub_const (1 / 2)
    have hsq : HasDerivAt (fun u : ℝ ↦ (u - 1 / 2) ^ 2) (2 * (t - 1 / 2)) t :=
      (ht.fun_pow 2).congr_deriv (by ring)
    exact (((hsq.const_mul r).div_const 2).sub
      ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun t : ℝ ↦ r * (t - 1 / 2) - c) MeasureTheory.volume 0 1 :=
    ((continuous_const.mul (continuous_id.sub continuous_const)).sub
      continuous_const).intervalIntegrable 0 1
  have hval : ∫ t in (0 : ℝ)..1, (r * (t - 1 / 2) - c) = -c := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; dsimp [F]; ring
  rw [hval, norm_smul, norm_unitVecFin1, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hc_pos]

private lemma quadParamTrajectory_one_quadParamPerturb {ε : ℝ} (hε : 0 < ε) :
    quadParamTrajectory (quadParamPerturb ε) 1 = 0 := by
  obtain ⟨_, _, _, _, _, hquad⟩ := perturbScale_Shift_bounds hε
  rw [quadParamTrajectory]
  set r := perturbScale ε; set c := perturbShift ε
  let g : ℝ → ℝ := fun s ↦ (r * (s - 1 / 2) - c) + (r * (s - 1 / 2) - c) ^ 2
  let F : ℝ → ℝ := fun t ↦
    r ^ 2 * (t - 1 / 2) ^ 3 / 3 + (1 - 2 * c) * r * (t - 1 / 2) ^ 2 / 2 + (c ^ 2 - c) * t
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (g t) t := fun t _ ↦ by
    have ht : HasDerivAt (fun u : ℝ ↦ u - 1 / 2) 1 t := (hasDerivAt_id t).sub_const (1 / 2)
    have h2 : HasDerivAt (fun u : ℝ ↦ (u - 1 / 2) ^ 2) (2 * (t - 1 / 2)) t :=
      (ht.fun_pow 2).congr_deriv (by ring)
    have h3 : HasDerivAt (fun u : ℝ ↦ (u - 1 / 2) ^ 3) (3 * (t - 1 / 2) ^ 2) t :=
      (ht.fun_pow 3).congr_deriv (by ring)
    exact ((((h3.const_mul (r ^ 2)).div_const 3).add
      ((h2.const_mul ((1 - 2 * c) * r)).div_const 2)).add
      ((hasDerivAt_id t).const_mul (c ^ 2 - c))).congr_deriv (by dsimp [g]; ring)
  have haff : Continuous (fun s : ℝ ↦ r * (s - 1 / 2) - c) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).sub continuous_const
  have hint_eq : ∫ s in (0 : ℝ)..1,
      (quadParamPerturb ε s 0 + (quadParamPerturb ε s 0) ^ 2) = ∫ s in (0 : ℝ)..1, g s :=
    intervalIntegral.integral_congr fun s _ ↦ by simp [quadParamPerturb, g, r, c]
  have hval : ∫ s in (0 : ℝ)..1, g s = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((haff.add (haff.pow 2)).intervalIntegrable 0 1)]
    have hF : F 1 - F 0 = r ^ 2 / 12 + c ^ 2 - c := by dsimp [F]; ring
    rw [hF]; exact hquad
  rw [hint_eq, hval, toLp_fin1_eq_smul, zero_smul]

private lemma quadParamPerturb_coercivity {ε : ℝ} (hε : 0 < ε) :
    ∃ α > 0, ∃ β > 0,
      α * supNormOn 0 1 (fun t ↦ quadParamPerturb ε t - 0) ≤
        l1NormOn 0 1 (fun t ↦ quadParamPerturb ε t - 0) ∧
      β * l1NormOn 0 1 (fun t ↦ (dmat quadParamField Set.univ 0 1 0 t).toEuclideanLin
          (quadParamPerturb ε t - 0)) ≤
        ‖psiOp quadParamField Set.univ 0 1 0 0 1 (fun t ↦ quadParamPerturb ε t - 0)‖ := by
  obtain ⟨_, _, _, hc_pos, _, _⟩ := perturbScale_Shift_bounds hε
  obtain ⟨hsup_pos, _, hl1_pos⟩ := supNormOn_quadParamPerturb_bounds hε
  have hsub : (fun t ↦ quadParamPerturb ε t - (0 : EuclideanSpace ℝ (Fin 1))) =
      quadParamPerturb ε := by ext t; simp
  have hdsub : (fun t ↦ (dmat quadParamField Set.univ 0 1 0 t).toEuclideanLin
      (quadParamPerturb ε t - 0)) = quadParamPerturb ε := by
    ext t i; simp [dmat_quadParamField, Matrix.toLpLin_one]
  refine ⟨l1NormOn 0 1 (quadParamPerturb ε) / supNormOn 0 1 (quadParamPerturb ε),
    div_pos hl1_pos hsup_pos, perturbShift ε / l1NormOn 0 1 (quadParamPerturb ε),
    div_pos hc_pos hl1_pos, ?_, ?_⟩
  · rw [hsub, div_mul_cancel₀ _ hsup_pos.ne']
  · rw [hsub, hdsub, div_mul_cancel₀ _ hl1_pos.ne', norm_psiOp_quadParamPerturb hε]

private lemma mem_existentialClassPK_quadParamPerturb {ε : ℝ} (hε : 0 < ε) :
    quadParamPerturb ε ∈ existentialClassPK quadParamField Set.univ 0 1 0 := by
  obtain ⟨α, hα, β, hβ, h1, h2⟩ := quadParamPerturb_coercivity hε
  have hp_c1 := contDiffOn_quadParamPerturb ε
  rw [mem_existentialClassPK_iff]
  refine ⟨exists_isCauchySolOn_quadParamField hp_c1.continuousOn, fun k ↦ ?_⟩
  have hk0 : k.val = 0 := by have := k.isLt; have := thetaKCount_quadParamField; omega
  have hsucc : k.succ = Fin.last (thetaKCount quadParamField Set.univ 0 1 0 + 1) := by
    ext; simp [Fin.val_succ, Fin.val_last, hk0, thetaKCount_quadParamField]
  rw [show k.castSucc = 0 from Fin.ext hk0, hsucc, tauK_zero, tauK_last]
  refine ⟨α, β, 1, 1, ?_⟩; rw [inKInterval_iff]
  refine ⟨hp_c1, hα, hβ, h1, h2, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ?_, ?_⟩))⟩ <;>
    simp [dmat_quadParamField]

private lemma mem_existentialClassPH_quadParamPerturb {ε : ℝ} (hε : 0 < ε) :
    quadParamPerturb ε ∈ existentialClassPH quadParamField Set.univ 0 1 0 := by
  obtain ⟨α, hα, β, hβ, h1, h2⟩ := quadParamPerturb_coercivity hε
  have hp_c1 := contDiffOn_quadParamPerturb ε
  have hcnt : thetaHCount quadParamField Set.univ 0 1 0 = 0 := by
    rw [thetaHCount_eq_thetaKCount, thetaKCount_quadParamField]
  rw [mem_existentialClassPH_iff]
  refine ⟨exists_isCauchySolOn_quadParamField hp_c1.continuousOn, fun k ↦ ?_⟩
  have hk0 : k.val = 0 := by have := k.isLt; omega
  have hsucc : k.succ = Fin.last (thetaHCount quadParamField Set.univ 0 1 0 + 1) := by
    ext; simp [Fin.val_succ, Fin.val_last, hk0, hcnt]
  rw [show k.castSucc = 0 from Fin.ext hk0, hsucc, tauH_zero, tauH_last]
  refine ⟨α, β, 1, 1, ?_⟩; rw [inHInterval_iff]
  refine ⟨hp_c1, hα, hβ, h1, h2, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ?_, ?_⟩))⟩ <;>
    simp [bmat_quadParamField]

private lemma not_isLocallyIdentifiable_of_perturb
    {P : Set (ℝ → EuclideanSpace ℝ (Fin 1))} {Θ : Set ℝ} (hΘ : Θ = {0, 1})
    (hmem : ∀ {ε : ℝ}, 0 < ε → quadParamPerturb ε ∈ P) :
    ¬ IsLocallyIdentifiable quadParamField Set.univ 0 1 P Θ 0 := by
  rw [isLocallyIdentifiable_iff, hΘ]
  rintro ⟨_, ε, hε, hdist⟩
  obtain ⟨hsup_pos, hsup_lt, _⟩ := supNormOn_quadParamPerturb_bounds hε
  have hp_cont := (contDiffOn_quadParamPerturb ε).continuousOn
  have hp0_cont : ContinuousOn (0 : ℝ → EuclideanSpace ℝ (Fin 1)) (Set.Icc 0 1) :=
    continuousOn_const
  have hsol0 : IsCauchySolOn quadParamField Set.univ 0 1 0 0 := by
    have htraj : quadParamTrajectory 0 = 0 := by
      ext t i; rw [quadParamTrajectory, toLp_fin1_eq_smul]; simp
    have hsol := isCauchySolOn_quadParamTrajectory hp0_cont
    rwa [htraj] at hsol
  have hsub_p : (fun t ↦ quadParamPerturb ε t - (0 : ℝ → EuclideanSpace ℝ (Fin 1)) t) =
      quadParamPerturb ε := by ext t; simp
  have hd := hdist (quadParamPerturb ε) (hmem hε) (by rwa [hsub_p]) (by rwa [hsub_p])
  have hsub_Icc : ({0, 1} : Set ℝ) ⊆ Set.Icc 0 1 := by
    rintro t (rfl | rfl)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  rw [isDistinguishableOn_iff_of_isCauchySolOn zero_lt_one isRegularField_quadParamField
    hp0_cont hp_cont hsol0 (isCauchySolOn_quadParamTrajectory hp_cont) hsub_Icc] at hd
  rcases hd with ⟨θ, rfl | rfl, hne⟩
  · exact hne (by rw [quadParamTrajectory, intervalIntegral.integral_same, toLp_fin1_eq_smul]; simp)
  · exact hne (quadParamTrajectory_one_quadParamPerturb hε).symm

/-- Failure of local identifiability on `thetaK` when the subinterval constants in $\mathcal{P}_K$
are quantified existentially per parameter `p`: for $\dot{x} = p + p^2$ on `[0, 1]` at `p₀ = 0`,
all regularity, global solvability, and `InClassK` hypotheses hold, yet `0` is not locally
identifiable in `existentialClassPK` by observations on `thetaK`. -/
theorem not_isLocallyIdentifiable_existentialClassPK :
    ¬ IsLocallyIdentifiable quadParamField Set.univ 0 1
      (existentialClassPK quadParamField Set.univ 0 1 0)
      (thetaK quadParamField Set.univ 0 1 0) 0 :=
  not_isLocallyIdentifiable_of_perturb thetaK_quadParamField mem_existentialClassPK_quadParamPerturb

/-- Failure of local identifiability on `thetaH` when the subinterval constants in $\mathcal{P}_H$
are quantified existentially per parameter `p`: for $\dot{x} = p + p^2$ on `[0, 1]` at `p₀ = 0`,
all regularity, global solvability, and `InClassH` hypotheses hold, yet `0` is not locally
identifiable in `existentialClassPH` by observations on `thetaH`. -/
theorem not_isLocallyIdentifiable_existentialClassPH :
    ¬ IsLocallyIdentifiable quadParamField Set.univ 0 1
      (existentialClassPH quadParamField Set.univ 0 1 0)
      (thetaH quadParamField Set.univ 0 1 0) 0 :=
  not_isLocallyIdentifiable_of_perturb thetaH_quadParamField mem_existentialClassPH_quadParamPerturb

end QuadParamCounterexample

end Papers.arxiv_2512_22053
