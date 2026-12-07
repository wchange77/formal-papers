module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shipra Mahata, Samala Rathan, "Explicit
   Runge-Kutta Methods with Multiquadric and Inverse Multiquadric Radial Basis Functions",
   arXiv:2507.14474, https://arxiv.org/abs/2507.14474. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Taylor

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Uniform ODE Regularity and Multivariate Taylor Bounds on Compact Intervals

Uniform compact-box Taylor remainder estimates for smooth ODEs $u'(t) = f(t, u(t))$ and stage
evaluations $f(t_0 + \Delta t, u_0 + \Delta y)$, supporting the uniform global convergence
theorems (Theorems 4.1–4.4 of `arXiv:2507.14474`).

## Main declarations

- `contDiffOn_u_of_ode`: regularity bootstrap from `ContDiff ℝ n (Function.uncurry f)` and
  `HasDerivAt u (f t (u t)) t` on `[a, b]` (`a < b`) to `ContDiffOn ℝ (n + 1 : ℕ) u`.
- `odeFlowD`, `odeFlowD_def`, `odeFlowD_apply`, `odeFlowD_sq_eq`: differential operator along the
  ODE flow $D G = G_t + F \cdot G_u$ and its second iterate identity.
- `uniform_ode_taylor2`, `uniform_ode_taylor3`: uniform second- and third-order ODE Taylor
  remainder bounds on `[a, b]`.
- `uniform_stage_taylor1`, `uniform_stage_taylor2`: uniform first- and second-order bivariate
  Taylor remainder bounds on a compact rectangle.

## Source correspondence

- `IJCMmanuscript.tex` (`arXiv:2507.14474v2`, Section 4):
  - Uniform Taylor expansions along the ODE flow and stage increments
    (`IJCMmanuscript.tex` lines 669–994).
-/

public section

namespace Papers.arxiv_2507_14474

open scoped ContDiff

/-! ### Uniform ODE Regularity Bootstrap -/

section UniformTaylor

/-- If `f` is `ContDiff ℝ n` and `u` solves `u'(t) = f(t, u(t))` on `[a, b]` (`a < b`), then
`u` is `ContDiffOn ℝ (n + 1 : ℕ)` on `[a, b]`. -/
theorem contDiffOn_u_of_ode {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {a b : ℝ} {n : ℕ} (hab : a < b)
    (hf : ContDiff ℝ n (Function.uncurry f))
    (hu : ∀ t ∈ Set.Icc a b, HasDerivAt u (f t (u t)) t) :
    ContDiffOn ℝ (n + 1 : ℕ) u (Set.Icc a b) := by
  let F : ℝ × ℝ → ℝ := Function.uncurry f
  have hu_diff : DifferentiableOn ℝ u (Set.Icc a b) :=
    fun t ht ↦ (hu t ht).differentiableAt.differentiableWithinAt
  have hderiv : Set.EqOn (derivWithin u (Set.Icc a b)) (fun t ↦ F (t, u t)) (Set.Icc a b) :=
    fun t ht ↦ (hu t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)
  have hstep : ∀ k : ℕ, k ≤ n + 1 → ContDiffOn ℝ k u (Set.Icc a b) := by
    intro k hk
    induction k with
    | zero => exact contDiffOn_zero.mpr hu_diff.continuousOn
    | succ k ih =>
      have hk_le : k ≤ n := Nat.le_of_succ_le_succ hk
      have huk : ContDiffOn ℝ k u (Set.Icc a b) := ih (hk_le.trans (Nat.le_succ n))
      have hF : ContDiffOn ℝ k F Set.univ := (hf.of_le (Nat.cast_le.mpr hk_le)).contDiffOn
      have hcomp : ContDiffOn ℝ k (fun t ↦ F (t, u t)) (Set.Icc a b) :=
        hF.comp (contDiffOn_id.prodMk huk) fun _ _ ↦ Set.mem_univ _
      have hcd : ContDiffOn ℝ ((k : ℕ∞ω) + 1) u (Set.Icc a b) :=
        (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)).mpr
          ⟨hu_diff, by simp, hcomp.congr hderiv⟩
      simpa [Nat.cast_add, Nat.cast_one] using hcd
  exact hstep (n + 1) le_rfl

/-- Total derivative operator along an ODE vector field:
`odeFlowD F G z = G_t(z) + F(z) * G_u(z)`. -/
noncomputable def odeFlowD (F G : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ G z (1, 0) + F z * fderiv ℝ G z (0, 1)

/-- Definitional unfolding of `odeFlowD`. -/
lemma odeFlowD_def (F G : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    odeFlowD F G z = fderiv ℝ G z (1, 0) + F z * fderiv ℝ G z (0, 1) := by
  rw [odeFlowD]

/-- Evaluation formula for `odeFlowD`. -/
@[simp, grind =] lemma odeFlowD_apply (F G : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    odeFlowD F G z = fderiv ℝ G z (1, 0) + F z * fderiv ℝ G z (0, 1) := by
  rw [odeFlowD]

private noncomputable def segD (Δt Δy : ℝ) (G : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  Δt * fderiv ℝ G z (1, 0) + Δy * fderiv ℝ G z (0, 1)

/-- Directional Fréchet derivative regularity helper on a normed space. -/
theorem contDiff_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℝ} {n : ℕ} (hG : ContDiff ℝ (n + 1 : ℕ) G) (v : E) :
    ContDiff ℝ n (fun z ↦ fderiv ℝ G z v) :=
  (hG.fderiv_right (m := (n : ℕ∞ω)) (by norm_cast)).clm_apply contDiff_const

private lemma contDiff_odeFlowD {F G : ℝ × ℝ → ℝ} {n : ℕ} (hF : ContDiff ℝ n F)
    (hG : ContDiff ℝ (n + 1 : ℕ) G) : ContDiff ℝ n (odeFlowD F G) :=
  (contDiff_fderiv_apply hG (1, 0)).add (hF.mul (contDiff_fderiv_apply hG (0, 1)))

private lemma contDiff_segD {Δt Δy : ℝ} {G : ℝ × ℝ → ℝ} {n : ℕ}
    (hG : ContDiff ℝ (n + 1 : ℕ) G) : ContDiff ℝ n (segD Δt Δy G) :=
  (contDiff_const.mul (contDiff_fderiv_apply hG (1, 0))).add
    (contDiff_const.mul (contDiff_fderiv_apply hG (0, 1)))

private lemma hasDerivAt_comp_prod_gen {G : ℝ × ℝ → ℝ} {γ₁ γ₂ : ℝ → ℝ} {γ₁' γ₂' s : ℝ}
    (hG : DifferentiableAt ℝ G (γ₁ s, γ₂ s)) (h₁ : HasDerivAt γ₁ γ₁' s)
    (h₂ : HasDerivAt γ₂ γ₂' s) : HasDerivAt (fun r ↦ G (γ₁ r, γ₂ r))
      (γ₁' * fderiv ℝ G (γ₁ s, γ₂ s) (1, 0) +
        γ₂' * fderiv ℝ G (γ₁ s, γ₂ s) (0, 1)) s := by
  refine (hG.hasFDerivAt.comp_hasDerivAt s (h₁.prodMk h₂)).congr_deriv ?_
  have hs : (γ₁', γ₂') = γ₁' • ((1 : ℝ), (0 : ℝ)) + γ₂' • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hs, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma hasDerivAt_ode_comp {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {a b t₀ h : ℝ}
    (hu : ∀ t ∈ Set.Icc a b, HasDerivAt u (f t (u t)) t)
    (hsub : ∀ s ∈ Set.Icc (0 : ℝ) 1, t₀ + s * h ∈ Set.Icc a b)
    {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun r ↦ G (t₀ + r * h, u (t₀ + r * h)))
      (h * odeFlowD (Function.uncurry f) G (t₀ + s * h, u (t₀ + s * h))) s := by
  have hlin : HasDerivAt (fun r ↦ t₀ + r * h) h s := by
    simpa using ((hasDerivAt_id s).mul_const h).const_add t₀
  have hu_comp : HasDerivAt (fun r ↦ u (t₀ + r * h))
      (h * f (t₀ + s * h) (u (t₀ + s * h))) s := by
    have hc := (hu _ (hsub s hs)).comp s hlin
    simpa [Function.comp_def, mul_comm] using hc
  have hd := hasDerivAt_comp_prod_gen (hG.differentiable one_ne_zero _) hlin hu_comp
  exact hd.congr_deriv (by dsimp only [odeFlowD, Function.uncurry_apply_pair]; ring)

private lemma derivWithin_ode_eqOn {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {a b t₀ h : ℝ}
    (hu : ∀ t ∈ Set.Icc a b, HasDerivAt u (f t (u t)) t)
    (hsub : ∀ s ∈ Set.Icc (0 : ℝ) 1, t₀ + s * h ∈ Set.Icc a b)
    {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G) :
    Set.EqOn (derivWithin (fun r ↦ G (t₀ + r * h, u (t₀ + r * h))) (Set.Icc 0 1))
      (fun s ↦ h * odeFlowD (Function.uncurry f) G (t₀ + s * h, u (t₀ + s * h)))
      (Set.Icc 0 1) :=
  fun _ hs ↦ (hasDerivAt_ode_comp hu hsub hG hs).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one _ hs)

private lemma derivWithin_ode_u_eqOn {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {a b t₀ h : ℝ}
    (hu : ∀ t ∈ Set.Icc a b, HasDerivAt u (f t (u t)) t)
    (hsub : ∀ s ∈ Set.Icc (0 : ℝ) 1, t₀ + s * h ∈ Set.Icc a b) :
    Set.EqOn (derivWithin (fun r ↦ u (t₀ + r * h)) (Set.Icc 0 1))
      (fun s ↦ h * Function.uncurry f (t₀ + s * h, u (t₀ + s * h))) (Set.Icc 0 1) := by
  intro s hs
  have hlin : HasDerivAt (fun r ↦ t₀ + r * h) h s := by
    simpa using ((hasDerivAt_id s).mul_const h).const_add t₀
  have hu_comp := ((hu _ (hsub s hs)).comp s hlin).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one _ hs)
  simpa [Function.comp_def, mul_comm, Function.uncurry_apply_pair] using hu_comp

private lemma iteratedDerivWithin_ode_u_eq {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {a b t₀ h : ℝ}
    (hu : ∀ t ∈ Set.Icc a b, HasDerivAt u (f t (u t)) t)
    (hsub : ∀ s ∈ Set.Icc (0 : ℝ) 1, t₀ + s * h ∈ Set.Icc a b) :
    (∀ s ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin 1 (fun r ↦ u (t₀ + r * h)) (Set.Icc 0 1) s =
        h * Function.uncurry f (t₀ + s * h, u (t₀ + s * h))) ∧
    (ContDiff ℝ 1 (Function.uncurry f) → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin 2 (fun r ↦ u (t₀ + r * h)) (Set.Icc 0 1) s =
        h ^ 2 * odeFlowD (Function.uncurry f) (Function.uncurry f)
          (t₀ + s * h, u (t₀ + s * h))) ∧
    (ContDiff ℝ 2 (Function.uncurry f) → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin 3 (fun r ↦ u (t₀ + r * h)) (Set.Icc 0 1) s =
        h ^ 3 * odeFlowD (Function.uncurry f)
          (odeFlowD (Function.uncurry f) (Function.uncurry f))
          (t₀ + s * h, u (t₀ + s * h))) ∧
    (ContDiff ℝ 3 (Function.uncurry f) → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin 4 (fun r ↦ u (t₀ + r * h)) (Set.Icc 0 1) s =
        h ^ 4 * odeFlowD (Function.uncurry f)
          (odeFlowD (Function.uncurry f)
            (odeFlowD (Function.uncurry f) (Function.uncurry f)))
          (t₀ + s * h, u (t₀ + s * h))) := by
  set F := Function.uncurry f
  have h1 : Set.EqOn (iteratedDerivWithin 1 (fun r ↦ u (t₀ + r * h)) (Set.Icc 0 1))
      (fun s ↦ h * F (t₀ + s * h, u (t₀ + s * h))) (Set.Icc 0 1) := by
    intro s hs
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_zero]
    exact derivWithin_ode_u_eqOn hu hsub hs
  have h2_fn : ContDiff ℝ 1 F →
      Set.EqOn (iteratedDerivWithin 2 (fun r ↦ u (t₀ + r * h)) (Set.Icc 0 1))
        (fun s ↦ h ^ 2 * odeFlowD F F (t₀ + s * h, u (t₀ + s * h))) (Set.Icc 0 1) := by
    intro hf1 s hs
    have hd : DifferentiableWithinAt ℝ
        (fun r ↦ F (t₀ + r * h, u (t₀ + r * h))) (Set.Icc 0 1) s :=
      (hasDerivAt_ode_comp hu hsub hf1 hs).hasDerivWithinAt.differentiableWithinAt
    rw [iteratedDerivWithin_succ, derivWithin_congr h1 (h1 hs), derivWithin_const_mul _ hd,
      derivWithin_ode_eqOn hu hsub hf1 hs]
    ring
  have h3_fn : ContDiff ℝ 2 F →
      Set.EqOn (iteratedDerivWithin 3 (fun r ↦ u (t₀ + r * h)) (Set.Icc 0 1))
        (fun s ↦ h ^ 3 * odeFlowD F (odeFlowD F F) (t₀ + s * h, u (t₀ + s * h)))
        (Set.Icc 0 1) := by
    intro hf2 s hs
    have h2' := h2_fn (hf2.of_le (by norm_num))
    have hG1 : ContDiff ℝ 1 (odeFlowD F F) := contDiff_odeFlowD (hf2.of_le (by norm_num)) hf2
    have hd : DifferentiableWithinAt ℝ
        (fun r ↦ odeFlowD F F (t₀ + r * h, u (t₀ + r * h))) (Set.Icc 0 1) s :=
      (hasDerivAt_ode_comp hu hsub hG1 hs).hasDerivWithinAt.differentiableWithinAt
    rw [iteratedDerivWithin_succ, derivWithin_congr h2' (h2' hs), derivWithin_const_mul _ hd,
      derivWithin_ode_eqOn hu hsub hG1 hs]
    ring
  refine ⟨h1, h2_fn, h3_fn, ?_⟩
  intro hf3 s hs
  have h3' := h3_fn (hf3.of_le (by norm_num))
  have hG1 : ContDiff ℝ 2 (odeFlowD F F) := contDiff_odeFlowD (hf3.of_le (by norm_num)) hf3
  have hG2 : ContDiff ℝ 1 (odeFlowD F (odeFlowD F F)) :=
    contDiff_odeFlowD (hf3.of_le (by norm_num)) hG1
  have hd : DifferentiableWithinAt ℝ
      (fun r ↦ odeFlowD F (odeFlowD F F) (t₀ + r * h, u (t₀ + r * h))) (Set.Icc 0 1) s :=
    (hasDerivAt_ode_comp hu hsub hG2 hs).hasDerivWithinAt.differentiableWithinAt
  rw [iteratedDerivWithin_succ, derivWithin_congr h3' (h3' hs), derivWithin_const_mul _ hd,
    derivWithin_ode_eqOn hu hsub hG2 hs]
  ring

/-- Expansion of the second ODE flow derivative `odeFlowD F (odeFlowD F F) z` into partial
derivatives of `F` up to second order. -/
theorem odeFlowD_sq_eq {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (z : ℝ × ℝ) :
    odeFlowD F (odeFlowD F F) z =
      (fderiv ℝ (fderiv ℝ F) z (1, 0) (1, 0) +
        2 * F z * fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1) +
        F z ^ 2 * fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1)) +
        fderiv ℝ F z (0, 1) * (fderiv ℝ F z (1, 0) + F z * fderiv ℝ F z (0, 1)) := by
  have hfderiv_apply : ∀ v : ℝ × ℝ,
      HasFDerivAt (fun w ↦ fderiv ℝ F w v) ((fderiv ℝ (fderiv ℝ F) z).flip v) z := fun v ↦ by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      ((hF.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt
        one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const v _)
  have hF_fd : HasFDerivAt F (fderiv ℝ F z) z := (hF.differentiable (by decide) z).hasFDerivAt
  have hG : HasFDerivAt (odeFlowD F F)
      ((fderiv ℝ (fderiv ℝ F) z).flip (1, 0) +
        (F z • (fderiv ℝ (fderiv ℝ F) z).flip (0, 1) +
          fderiv ℝ F z (0, 1) • fderiv ℝ F z)) z :=
    (hfderiv_apply (1, 0)).add (hF_fd.mul (hfderiv_apply (0, 1)))
  have hsym : fderiv ℝ (fderiv ℝ F) z (0, 1) (1, 0) = fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1) :=
    ((hF.contDiffAt).isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  rw [odeFlowD_def, hG.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, hsym]
  ring

private lemma sub_interval_mem_Icc {a b t₀ h s : ℝ} (hh : 0 ≤ h) (ht₀ : t₀ ∈ Set.Icc a b)
    (hth : t₀ + h ∈ Set.Icc a b) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    t₀ + s * h ∈ Set.Icc a b :=
  ⟨by linarith [ht₀.1, mul_nonneg hs.1 hh],
   by linarith [hth.2, mul_le_of_le_one_left hh hs.2]⟩

/-- Uniform second-order ODE Taylor remainder bound on `[a, b]`. -/
theorem uniform_ode_taylor2 {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hu : ∀ t ∈ Set.Icc a b, HasDerivAt u (f t (u t)) t) :
    ∃ C ≥ 0, ∀ t₀ h : ℝ, 0 ≤ h → t₀ ∈ Set.Icc a b → t₀ + h ∈ Set.Icc a b →
      |u (t₀ + h) - (u t₀ + h * f t₀ (u t₀) +
        (1 / 2 : ℝ) * h ^ 2 * odeFlowD (Function.uncurry f) (Function.uncurry f) (t₀, u t₀))| ≤
        C * h ^ 3 := by
  set F := Function.uncurry f
  have hucd : ContDiffOn ℝ 3 u (Set.Icc a b) := by
    simpa [Nat.cast_add, Nat.cast_one] using contDiffOn_u_of_ode hab hf hu
  have hG2 : Continuous (odeFlowD F (odeFlowD F F)) :=
    (contDiff_odeFlowD (hf.of_le (by norm_num))
      (contDiff_odeFlowD (hf.of_le (by norm_num)) hf)).continuous
  have hcomp_cont : ContinuousOn (fun t ↦ odeFlowD F (odeFlowD F F) (t, u t)) (Set.Icc a b) :=
    hG2.comp_continuousOn (continuousOn_id.prodMk hucd.continuousOn)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcomp_cont
  refine ⟨max M 0 / 2, by positivity, fun t₀ h hh ht₀ hth ↦ ?_⟩
  rcases hh.eq_or_lt with rfl | _
  · simp
  have hsub : ∀ s ∈ Set.Icc (0 : ℝ) 1, t₀ + s * h ∈ Set.Icc a b :=
    fun s hs ↦ sub_interval_mem_Icc hh ht₀ hth hs
  have hφ : ContDiffOn ℝ ((2 : ℕ) + 1) (fun s ↦ u (t₀ + s * h)) (Set.Icc 0 1) := by
    have hcomp := hucd.comp (contDiffOn_const.add (contDiffOn_id.mul contDiffOn_const))
      (fun s hs ↦ hsub s hs)
    simpa only [Function.comp_def, id_eq, show ((2 : ℕ) : ℕ∞ω) + 1 = 3 by norm_num] using hcomp
  obtain ⟨hd1, hd2, hd3, _⟩ := iteratedDerivWithin_ode_u_eq hu hsub
  have hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin 3 (fun r ↦ u (t₀ + r * h)) (Set.Icc 0 1) s‖ ≤
        max M 0 * h ^ 3 := fun s hs ↦ by
    rw [hd3 hf s hs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hh 3), mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((hM _ (hsub s hs)).trans (le_max_left M 0)) (pow_nonneg hh 3)
  have hrem := taylor_mean_remainder_bound (n := 2) hφ
    (Set.right_mem_Icc.mpr zero_le_one) hbd
  have hpoly : taylorWithinEval (fun r ↦ u (t₀ + r * h)) 2 (Set.Icc 0 1) 0 1 =
      u t₀ + h * f t₀ (u t₀) + (1 / 2 : ℝ) * h ^ 2 * odeFlowD F F (t₀, u t₀) := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    have h0 : iteratedDerivWithin 0 (fun r ↦ u (t₀ + r * h)) (Set.Icc 0 1) 0 = u t₀ := by
      simp [iteratedDerivWithin_zero]
    have h1' := hd1 0 (Set.left_mem_Icc.mpr zero_le_one)
    have h2' := hd2 (hf.of_le (by norm_num)) 0 (Set.left_mem_Icc.mpr zero_le_one)
    simp only [zero_mul, add_zero] at h1' h2'
    simp only [Nat.factorial_zero, Nat.factorial_one, show Nat.factorial 2 = 2 by decide,
      Nat.cast_one, Nat.cast_ofNat, sub_zero, one_pow, pow_zero, inv_one, smul_eq_mul,
      zero_add, h0, h1', h2', F, Function.uncurry_apply_pair]
    ring
  rw [hpoly, Real.norm_eq_abs] at hrem
  simp only [one_mul, show Nat.factorial 2 = 2 by decide, Nat.cast_ofNat, sub_zero,
    one_pow] at hrem
  exact hrem.trans_eq (by ring)

/-- Uniform third-order ODE Taylor remainder bound on `[a, b]`. -/
theorem uniform_ode_taylor3 {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiff ℝ 3 (Function.uncurry f))
    (hu : ∀ t ∈ Set.Icc a b, HasDerivAt u (f t (u t)) t) :
    ∃ C ≥ 0, ∀ t₀ h : ℝ, 0 ≤ h → t₀ ∈ Set.Icc a b → t₀ + h ∈ Set.Icc a b →
      |u (t₀ + h) - (u t₀ + h * f t₀ (u t₀) +
        (1 / 2 : ℝ) * h ^ 2 * odeFlowD (Function.uncurry f) (Function.uncurry f) (t₀, u t₀) +
        (1 / 6 : ℝ) * h ^ 3 *
          odeFlowD (Function.uncurry f)
            (odeFlowD (Function.uncurry f) (Function.uncurry f)) (t₀, u t₀))| ≤ C * h ^ 4 := by
  set F := Function.uncurry f
  have hucd : ContDiffOn ℝ 4 u (Set.Icc a b) := by
    simpa [Nat.cast_add, Nat.cast_one] using contDiffOn_u_of_ode hab hf hu
  have hG1 : ContDiff ℝ 2 (odeFlowD F F) := contDiff_odeFlowD (hf.of_le (by norm_num)) hf
  have hG2 : ContDiff ℝ 1 (odeFlowD F (odeFlowD F F)) :=
    contDiff_odeFlowD (hf.of_le (by norm_num)) hG1
  have hG3 : Continuous (odeFlowD F (odeFlowD F (odeFlowD F F))) :=
    (contDiff_odeFlowD (hf.of_le (by norm_num)) hG2).continuous
  have hcomp_cont : ContinuousOn
      (fun t ↦ odeFlowD F (odeFlowD F (odeFlowD F F)) (t, u t)) (Set.Icc a b) :=
    hG3.comp_continuousOn (continuousOn_id.prodMk hucd.continuousOn)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcomp_cont
  refine ⟨max M 0 / 6, by positivity, fun t₀ h hh ht₀ hth ↦ ?_⟩
  rcases hh.eq_or_lt with rfl | _
  · simp
  have hsub : ∀ s ∈ Set.Icc (0 : ℝ) 1, t₀ + s * h ∈ Set.Icc a b :=
    fun s hs ↦ sub_interval_mem_Icc hh ht₀ hth hs
  have hφ : ContDiffOn ℝ ((3 : ℕ) + 1) (fun s ↦ u (t₀ + s * h)) (Set.Icc 0 1) := by
    have hcomp := hucd.comp (contDiffOn_const.add (contDiffOn_id.mul contDiffOn_const))
      (fun s hs ↦ hsub s hs)
    simpa only [Function.comp_def, id_eq, show ((3 : ℕ) : ℕ∞ω) + 1 = 4 by norm_num] using hcomp
  obtain ⟨hd1, hd2, hd3, hd4⟩ := iteratedDerivWithin_ode_u_eq hu hsub
  have hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin 4 (fun r ↦ u (t₀ + r * h)) (Set.Icc 0 1) s‖ ≤
        max M 0 * h ^ 4 := fun s hs ↦ by
    rw [hd4 hf s hs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hh 4), mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((hM _ (hsub s hs)).trans (le_max_left M 0)) (pow_nonneg hh 4)
  have hrem := taylor_mean_remainder_bound (n := 3) hφ
    (Set.right_mem_Icc.mpr zero_le_one) hbd
  have hpoly : taylorWithinEval (fun r ↦ u (t₀ + r * h)) 3 (Set.Icc 0 1) 0 1 =
      u t₀ + h * f t₀ (u t₀) + (1 / 2 : ℝ) * h ^ 2 * odeFlowD F F (t₀, u t₀) +
        (1 / 6 : ℝ) * h ^ 3 * odeFlowD F (odeFlowD F F) (t₀, u t₀) := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    have h0 : iteratedDerivWithin 0 (fun r ↦ u (t₀ + r * h)) (Set.Icc 0 1) 0 = u t₀ := by
      simp [iteratedDerivWithin_zero]
    have h1' := hd1 0 (Set.left_mem_Icc.mpr zero_le_one)
    have h2' := hd2 (hf.of_le (by norm_num)) 0 (Set.left_mem_Icc.mpr zero_le_one)
    have h3' := hd3 (hf.of_le (by norm_num)) 0 (Set.left_mem_Icc.mpr zero_le_one)
    simp only [zero_mul, add_zero] at h1' h2' h3'
    simp only [Nat.factorial_zero, Nat.factorial_one, show Nat.factorial 2 = 2 by decide,
      show Nat.factorial 3 = 6 by decide, Nat.cast_one, Nat.cast_ofNat, sub_zero, one_pow,
      pow_zero, inv_one, smul_eq_mul, zero_add, h0, h1', h2', h3', F, Function.uncurry_apply_pair]
    ring
  rw [hpoly, Real.norm_eq_abs] at hrem
  simp only [one_mul, show Nat.factorial 3 = 6 by decide, Nat.cast_ofNat, sub_zero,
    one_pow] at hrem
  exact hrem.trans_eq (by ring)

private lemma hasDerivAt_seg_comp {t₀ u₀ Δt Δy s : ℝ} {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G) :
    HasDerivAt (fun r ↦ G (t₀ + r * Δt, u₀ + r * Δy))
      (segD Δt Δy G (t₀ + s * Δt, u₀ + s * Δy)) s := by
  have h1 : HasDerivAt (fun r ↦ t₀ + r * Δt) Δt s := by
    simpa using ((hasDerivAt_id s).mul_const Δt).const_add t₀
  have h2 : HasDerivAt (fun r ↦ u₀ + r * Δy) Δy s := by
    simpa using ((hasDerivAt_id s).mul_const Δy).const_add u₀
  exact hasDerivAt_comp_prod_gen (hG.differentiable one_ne_zero _) h1 h2

private lemma segD_sq_eq {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (Δt Δy : ℝ) (z : ℝ × ℝ) :
    segD Δt Δy (segD Δt Δy F) z =
      Δt ^ 2 * fderiv ℝ (fderiv ℝ F) z (1, 0) (1, 0) +
        2 * Δt * Δy * fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1) +
        Δy ^ 2 * fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1) := by
  have hfderiv_apply : ∀ v : ℝ × ℝ,
      HasFDerivAt (fun w ↦ fderiv ℝ F w v) ((fderiv ℝ (fderiv ℝ F) z).flip v) z := fun v ↦ by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      ((hF.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt
        one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const v _)
  have hG : HasFDerivAt (segD Δt Δy F)
      (Δt • (fderiv ℝ (fderiv ℝ F) z).flip (1, 0) +
        Δy • (fderiv ℝ (fderiv ℝ F) z).flip (0, 1)) z :=
    ((hfderiv_apply (1, 0)).const_mul Δt).add ((hfderiv_apply (0, 1)).const_mul Δy)
  have hsym : fderiv ℝ (fderiv ℝ F) z (0, 1) (1, 0) = fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1) :=
    ((hF.contDiffAt).isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  dsimp only [segD]
  rw [hG.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, hsym]
  ring

private lemma segD_cube_eq {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 3 F) (Δt Δy : ℝ) (z : ℝ × ℝ) :
    segD Δt Δy (segD Δt Δy (segD Δt Δy F)) z =
      Δt ^ 3 * fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (1, 0) (1, 0) +
      Δt ^ 2 * Δy * (2 * fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (1, 0) (0, 1) +
        fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (0, 1) (1, 0) (1, 0)) +
      Δt * Δy ^ 2 * (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (0, 1) (0, 1) +
        2 * fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (0, 1) (1, 0) (0, 1)) +
      Δy ^ 3 * fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (0, 1) (0, 1) (0, 1) := by
  have hfd2 : ∀ a b : ℝ × ℝ,
      HasFDerivAt (fun w ↦ fderiv ℝ (fderiv ℝ F) w a b)
        (((fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z).flip a).flip b) z := fun a b ↦ by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      ((((hF.contDiffAt.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
        le_rfl).differentiableAt one_ne_zero).hasFDerivAt.clm_apply
        (hasFDerivAt_const a z)).clm_apply (hasFDerivAt_const b z)
  have hG : HasFDerivAt (segD Δt Δy (segD Δt Δy F))
      ((Δt ^ 2 • ((fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z).flip (1, 0)).flip (1, 0) +
        (2 * Δt * Δy) • ((fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z).flip (1, 0)).flip (0, 1)) +
        Δy ^ 2 • ((fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z).flip (0, 1)).flip (0, 1)) z := by
    have heq : segD Δt Δy (segD Δt Δy F) = fun w ↦
        Δt ^ 2 * fderiv ℝ (fderiv ℝ F) w (1, 0) (1, 0) +
        (2 * Δt * Δy) * fderiv ℝ (fderiv ℝ F) w (1, 0) (0, 1) +
        Δy ^ 2 * fderiv ℝ (fderiv ℝ F) w (0, 1) (0, 1) :=
      funext (segD_sq_eq (hF.of_le (by norm_num)) Δt Δy)
    rw [heq]
    exact (((hfd2 (1, 0) (1, 0)).const_mul (Δt ^ 2)).add
      ((hfd2 (1, 0) (0, 1)).const_mul (2 * Δt * Δy))).add
      ((hfd2 (0, 1) (0, 1)).const_mul (Δy ^ 2))
  dsimp only [segD]
  rw [hG.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  ring

/-- Uniform first-order bivariate Taylor remainder bound on `[t_lo, t_hi] × [u_lo, u_hi]`. -/
theorem uniform_stage_taylor1 {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (t_lo t_hi u_lo u_hi : ℝ) :
    ∃ M ≥ 0, ∀ t₀ u₀ Δt Δy : ℝ,
      (t₀, u₀) ∈ Set.Icc t_lo t_hi ×ˢ Set.Icc u_lo u_hi →
      (t₀ + Δt, u₀ + Δy) ∈ Set.Icc t_lo t_hi ×ˢ Set.Icc u_lo u_hi →
      |f (t₀ + Δt) (u₀ + Δy) - (f t₀ u₀ +
        Δt * fderiv ℝ (Function.uncurry f) (t₀, u₀) (1, 0) +
        Δy * fderiv ℝ (Function.uncurry f) (t₀, u₀) (0, 1))| ≤
          M * (|Δt| + |Δy|) ^ 2 := by
  set F := Function.uncurry f
  set K : Set (ℝ × ℝ) := Set.Icc t_lo t_hi ×ˢ Set.Icc u_lo u_hi
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hD2 : ∀ a b : ℝ × ℝ,
      Continuous (fun z ↦ fderiv ℝ (fderiv ℝ F) z a b) := fun a b ↦
    (((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) le_rfl).continuous.clm_apply
      continuous_const).clm_apply continuous_const
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn (hD2 (1, 0) (1, 0)).continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn (hD2 (1, 0) (0, 1)).continuousOn
  obtain ⟨M₃, hM₃⟩ := hK.exists_bound_of_continuousOn (hD2 (0, 1) (0, 1)).continuousOn
  set M := max (max M₁ M₂) (max M₃ 0)
  have hM_nonneg : 0 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨M, hM_nonneg, fun t₀ u₀ Δt Δy hz₀ hz₁ ↦ ?_⟩
  have hz_seg : ∀ s ∈ Set.Icc (0 : ℝ) 1, (t₀ + s * Δt, u₀ + s * Δy) ∈ K := fun s hs ↦
    ⟨⟨by nlinarith [hz₀.1.1, hz₁.1.1, hs.1, hs.2],
      by nlinarith [hz₀.1.2, hz₁.1.2, hs.1, hs.2]⟩,
     ⟨by nlinarith [hz₀.2.1, hz₁.2.1, hs.1, hs.2],
      by nlinarith [hz₀.2.2, hz₁.2.2, hs.1, hs.2]⟩⟩
  have hψ : ContDiff ℝ 2 (fun s ↦ F (t₀ + s * Δt, u₀ + s * Δy)) :=
    hf.comp ((contDiff_const.add (contDiff_id.mul contDiff_const)).prodMk
      (contDiff_const.add (contDiff_id.mul contDiff_const)))
  have hψ_on : ContDiffOn ℝ ((1 : ℕ) + 1)
      (fun s ↦ F (t₀ + s * Δt, u₀ + s * Δy)) (Set.Icc 0 1) :=
    hψ.contDiffOn
  have hd1 : Set.EqOn
      (iteratedDerivWithin 1 (fun r ↦ F (t₀ + r * Δt, u₀ + r * Δy)) (Set.Icc 0 1))
      (fun s ↦ segD Δt Δy F (t₀ + s * Δt, u₀ + s * Δy)) (Set.Icc 0 1) := fun s hs ↦ by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_zero]
    exact (hasDerivAt_seg_comp (hf.of_le (by norm_num))).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one s hs)
  have hd2 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin 2 (fun r ↦ F (t₀ + r * Δt, u₀ + r * Δy)) (Set.Icc 0 1) s‖ ≤
        M * (|Δt| + |Δy|) ^ 2 := fun s hs ↦ by
    rw [iteratedDerivWithin_succ, derivWithin_congr hd1 (hd1 hs),
      (hasDerivAt_seg_comp (contDiff_segD hf)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one s hs),
      segD_sq_eq hf, Real.norm_eq_abs]
    set z := (t₀ + s * Δt, u₀ + s * Δy)
    have hzs := hz_seg s hs
    have b1 : |fderiv ℝ (fderiv ℝ F) z (1, 0) (1, 0)| ≤ M :=
      (hM₁ z hzs).trans ((le_max_left _ _).trans (le_max_left _ _))
    have b2 : |fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1)| ≤ M :=
      (hM₂ z hzs).trans ((le_max_right _ _).trans (le_max_left _ _))
    have b3 : |fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1)| ≤ M :=
      (hM₃ z hzs).trans ((le_max_left _ _).trans (le_max_right _ _))
    calc |Δt ^ 2 * fderiv ℝ (fderiv ℝ F) z (1, 0) (1, 0) +
          2 * Δt * Δy * fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1) +
          Δy ^ 2 * fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1)|
        ≤ |Δt ^ 2 * fderiv ℝ (fderiv ℝ F) z (1, 0) (1, 0)| +
          |2 * Δt * Δy * fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1)| +
          |Δy ^ 2 * fderiv ℝ (fderiv ℝ F) z (0, 1) (0, 1)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ |Δt| ^ 2 * M + 2 * |Δt| * |Δy| * M + |Δy| ^ 2 * M := by
          simp only [abs_mul, abs_pow, show |(2 : ℝ)| = 2 by norm_num]
          gcongr
      _ = M * (|Δt| + |Δy|) ^ 2 := by ring
  have hrem := taylor_mean_remainder_bound (n := 1) hψ_on
    (Set.right_mem_Icc.mpr zero_le_one) hd2
  have hpoly : taylorWithinEval (fun r ↦ F (t₀ + r * Δt, u₀ + r * Δy)) 1 (Set.Icc 0 1) 0 1 =
      f t₀ u₀ + Δt * fderiv ℝ F (t₀, u₀) (1, 0) + Δy * fderiv ℝ F (t₀, u₀) (0, 1) := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero]
    have h0 : iteratedDerivWithin 0 (fun r ↦ F (t₀ + r * Δt, u₀ + r * Δy)) (Set.Icc 0 1) 0 =
        F (t₀, u₀) := by simp [iteratedDerivWithin_zero]
    have h1' := hd1 (Set.left_mem_Icc.mpr zero_le_one)
    simp only [zero_mul, add_zero] at h1'
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, sub_zero, one_pow,
      pow_zero, inv_one, smul_eq_mul, zero_add, h0, h1', segD]
    dsimp only [F, Function.uncurry_apply_pair]
    ring
  rw [hpoly, Real.norm_eq_abs] at hrem
  simpa [F] using hrem

/-- Uniform second-order bivariate Taylor remainder bound on `[t_lo, t_hi] × [u_lo, u_hi]`. -/
theorem uniform_stage_taylor2 {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 3 (Function.uncurry f))
    (t_lo t_hi u_lo u_hi : ℝ) :
    ∃ M ≥ 0, ∀ t₀ u₀ Δt Δy : ℝ,
      (t₀, u₀) ∈ Set.Icc t_lo t_hi ×ˢ Set.Icc u_lo u_hi →
      (t₀ + Δt, u₀ + Δy) ∈ Set.Icc t_lo t_hi ×ˢ Set.Icc u_lo u_hi →
      |f (t₀ + Δt) (u₀ + Δy) - (f t₀ u₀ +
        (Δt * fderiv ℝ (Function.uncurry f) (t₀, u₀) (1, 0) +
          Δy * fderiv ℝ (Function.uncurry f) (t₀, u₀) (0, 1)) +
        (1 / 2 : ℝ) *
          (Δt ^ 2 * fderiv ℝ (fderiv ℝ (Function.uncurry f)) (t₀, u₀) (1, 0) (1, 0) +
            2 * Δt * Δy * fderiv ℝ (fderiv ℝ (Function.uncurry f)) (t₀, u₀) (1, 0) (0, 1) +
            Δy ^ 2 * fderiv ℝ (fderiv ℝ (Function.uncurry f)) (t₀, u₀) (0, 1) (0, 1)))| ≤
        M * (|Δt| + |Δy|) ^ 3 := by
  set F := Function.uncurry f
  set K : Set (ℝ × ℝ) := Set.Icc t_lo t_hi ×ˢ Set.Icc u_lo u_hi
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hD3 : ∀ a b c : ℝ × ℝ,
      Continuous (fun z ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z a b c) := fun a b c ↦
    ((((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) le_rfl).fderiv_right
      (m := 0) le_rfl).continuous.clm_apply continuous_const).clm_apply
      continuous_const |>.clm_apply continuous_const
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn (hD3 (1, 0) (1, 0) (1, 0)).continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn (hD3 (1, 0) (1, 0) (0, 1)).continuousOn
  obtain ⟨M₃, hM₃⟩ := hK.exists_bound_of_continuousOn (hD3 (0, 1) (1, 0) (1, 0)).continuousOn
  obtain ⟨M₄, hM₄⟩ := hK.exists_bound_of_continuousOn (hD3 (1, 0) (0, 1) (0, 1)).continuousOn
  obtain ⟨M₅, hM₅⟩ := hK.exists_bound_of_continuousOn (hD3 (0, 1) (1, 0) (0, 1)).continuousOn
  obtain ⟨M₆, hM₆⟩ := hK.exists_bound_of_continuousOn (hD3 (0, 1) (0, 1) (0, 1)).continuousOn
  set M := max (max (max M₁ M₂) (max M₃ M₄)) (max (max M₅ M₆) 0)
  have hM_nonneg : 0 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨M / 2, by positivity, fun t₀ u₀ Δt Δy hz₀ hz₁ ↦ ?_⟩
  have hz_seg : ∀ s ∈ Set.Icc (0 : ℝ) 1, (t₀ + s * Δt, u₀ + s * Δy) ∈ K := fun s hs ↦
    ⟨⟨by nlinarith [hz₀.1.1, hz₁.1.1, hs.1, hs.2],
      by nlinarith [hz₀.1.2, hz₁.1.2, hs.1, hs.2]⟩,
     ⟨by nlinarith [hz₀.2.1, hz₁.2.1, hs.1, hs.2],
      by nlinarith [hz₀.2.2, hz₁.2.2, hs.1, hs.2]⟩⟩
  have hψ : ContDiff ℝ 3 (fun s ↦ F (t₀ + s * Δt, u₀ + s * Δy)) :=
    hf.comp ((contDiff_const.add (contDiff_id.mul contDiff_const)).prodMk
      (contDiff_const.add (contDiff_id.mul contDiff_const)))
  have hψ_on : ContDiffOn ℝ ((2 : ℕ) + 1)
      (fun s ↦ F (t₀ + s * Δt, u₀ + s * Δy)) (Set.Icc 0 1) :=
    hψ.contDiffOn
  have hd1 : Set.EqOn
      (iteratedDerivWithin 1 (fun r ↦ F (t₀ + r * Δt, u₀ + r * Δy)) (Set.Icc 0 1))
      (fun s ↦ segD Δt Δy F (t₀ + s * Δt, u₀ + s * Δy)) (Set.Icc 0 1) := fun s hs ↦ by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_zero]
    exact (hasDerivAt_seg_comp (hf.of_le (by norm_num))).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one s hs)
  have hd2 : Set.EqOn
      (iteratedDerivWithin 2 (fun r ↦ F (t₀ + r * Δt, u₀ + r * Δy)) (Set.Icc 0 1))
      (fun s ↦ segD Δt Δy (segD Δt Δy F) (t₀ + s * Δt, u₀ + s * Δy)) (Set.Icc 0 1) :=
    fun s hs ↦ by
      rw [iteratedDerivWithin_succ, derivWithin_congr hd1 (hd1 hs)]
      exact (hasDerivAt_seg_comp
        (contDiff_segD (hf.of_le (by norm_num)))).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one s hs)
  have hd3 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin 3 (fun r ↦ F (t₀ + r * Δt, u₀ + r * Δy)) (Set.Icc 0 1) s‖ ≤
        M * (|Δt| + |Δy|) ^ 3 := fun s hs ↦ by
    rw [iteratedDerivWithin_succ, derivWithin_congr hd2 (hd2 hs),
      (hasDerivAt_seg_comp (contDiff_segD (contDiff_segD hf))).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one s hs),
      segD_cube_eq hf, Real.norm_eq_abs]
    set z := (t₀ + s * Δt, u₀ + s * Δy)
    have hzs := hz_seg s hs
    have b1 : |fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (1, 0) (1, 0)| ≤ M :=
      (hM₁ z hzs).trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
    have b2 : |fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (1, 0) (0, 1)| ≤ M :=
      (hM₂ z hzs).trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
    have b3 : |fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (0, 1) (1, 0) (1, 0)| ≤ M :=
      (hM₃ z hzs).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
    have b4 : |fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (0, 1) (0, 1)| ≤ M :=
      (hM₄ z hzs).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
    have b5 : |fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (0, 1) (1, 0) (0, 1)| ≤ M :=
      (hM₅ z hzs).trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
    have b6 : |fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (0, 1) (0, 1) (0, 1)| ≤ M :=
      (hM₆ z hzs).trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
    have htri : ∀ x y z w : ℝ, |x + y + z + w| ≤ |x| + |y| + |z| + |w| := fun _ _ _ _ ↦
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    refine (htri _ _ _ _).trans ?_
    simp only [abs_mul, abs_pow]
    have h23 : |2 * fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (1, 0) (0, 1) +
        fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (0, 1) (1, 0) (1, 0)| ≤ 3 * M := by
      calc _ ≤ 2 * |fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (1, 0) (0, 1)| +
            |fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (0, 1) (1, 0) (1, 0)| :=
            (abs_add_le _ _).trans (by rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num])
        _ ≤ 2 * M + M := add_le_add (mul_le_mul_of_nonneg_left b2 zero_lt_two.le) b3
        _ = 3 * M := by ring
    have h45 : |fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (0, 1) (0, 1) +
        2 * fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (0, 1) (1, 0) (0, 1)| ≤ 3 * M := by
      calc _ ≤ |fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (1, 0) (0, 1) (0, 1)| +
            2 * |fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (0, 1) (1, 0) (0, 1)| :=
            (abs_add_le _ _).trans (by rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num])
        _ ≤ M + 2 * M := add_le_add b4 (mul_le_mul_of_nonneg_left b5 zero_lt_two.le)
        _ = 3 * M := by ring
    calc _ ≤ |Δt| ^ 3 * M + |Δt| ^ 2 * |Δy| * (3 * M) + |Δt| * |Δy| ^ 2 * (3 * M) +
          |Δy| ^ 3 * M := by gcongr
      _ = M * (|Δt| + |Δy|) ^ 3 := by ring
  have hrem := taylor_mean_remainder_bound (n := 2) hψ_on
    (Set.right_mem_Icc.mpr zero_le_one) hd3
  have hpoly : taylorWithinEval (fun r ↦ F (t₀ + r * Δt, u₀ + r * Δy)) 2 (Set.Icc 0 1) 0 1 =
      f t₀ u₀ + (Δt * fderiv ℝ F (t₀, u₀) (1, 0) + Δy * fderiv ℝ F (t₀, u₀) (0, 1)) +
        (1 / 2 : ℝ) * (Δt ^ 2 * fderiv ℝ (fderiv ℝ F) (t₀, u₀) (1, 0) (1, 0) +
          2 * Δt * Δy * fderiv ℝ (fderiv ℝ F) (t₀, u₀) (1, 0) (0, 1) +
          Δy ^ 2 * fderiv ℝ (fderiv ℝ F) (t₀, u₀) (0, 1) (0, 1)) := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    have h0 : iteratedDerivWithin 0 (fun r ↦ F (t₀ + r * Δt, u₀ + r * Δy)) (Set.Icc 0 1) 0 =
        F (t₀, u₀) := by simp [iteratedDerivWithin_zero]
    have h1' := hd1 (Set.left_mem_Icc.mpr zero_le_one)
    have h2' := hd2 (Set.left_mem_Icc.mpr zero_le_one)
    simp only [zero_mul, add_zero] at h1' h2'
    rw [h2', segD_sq_eq (hf.of_le (by norm_num))] at *
    simp only [Nat.factorial_zero, Nat.factorial_one, show Nat.factorial 2 = 2 by decide,
      Nat.cast_one, Nat.cast_ofNat, sub_zero, one_pow, pow_zero, inv_one, smul_eq_mul,
      zero_add, h0, h1', segD]
    dsimp only [F, Function.uncurry_apply_pair]
    ring
  rw [hpoly, Real.norm_eq_abs] at hrem
  simp only [one_mul, show Nat.factorial 2 = 2 by decide, Nat.cast_ofNat, sub_zero,
    one_pow] at hrem
  simpa [F] using hrem.trans_eq (by ring)

end UniformTaylor

end Papers.arxiv_2507_14474
