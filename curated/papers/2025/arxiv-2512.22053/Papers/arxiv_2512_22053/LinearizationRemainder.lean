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

public import Papers.arxiv_2512_22053.FunctionNorms
public import Papers.arxiv_2512_22053.VariationalOperator

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Linearization Remainder and Perturbed Cauchy Solvability for Parameter-Dependent ODEs

This module defines the variational linearization remainder $G_{\tau,\theta}(\Delta p)$ for the
parameter-dependent ODE system $\dot{x} = f(t, x, p(t))$ on $[0, T]$ with $x(0) = x_0$,
establishes the exact representation
$$x(\theta, \{p\}) - x(\theta, \{p_0\}) =
  Y_\tau(\theta)\Psi_{\tau,\theta}(p - p_0) + G_{\tau,\theta}(p - p_0),$$
proves the small-perturbation $o(\|p - p_0\|_{\tau,\theta})$ estimate when
$x(\tau, \{p\}) = x(\tau, \{p_0\})$, and proves global Cauchy solvability on $[0, T]$ inside $D$
for all continuous parameters $p$ uniformly close to $p_0$, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2512_22053.linearizationRemainder`,
  `Papers.arxiv_2512_22053.linearizationRemainder_def`,
  `Papers.arxiv_2512_22053.cauchySol_sub_eq_fundamentalMatrix_psiOp_add_linearizationRemainder`,
  `Papers.arxiv_2512_22053.linearizationRemainder_o_supNormOn`,
  `Papers.arxiv_2512_22053.exists_isCauchySolOn_of_supNormOn_sub_le`.

## Source correspondence

* `main.tex` (`arXiv:2512.22053v1`, V. S. Shalgin):
  * Lines 116–125: existence and domain containment of the Cauchy solution $x(t, \{p\})$ on
    $[0, T]$ for perturbations $p$ near $p_0$ (`exists_isCauchySolOn_of_supNormOn_sub_le`).
  * Lines 163–183: variational linearization remainder
    $G_{\tau,\theta}(\Delta p)$, exact decomposition formula, and smallness estimate
    $|G_{\tau,\theta}(\Delta p)| / \|\Delta p\|_{\tau,\theta} \to 0$ as
    $\|\Delta p\|_{\tau,\theta} \to 0$.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2512_22053

/-! ## Variational Linearization Remainder Theorem -/

section LinearizationRemainderDefs

variable {n l : ℕ}
  (f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n))
  (D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l)))
  (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ) (p₀ p : ℝ → EuclideanSpace ℝ (Fin l)) (τ θ : ℝ)

/-- Linearization remainder $G_{\tau,\theta}(\Delta p) = (x(\theta,\{p\}) - x(\theta,\{p_0\})) -
Y_\tau(\theta)\Psi_{\tau,\theta}(p - p_0)$. -/
@[nolint defsWithUnderscore]
noncomputable def linearizationRemainder : EuclideanSpace ℝ (Fin n) :=
  (cauchySol f D x₀ T p θ - cauchySol f D x₀ T p₀ θ) -
    (fundamentalMatrix f D x₀ T p₀ τ θ).toEuclideanLin
      (psiOp f D x₀ T p₀ τ θ (fun s ↦ p s - p₀ s))

/-- Definitional unfolding of `Papers.arxiv_2512_22053.linearizationRemainder`. -/
theorem linearizationRemainder_def : linearizationRemainder f D x₀ T p₀ p τ θ =
    (cauchySol f D x₀ T p θ - cauchySol f D x₀ T p₀ θ) -
      (fundamentalMatrix f D x₀ T p₀ τ θ).toEuclideanLin
        (psiOp f D x₀ T p₀ τ θ (fun s ↦ p s - p₀ s)) := by
  rfl

/-- Exact variational decomposition
$x(\theta, \{p\}) - x(\theta, \{p_0\}) =
Y_\tau(\theta)\Psi_{\tau,\theta}(p - p_0) + G_{\tau,\theta}(p - p_0)$. -/
theorem cauchySol_sub_eq_fundamentalMatrix_psiOp_add_linearizationRemainder :
    cauchySol f D x₀ T p θ - cauchySol f D x₀ T p₀ θ =
      (fundamentalMatrix f D x₀ T p₀ τ θ).toEuclideanLin
        (psiOp f D x₀ T p₀ τ θ (fun s ↦ p s - p₀ s)) +
        linearizationRemainder f D x₀ T p₀ p τ θ := by
  rw [linearizationRemainder_def]
  abel

end LinearizationRemainderDefs

section LinearizationRemainderAPI

variable {n l : ℕ}
  {f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
  {D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))}
  {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {p₀ : ℝ → EuclideanSpace ℝ (Fin l)}

private lemma toEuclideanLin_mul_apply {m k r : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin r) ℝ) (v : EuclideanSpace ℝ (Fin r)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  apply WithLp.ofLp_injective 2
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma exists_tube_uniform_bound_of_isRegularField
    (hT : 0 ≤ T) (hf : IsRegularField f D)
    {γ₀ : ℝ → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l)}
    (hγ₀_cont : ContinuousOn γ₀ (Set.Icc 0 T)) (hγ₀_mem : ∀ t ∈ Set.Icc 0 T, γ₀ t ∈ D) :
    ∃ ρ > 0, ∃ L ≥ 0, ∃ K₁ : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l)),
      IsCompact K₁ ∧ K₁ ⊆ D ∧
      (∀ t ∈ Set.Icc 0 T, Metric.ball (γ₀ t) ρ ⊆ K₁) ∧
      (∀ z ∈ K₁, ‖fderiv ℝ (fun w ↦ f (z.1, w)) z.2‖ ≤ L) := by
  classical
  let Df : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun z ↦ fderiv ℝ (fun w ↦ f (z.1, w)) z.2
  have hpoint : ∀ t : ℝ, ∃ r > 0, t ∈ Set.Icc 0 T →
      Metric.closedBall (γ₀ t) (2 * r) ⊆ D ∧
      ∀ z ∈ Metric.closedBall (γ₀ t) (2 * r), ‖Df z‖ ≤ ‖Df (γ₀ t)‖ + 1 := by
    intro t
    by_cases ht : t ∈ Set.Icc 0 T
    · obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hf.isOpen (γ₀ t) (hγ₀_mem t ht)
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.continuousAt_iff.mp
        (hf.continuousOn_fderiv_snd.continuousAt (hf.isOpen.mem_nhds (hγ₀_mem t ht))) 1 one_pos
      let r : ℝ := min r₀ r₁ / 3
      refine ⟨r, by positivity, fun _ ↦ ⟨(Metric.closedBall_subset_ball (by
        dsimp [r]; linarith [min_le_left r₀ r₁])).trans hball₀, fun z hz ↦ ?_⟩⟩
      have hdist : dist z (γ₀ t) < r₁ := by
        have hz' := Metric.mem_closedBall.mp hz
        dsimp [r] at hz'
        linarith [min_le_right r₀ r₁]
      have hdz : ‖Df z - Df (γ₀ t)‖ < 1 := by
        rw [← dist_eq_norm]
        exact hball₁ hdist
      have htri := norm_add_le (Df z - Df (γ₀ t)) (Df (γ₀ t))
      simp only [sub_add_cancel] at htri
      linarith
    · exact ⟨1, one_pos, fun h ↦ absurd h ht⟩
  choose r hr_pos hspec using hpoint
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ :=
    (isCompact_Icc.image_of_continuousOn hγ₀_cont).elim_finite_subcover_image
      (fun t _ ↦ Metric.isOpen_ball) (by
        rintro _ ⟨t, ht, rfl⟩
        exact Set.mem_biUnion ht (Metric.mem_ball_self (hr_pos t)))
  let Fs := hF_fin.toFinset
  have hFs_ne : Fs.Nonempty := by
    obtain ⟨t, htF, _⟩ := Set.mem_iUnion₂.mp (hF_cov ⟨0, Set.left_mem_Icc.mpr hT, rfl⟩)
    exact ⟨t, hF_fin.mem_toFinset.mpr htF⟩
  let ρ := Fs.inf' hFs_ne r
  let L := Fs.sup' hFs_ne (fun t ↦ ‖Df (γ₀ t)‖ + 1)
  refine ⟨ρ, (Finset.lt_inf'_iff hFs_ne).mpr fun t _ ↦ hr_pos t, L,
    by obtain ⟨t₀, ht₀⟩ := hFs_ne; exact le_trans (by positivity) (Finset.le_sup' _ ht₀),
    ⋃ t ∈ Fs, Metric.closedBall (γ₀ t) (2 * r t),
    Fs.isCompact_biUnion fun t _ ↦ isCompact_closedBall _ _,
    Set.iUnion₂_subset fun t htFs ↦ (hspec t (hF_sub (hF_fin.mem_toFinset.mp htFs))).1,
    fun t ht z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨tᵢ, htᵢF, htᵢ_ball⟩ := Set.mem_iUnion₂.mp (hF_cov ⟨t, ht, rfl⟩)
    have htᵢFs : tᵢ ∈ Fs := hF_fin.mem_toFinset.mpr htᵢF
    refine Set.mem_biUnion htᵢFs (Metric.mem_closedBall.mpr ?_)
    have hρ_le : ρ ≤ r tᵢ := Finset.inf'_le r htᵢFs
    exact ((dist_triangle z (γ₀ t) (γ₀ tᵢ)).trans_lt
      (add_lt_add (Metric.mem_ball.mp hz) (Metric.mem_ball.mp htᵢ_ball))).le.trans (by linarith)
  · obtain ⟨tᵢ, htᵢFs, hz_ball⟩ := Set.mem_iUnion₂.mp hz
    exact ((hspec tᵢ (hF_sub (hF_fin.mem_toFinset.mp htᵢFs))).2 z hz_ball).trans
      (Finset.le_sup' (fun t ↦ ‖Df (γ₀ t)‖ + 1) htᵢFs)

private lemma sol_sub_gronwall_of_stay {p : ℝ → EuclideanSpace ℝ (Fin l)}
    {x₀Sol xSol : ℝ → EuclideanSpace ℝ (Fin n)} {τ θ ρ L δ s₁ : ℝ}
    {K₁ : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))}
    (hτ : 0 ≤ τ) (hτθ : τ < θ) (hθ : θ ≤ T) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hp : ContinuousOn p (Set.Icc 0 T))
    (hx₀ : IsCauchySolOn f D x₀ T p₀ x₀Sol) (hx : IsCauchySolOn f D x₀ T p xSol)
    (heqτ : xSol τ = x₀Sol τ) (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hK₁_sub : ∀ t ∈ Set.Icc 0 T, Metric.ball (t, x₀Sol t, p₀ t) ρ ⊆ K₁)
    (hK₁_D : K₁ ⊆ D) (hK₁_L : ∀ z ∈ K₁, ‖fderiv ℝ (fun w ↦ f (z.1, w)) z.2‖ ≤ L)
    (hδ_pos : 0 < δ) (hδ_tube : (L * (θ - τ) * Real.exp (L * (θ - τ)) + 1) * δ < ρ / 2)
    (hsup_lt : supNormOn τ θ (fun s ↦ p s - p₀ s) < δ) (hs₁ : s₁ ∈ Set.Icc τ θ)
    (hstay : ∀ s ∈ Set.Icc τ s₁, ‖xSol s - x₀Sol s‖ ≤ ρ / 2) :
    ∀ s ∈ Set.Icc τ s₁, ‖xSol s - x₀Sol s‖ ≤
      L * supNormOn τ θ (fun r ↦ p r - p₀ r) * (s₁ - τ) * Real.exp (L * (s₁ - τ)) := by
  intro s hs
  let M := supNormOn τ θ (fun r ↦ p r - p₀ r)
  have hM_nn : 0 ≤ M := supNormOn_nonneg hτθ.le _
  have hp_diff_cont := (hp.sub hp₀).mono (Set.Icc_subset_Icc hτ hθ)
  have hsub₁ : Set.Icc τ s₁ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc hτ (hs₁.2.trans hθ)
  have hbound : ∀ u ∈ Set.Icc τ s₁,
      ‖f (u, xSol u, p u) - f (u, x₀Sol u, p₀ u)‖ ≤ L * ‖xSol u - x₀Sol u‖ + L * M := by
    intro u hu
    have hu_Icc : u ∈ Set.Icc τ θ := ⟨hu.1, hu.2.trans hs₁.2⟩
    have hpx_lt : ‖xSol u - x₀Sol u‖ < ρ := (hstay u hu).trans_lt (half_lt_self hρ)
    have hpp_lt : ‖p u - p₀ u‖ < ρ := (norm_le_supNormOn hu_Icc hp_diff_cont).trans_lt
      ((hsup_lt.trans ((le_mul_of_one_le_left hδ_pos.le
        (le_add_of_nonneg_left (by positivity))).trans_lt hδ_tube)).trans (half_lt_self hρ))
    have hzw : ∀ w ∈ Metric.ball (x₀Sol u, p₀ u) ρ,
        (u, w) ∈ Metric.ball (u, x₀Sol u, p₀ u) ρ :=
      fun w hw ↦ Metric.mem_ball.mpr (by
        rw [Prod.dist_eq, dist_self]
        exact max_lt hρ (Metric.mem_ball.mp hw))
    have hw₁ : (xSol u, p u) ∈ Metric.ball (x₀Sol u, p₀ u) ρ := by
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def]
      exact max_lt hpx_lt hpp_lt
    have hmvt : ‖f (u, (xSol u, p u)) - f (u, (x₀Sol u, p₀ u))‖ ≤
        L * ‖(xSol u, p u) - (x₀Sol u, p₀ u)‖ :=
      (convex_ball (x₀Sol u, p₀ u) ρ).norm_image_sub_le_of_norm_fderiv_le
        (f := fun w ↦ f (u, w)) (C := L)
        (fun w hw ↦ hf.differentiableAt_snd (hK₁_D (hK₁_sub u (hsub₁ hu) (hzw w hw))))
        (fun w hw ↦ hK₁_L (u, w) (hK₁_sub u (hsub₁ hu) (hzw w hw)))
        (Metric.mem_ball_self hρ) hw₁
    have hnorm_w : ‖(xSol u, p u) - (x₀Sol u, p₀ u)‖ ≤ ‖xSol u - x₀Sol u‖ + M := by
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right hM_nn)
        ((norm_le_supNormOn hu_Icc hp_diff_cont).trans (le_add_of_nonneg_left (norm_nonneg _)))
    exact hmvt.trans ((mul_le_mul_of_nonneg_left hnorm_w hL).trans_eq (mul_add L _ _))
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le (δ := 0)
    (Set.left_mem_Icc.mpr (hs.1.trans hs.2))
    (fun u hu ↦ ((hx.hasDerivWithinAt u (hsub₁ hu)).sub
      (hx₀.hasDerivWithinAt u (hsub₁ hu))).mono hsub₁)
    (by simp [heqτ]) hbound s hs
  have habs_le : |s - τ| ≤ s₁ - τ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
    linarith [hs.2]
  exact hgr.trans ((TauCeti.gronwallBound_zero_le_mul_exp (x := |s - τ|) hL
    (mul_nonneg hL hM_nn)).trans (mul_le_mul (mul_le_mul_of_nonneg_left habs_le
      (mul_nonneg hL hM_nn)) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs_le hL))
      (Real.exp_pos _).le (mul_nonneg (mul_nonneg hL hM_nn) (by linarith [hs.1, hs.2]))))

private lemma sol_sub_bound_of_supNormOn {p : ℝ → EuclideanSpace ℝ (Fin l)}
    {x₀Sol xSol : ℝ → EuclideanSpace ℝ (Fin n)} {τ θ ρ L δ : ℝ}
    {K₁ : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))}
    (hτ : 0 ≤ τ) (hτθ : τ < θ) (hθ : θ ≤ T) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hp : ContinuousOn p (Set.Icc 0 T))
    (hx₀ : IsCauchySolOn f D x₀ T p₀ x₀Sol) (hx : IsCauchySolOn f D x₀ T p xSol)
    (heqτ : xSol τ = x₀Sol τ) (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hK₁_sub : ∀ t ∈ Set.Icc 0 T, Metric.ball (t, x₀Sol t, p₀ t) ρ ⊆ K₁)
    (hK₁_D : K₁ ⊆ D) (hK₁_L : ∀ z ∈ K₁, ‖fderiv ℝ (fun w ↦ f (z.1, w)) z.2‖ ≤ L)
    (hδ_pos : 0 < δ) (hδ_tube : (L * (θ - τ) * Real.exp (L * (θ - τ)) + 1) * δ < ρ / 2)
    (hsup_lt : supNormOn τ θ (fun s ↦ p s - p₀ s) < δ) :
    ∀ s ∈ Set.Icc τ θ, ‖xSol s - x₀Sol s‖ ≤
      (L * (θ - τ) * Real.exp (L * (θ - τ))) * supNormOn τ θ (fun r ↦ p r - p₀ r) := by
  let M := supNormOn τ θ (fun r ↦ p r - p₀ r)
  have hM_nn : 0 ≤ M := supNormOn_nonneg hτθ.le _
  have hstay_all : ∀ s ∈ Set.Icc τ θ, ‖xSol s - x₀Sol s‖ ≤ ρ / 2 := by
    by_contra hnot
    push Not at hnot
    let S := {s ∈ Set.Icc τ θ | ρ / 2 < ‖xSol s - x₀Sol s‖}
    have hSne : S.Nonempty := by obtain ⟨s, hs, hlt⟩ := hnot; exact ⟨s, hs, hlt⟩
    have hSbdd : BddBelow S := ⟨τ, fun _ hs ↦ hs.1.1⟩
    let s₁ := sInf S
    have hs₁_ge : τ ≤ s₁ := le_csInf hSne fun _ hs ↦ hs.1.1
    have hs₁_le : s₁ ≤ θ := by
      obtain ⟨s, hs⟩ := hSne
      exact (csInf_le hSbdd hs).trans hs.1.2
    have hstay_s₁ : ∀ s ∈ Set.Icc τ s₁, ‖xSol s - x₀Sol s‖ ≤ ρ / 2 := fun s hs ↦ by
      rcases hs.2.eq_or_lt with rfl | hlt
      · rcases hs₁_ge.eq_or_lt with hτs | hτs
        · rw [← hτs]
          simp only [heqτ, sub_self, norm_zero]
          positivity
        · have hsub : Set.Ico τ s₁ ⊆ Set.Icc 0 T := fun u hu ↦
            ⟨hτ.trans hu.1, hu.2.le.trans (hs₁_le.trans hθ)⟩
          have hle_on : ∀ u ∈ Set.Ico τ s₁, ‖xSol u - x₀Sol u‖ ≤ ρ / 2 := fun u hu ↦ by
            by_contra hu_gt
            push Not at hu_gt
            exact hu.2.not_ge (csInf_le hSbdd ⟨⟨hu.1, hu.2.le.trans hs₁_le⟩, hu_gt⟩)
          have : (𝓝[Set.Ico τ s₁] s₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
            (by rw [closure_Ico hτs.ne]; exact ⟨hs₁_ge, le_rfl⟩)
          exact le_of_tendsto (((hx.continuousOn.sub hx₀.continuousOn).norm s₁
            ⟨hτ.trans hs₁_ge, hs₁_le.trans hθ⟩).mono hsub)
            (eventually_nhdsWithin_of_forall hle_on)
      · by_contra hgt
        push Not at hgt
        exact hlt.not_ge (csInf_le hSbdd ⟨⟨hs.1, hlt.le.trans hs₁_le⟩, hgt⟩)
    have hbd_s₁ := sol_sub_gronwall_of_stay hτ hτθ hθ hf hp₀ hp hx₀ hx heqτ hρ hL
      hK₁_sub hK₁_D hK₁_L hδ_pos hδ_tube hsup_lt ⟨hs₁_ge, hs₁_le⟩ hstay_s₁ s₁ ⟨hs₁_ge, le_rfl⟩
    have hst : s₁ - τ ≤ θ - τ := by linarith
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hst (mul_nonneg hL hM_nn))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst hL)) (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg hL hM_nn) (by linarith))
    have hlt1 : L * M * (θ - τ) * Real.exp (L * (θ - τ)) < ρ / 2 := by
      have h2 := mul_lt_mul_of_pos_left hsup_lt
        (show 0 < L * (θ - τ) * Real.exp (L * (θ - τ)) + 1 by positivity)
      have hpos1 : 0 ≤ L * (θ - τ) * Real.exp (L * (θ - τ)) := by positivity
      have hlt_mul : L * (θ - τ) * Real.exp (L * (θ - τ)) * M ≤
          L * (θ - τ) * Real.exp (L * (θ - τ)) * δ :=
        mul_le_mul_of_nonneg_left hsup_lt.le hpos1
      have h_eq : L * M * (θ - τ) * Real.exp (L * (θ - τ)) =
          L * (θ - τ) * Real.exp (L * (θ - τ)) * M := by ring
      linarith [hδ_tube]
    obtain ⟨ε₁, hε₁, hε₁_lt⟩ := Metric.mem_nhdsWithin_iff.mp
      ((((hx.continuousOn.sub hx₀.continuousOn).norm s₁
        ⟨hτ.trans hs₁_ge, hs₁_le.trans hθ⟩).mono (Set.Icc_subset_Icc hτ hθ)).eventually
        (isOpen_Iio.mem_nhds (hbd_s₁.trans_lt (h1.trans_lt hlt1))))
    obtain ⟨u, huS, hu_lt⟩ := (csInf_lt_iff hSbdd hSne).mp (lt_add_of_pos_right s₁ hε₁)
    exact (hε₁_lt ⟨Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hSbdd huS))]
      linarith), huS.1⟩).not_gt huS.2
  intro s hs
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    sol_sub_gronwall_of_stay hτ hτθ hθ hf hp₀ hp hx₀ hx heqτ hρ hL hK₁_sub hK₁_D hK₁_L
      hδ_pos hδ_tube hsup_lt (Set.right_mem_Icc.mpr hτθ.le) hstay_all s hs

private lemma linearizationRemainder_eq_integral {p : ℝ → EuclideanSpace ℝ (Fin l)} {τ θ : ℝ}
    (hT : 0 < T) (hτ : 0 ≤ τ) (hτθ : τ < θ) (hθ : θ ≤ T) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hp : ContinuousOn p (Set.Icc 0 T))
    (hx₀ : ∃ x₀', IsCauchySolOn f D x₀ T p₀ x₀') (hx : ∃ x, IsCauchySolOn f D x₀ T p x)
    (heqτ : cauchySol f D x₀ T p τ = cauchySol f D x₀ T p₀ τ) :
    linearizationRemainder f D x₀ T p₀ p τ θ =
      (fundamentalMatrix f D x₀ T p₀ τ θ).toEuclideanLin
        (∫ s in τ..θ, ((fundamentalMatrix f D x₀ T p₀ τ s)⁻¹).toEuclideanLin
          (f (s, cauchySol f D x₀ T p s, p s) - f (s, cauchySol f D x₀ T p₀ s, p₀ s) -
            (amat f D x₀ T p₀ s).toEuclideanLin
              (cauchySol f D x₀ T p s - cauchySol f D x₀ T p₀ s) -
            (dmat f D x₀ T p₀ s).toEuclideanLin (p s - p₀ s))) := by
  let x₀Sol := cauchySol f D x₀ T p₀
  let xSol := cauchySol f D x₀ T p
  have hsol₀ := isCauchySolOn_cauchySol hx₀
  have hsol := isCauchySolOn_cauchySol hx
  let r := fun s ↦ f (s, xSol s, p s) - f (s, x₀Sol s, p₀ s) -
    (amat f D x₀ T p₀ s).toEuclideanLin (xSol s - x₀Sol s) -
    (dmat f D x₀ T p₀ s).toEuclideanLin (p s - p₀ s)
  let g := fun s ↦ ((fundamentalMatrix f D x₀ T p₀ τ s)⁻¹).toEuclideanLin (xSol s - x₀Sol s)
  have hsub_0T : Set.Icc τ θ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc hτ hθ
  have hg_cont : ContinuousOn g (Set.Icc τ θ) :=
    continuousOn_matrix_toEuclideanLin_apply (continuousOn_fundamentalMatrix_inv hT.le hf hp₀ hx₀)
      ((hsol.continuousOn.sub hsol₀.continuousOn).mono hsub_0T)
  have hg_deriv : ∀ s ∈ Set.Ioo τ θ, HasDerivAt g
      (((fundamentalMatrix f D x₀ T p₀ τ s)⁻¹).toEuclideanLin
          ((dmat f D x₀ T p₀ s).toEuclideanLin (p s - p₀ s)) +
        ((fundamentalMatrix f D x₀ T p₀ τ s)⁻¹).toEuclideanLin (r s)) s := fun s hs ↦ by
    have hs_Icc : s ∈ Set.Icc 0 T := hsub_0T (Set.Ioo_subset_Icc_self hs)
    have hx_deriv : HasDerivAt (fun u ↦ xSol u - x₀Sol u)
        (f (s, xSol s, p s) - f (s, x₀Sol s, p₀ s)) s :=
      ((hsol.hasDerivWithinAt s hs_Icc).sub (hsol₀.hasDerivWithinAt s hs_Icc)).hasDerivAt
        (Icc_mem_nhds (hτ.trans_lt hs.1) (hs.2.trans_le hθ))
    refine ((hasDerivAt_toEuclideanCLM_fundamentalMatrix_inv
      hT.le hf hp₀ hx₀ τ hs_Icc).clm_apply hx_deriv).congr_deriv ?_
    dsimp only [r, xSol, x₀Sol]
    simp only [map_neg, neg_apply, Matrix.toEuclideanCLM_apply, toEuclideanLin_mul_apply,
      map_sub]
    abel
  have hDq_cont : ContinuousOn (fun s ↦ ((fundamentalMatrix f D x₀ T p₀ τ s)⁻¹).toEuclideanLin
      ((dmat f D x₀ T p₀ s).toEuclideanLin (p s - p₀ s))) (Set.Icc τ θ) :=
    continuousOn_psiOp_integrand hτ hτθ.le hθ hf hp₀ hx₀ ((hp.sub hp₀).mono hsub_0T)
  have hr_cont : ContinuousOn r (Set.Icc τ θ) :=
    (((hf.continuousOn.comp
        ((continuousOn_id.prodMk (hsol.continuousOn.prodMk hp)).mono hsub_0T)
        fun s hs ↦ hsol.mem_domain s (hsub_0T hs)).sub
      (hf.continuousOn.comp
        ((continuousOn_id.prodMk (hsol₀.continuousOn.prodMk hp₀)).mono hsub_0T)
        fun s hs ↦ hsol₀.mem_domain s (hsub_0T hs))).sub
      (continuousOn_matrix_toEuclideanLin_apply ((continuousOn_amat hf hp₀ hx₀).mono hsub_0T)
        ((hsol.continuousOn.sub hsol₀.continuousOn).mono hsub_0T))).sub
      (continuousOn_matrix_toEuclideanLin_apply ((continuousOn_dmat hf hp₀ hx₀).mono hsub_0T)
        ((hp.sub hp₀).mono hsub_0T))
  have hint1 := hDq_cont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hτθ.le
  have hint2 := (continuousOn_matrix_toEuclideanLin_apply
    (continuousOn_fundamentalMatrix_inv (τ := τ) (S := Set.Icc τ θ) hT.le hf hp₀ hx₀)
    hr_cont).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hτθ.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτθ.le hg_cont hg_deriv
    (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2, show g τ = 0 from by simp [g, xSol, x₀Sol, heqτ],
    sub_zero] at hftc
  have happ := congrArg (fundamentalMatrix f D x₀ T p₀ τ θ).toEuclideanLin hftc
  have hleft : (fundamentalMatrix f D x₀ T p₀ τ θ).toEuclideanLin (g θ) = xSol θ - x₀Sol θ := by
    change (fundamentalMatrix f D x₀ T p₀ τ θ).toEuclideanLin
        (((fundamentalMatrix f D x₀ T p₀ τ θ)⁻¹).toEuclideanLin (xSol θ - x₀Sol θ)) =
      xSol θ - x₀Sol θ
    rw [← toEuclideanLin_mul_apply, fundamentalMatrix_inv_eq hT.le hf hp₀ hx₀ τ θ,
      fundamentalMatrix_mul_swap hT.le hf hp₀ hx₀ τ θ, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.toLin_one, LinearMap.id_apply]
  rw [map_add, hleft] at happ
  rw [linearizationRemainder_def, psiOp_def]
  exact sub_eq_iff_eq_add'.mpr happ.symm

private lemma mvt_remainder_point_bound {x₀Sol xSol : ℝ → EuclideanSpace ℝ (Fin n)}
    {p_par : ℝ → EuclideanSpace ℝ (Fin l)} {τ θ ρ η η₀ ε₁ C₁ M : ℝ}
    {K₁ : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))}
    (hf : IsRegularField f D) (hsol₀ : IsCauchySolOn f D x₀ T p₀ x₀Sol) (hτ : 0 ≤ τ)
    (hθ : θ ≤ T) (hρ : 0 < ρ) (hη : 0 < η) (hη_le_ρ : η ≤ ρ / 2) (hη_le_η₀ : η ≤ η₀)
    (hε₁ : 0 < ε₁) (hC₁ : 0 ≤ C₁) (hM_nn : 0 ≤ M) (hK₁_D : K₁ ⊆ D)
    (hK₁_sub : ∀ t ∈ Set.Icc 0 T, Metric.ball (t, x₀Sol t, p₀ t) ρ ⊆ K₁)
    (hη₀_unif : ∀ z₁ ∈ K₁, ∀ z₂ ∈ K₁, dist z₁ z₂ < η₀ →
      dist (fderiv ℝ (fun w ↦ f (z₁.1, w)) z₁.2)
        (fderiv ℝ (fun w ↦ f (z₂.1, w)) z₂.2) < ε₁)
    (hdx_bd : ∀ s ∈ Set.Icc τ θ, ‖xSol s - x₀Sol s‖ ≤ C₁ * M)
    (hdp_bd : ∀ s ∈ Set.Icc τ θ, ‖p_par s - p₀ s‖ ≤ M) (hM_lt : (C₁ + 1) * M < η)
    (hx₀_eq : x₀Sol = cauchySol f D x₀ T p₀) :
    ∀ s ∈ Set.Icc τ θ,
      ‖f (s, xSol s, p_par s) - f (s, x₀Sol s, p₀ s) -
          (amat f D x₀ T p₀ s).toEuclideanLin (xSol s - x₀Sol s) -
          (dmat f D x₀ T p₀ s).toEuclideanLin (p_par s - p₀ s)‖ ≤ ε₁ * ((C₁ + 1) * M) := by
  intro s hs
  have hs_0T : s ∈ Set.Icc 0 T := Set.Icc_subset_Icc hτ hθ hs
  have hw_bd : ‖(xSol s, p_par s) - (x₀Sol s, p₀ s)‖ ≤ (C₁ + 1) * M := by
    rw [Prod.norm_def]
    exact max_le ((hdx_bd s hs).trans (mul_le_mul_of_nonneg_right (by linarith) hM_nn))
      ((hdp_bd s hs).trans (le_mul_of_one_le_left hM_nn (by linarith)))
  have hmem_K1 : ∀ w ∈ Metric.ball (x₀Sol s, p₀ s) η, (s, w) ∈ K₁ := fun w hw ↦
    hK₁_sub s hs_0T (Metric.mem_ball.mpr (by
      rw [Prod.dist_eq, dist_self]
      exact max_lt hρ ((Metric.mem_ball.mp hw).trans_le (hη_le_ρ.trans (half_le_self hρ.le)))))
  have hmvt := (convex_ball (x₀Sol s, p₀ s) η).norm_image_sub_le_of_norm_fderiv_le'
    (f := fun w ↦ f (s, w)) (φ := fderiv ℝ (fun w ↦ f (s, w)) (x₀Sol s, p₀ s)) (C := ε₁)
    (fun w hw ↦ hf.differentiableAt_snd (hK₁_D (hmem_K1 w hw)))
    (fun w hw ↦ by
      have hdist : dist (s, w) (s, x₀Sol s, p₀ s) < η₀ := by
        rw [Prod.dist_eq, dist_self]
        exact max_lt (hη.trans_le hη_le_η₀) ((Metric.mem_ball.mp hw).trans_le hη_le_η₀)
      rw [← dist_eq_norm]
      exact (hη₀_unif (s, w) (hmem_K1 w hw) (s, x₀Sol s, p₀ s)
        (hK₁_sub s hs_0T (Metric.mem_ball_self hρ)) hdist).le)
    (Metric.mem_ball_self hη)
    (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hw_bd.trans_lt hM_lt))
  have hlin : fderiv ℝ (fun w ↦ f (s, w)) (x₀Sol s, p₀ s)
        ((xSol s, p_par s) - (x₀Sol s, p₀ s)) =
      (amat f D x₀ T p₀ s).toEuclideanLin (xSol s - x₀Sol s) +
      (dmat f D x₀ T p₀ s).toEuclideanLin (p_par s - p₀ s) := by
    have hz_mem : (s, x₀Sol s, p₀ s) ∈ D := hsol₀.mem_domain s hs_0T
    have hdecomp : (xSol s, p_par s) - (x₀Sol s, p₀ s) =
        ContinuousLinearMap.inl ℝ _ _ (xSol s - x₀Sol s) +
        ContinuousLinearMap.inr ℝ _ _ (p_par s - p₀ s) := by ext <;> simp
    rw [hdecomp, map_add, amat_def, dmat_def, ← hx₀_eq, toEuclideanLin_dfdxMatrix,
      toEuclideanLin_dfdpMatrix, hf.fderiv_state_eq hz_mem, hf.fderiv_param_eq hz_mem]
    simp
  have hgoal := hmvt.trans (mul_le_mul_of_nonneg_left hw_bd hε₁.le)
  rw [hlin] at hgoal
  simpa only [sub_add_eq_sub_sub] using hgoal

/-- **Linearization remainder theorem**: for a regular ODE vector field `f` on `D`, reference
continuous parameter `p₀` with Cauchy trajectory on `[0, T]`, and $0 \le \tau < \theta \le T$,
$G_{\tau,\theta}(p - p_0) = (x(\theta,\{p\}) - x(\theta,\{p_0\})) -
Y_\tau(\theta)\Psi_{\tau,\theta}(p - p_0)$ satisfies
$\|G_{\tau,\theta}(p - p_0)\| \le \varepsilon \|p - p_0\|_{\tau,\theta}$ whenever
$x(\tau, \{p\}) = x(\tau, \{p_0\})$ and $\|p - p_0\|_{\tau,\theta} < \delta$. -/
theorem linearizationRemainder_o_supNormOn {τ θ : ℝ} (hT : 0 < T) (hτ : 0 ≤ τ) (hτθ : τ < θ)
    (hθ : θ ≤ T) (hf : IsRegularField f D) (hp₀ : ContinuousOn p₀ (Set.Icc 0 T))
    (hp₀_sol : ∃ x₀', IsCauchySolOn f D x₀ T p₀ x₀') : ∀ ε > 0, ∃ δ > 0,
      ∀ p : ℝ → EuclideanSpace ℝ (Fin l), ContinuousOn p (Set.Icc 0 T) →
      (∃ x, IsCauchySolOn f D x₀ T p x) → cauchySol f D x₀ T p τ = cauchySol f D x₀ T p₀ τ →
      supNormOn τ θ (fun s ↦ p s - p₀ s) < δ →
      ‖linearizationRemainder f D x₀ T p₀ p τ θ‖ ≤ ε * supNormOn τ θ (fun s ↦ p s - p₀ s) := by
  let x₀Sol := cauchySol f D x₀ T p₀
  have hsol₀ := isCauchySolOn_cauchySol hp₀_sol
  obtain ⟨ρ, hρ, L, hL, K₁, hK₁_comp, hK₁_D, hK₁_sub, hK₁_L⟩ :=
    exists_tube_uniform_bound_of_isRegularField hT.le hf
      (continuousOn_id.prodMk (hsol₀.continuousOn.prodMk hp₀) :
        ContinuousOn (fun t ↦ (t, x₀Sol t, p₀ t)) (Set.Icc 0 T)) hsol₀.mem_domain
  have hDf_unif :=
    hK₁_comp.uniformContinuousOn_of_continuous (hf.continuousOn_fderiv_snd.mono hK₁_D)
  let C₁ := L * (θ - τ) * Real.exp (L * (θ - τ))
  have hC₁ : 0 ≤ C₁ := by positivity
  let M_Y := ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (fundamentalMatrix f D x₀ T p₀ τ θ)‖
  obtain ⟨M_inv₀, hM_inv₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((Matrix.continuous_toEuclideanCLM.comp_continuousOn
      (continuousOn_fundamentalMatrix_inv hT.le hf hp₀ hp₀_sol)).norm :
      ContinuousOn (fun s ↦ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        ((fundamentalMatrix f D x₀ T p₀ τ s)⁻¹)‖) (Set.Icc τ θ))
  let M_inv := max M_inv₀ 0 + 1
  have hM_inv_pos : 0 < M_inv := by positivity
  have hM_inv : ∀ s ∈ Set.Icc τ θ, ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      ((fundamentalMatrix f D x₀ T p₀ τ s)⁻¹)‖ ≤ M_inv := fun s hs ↦ by
    have h1 := hM_inv₀ s hs
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  intro ε hε
  let K_tot := (M_Y + 1) * M_inv * (θ - τ) * (C₁ + 1)
  have hK_tot_pos : 0 < K_tot := by positivity
  let ε₁ := ε / K_tot
  obtain ⟨η₀, hη₀, hη₀_unif⟩ :=
    Metric.uniformContinuousOn_iff.mp hDf_unif ε₁ (div_pos hε hK_tot_pos)
  let η := min (ρ / 2) η₀
  have hη : 0 < η := lt_min (half_pos hρ) hη₀
  let δ := min (ρ / (4 * (C₁ + 1))) (η / (2 * (C₁ + 1)))
  refine ⟨δ, lt_min (by positivity) (by positivity), fun p hp hp_sol heqτ hsup_lt ↦ ?_⟩
  have hδ_tube : (C₁ + 1) * δ < ρ / 2 := by
    calc (C₁ + 1) * δ ≤ (C₁ + 1) * (ρ / (4 * (C₁ + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = ρ / 4 := by field_simp
      _ < ρ / 2 := by linarith
  have hdx_bd := sol_sub_bound_of_supNormOn hτ hτθ hθ hf hp₀ hp hsol₀
    (isCauchySolOn_cauchySol hp_sol) heqτ hρ hL hK₁_sub hK₁_D hK₁_L
    (lt_min (by positivity) (by positivity)) hδ_tube hsup_lt
  have hM_lt : (C₁ + 1) * supNormOn τ θ (fun s ↦ p s - p₀ s) < η := by
    calc (C₁ + 1) * supNormOn τ θ (fun s ↦ p s - p₀ s) < (C₁ + 1) * δ :=
          mul_lt_mul_of_pos_left hsup_lt (by positivity)
      _ ≤ (C₁ + 1) * (η / (2 * (C₁ + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = η / 2 := by field_simp
      _ < η := half_lt_self hη
  have hr_bd := mvt_remainder_point_bound hf hsol₀ hτ hθ hρ hη (min_le_left _ _)
    (min_le_right _ _) (div_pos hε hK_tot_pos) hC₁ (supNormOn_nonneg hτθ.le _) hK₁_D hK₁_sub
    hη₀_unif hdx_bd (fun s hs ↦ norm_le_supNormOn hs ((hp.sub hp₀).mono
      (Set.Icc_subset_Icc hτ hθ))) hM_lt rfl
  rw [linearizationRemainder_eq_integral hT hτ hτθ hθ hf hp₀ hp hp₀_sol hp_sol heqτ]
  set r := fun s ↦ f (s, cauchySol f D x₀ T p s, p s) - f (s, x₀Sol s, p₀ s) -
    (amat f D x₀ T p₀ s).toEuclideanLin (cauchySol f D x₀ T p s - x₀Sol s) -
    (dmat f D x₀ T p₀ s).toEuclideanLin (p s - p₀ s)
  have hY_norm : ∀ v : EuclideanSpace ℝ (Fin n),
      ‖(fundamentalMatrix f D x₀ T p₀ τ θ).toEuclideanLin v‖ ≤ (M_Y + 1) * ‖v‖ := fun v ↦ by
    have h1 := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (fundamentalMatrix f D x₀ T p₀ τ θ)).le_opNorm v
    rw [Matrix.toEuclideanCLM_apply] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hint_norm : ‖∫ s in τ..θ, ((fundamentalMatrix f D x₀ T p₀ τ s)⁻¹).toEuclideanLin (r s)‖ ≤
      M_inv * (ε₁ * ((C₁ + 1) * supNormOn τ θ (fun s ↦ p s - p₀ s))) * (θ - τ) := by
    have hconst_bd : ∀ s ∈ Set.Ioc τ θ,
        ‖((fundamentalMatrix f D x₀ T p₀ τ s)⁻¹).toEuclideanLin (r s)‖ ≤
          M_inv * (ε₁ * ((C₁ + 1) * supNormOn τ θ (fun s ↦ p s - p₀ s))) := fun s hs ↦ by
      have h1 := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        ((fundamentalMatrix f D x₀ T p₀ τ s)⁻¹)).le_opNorm (r s)
      rw [Matrix.toEuclideanCLM_apply] at h1
      exact h1.trans (mul_le_mul (hM_inv s (Set.Ioc_subset_Icc_self hs))
        (hr_bd s (Set.Ioc_subset_Icc_self hs)) (norm_nonneg _) hM_inv_pos.le)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := τ) (b := θ)
      (fun s hs ↦ hconst_bd s (by rwa [Set.uIoc_of_le hτθ.le] at hs))
    rwa [abs_of_nonneg (sub_nonneg.mpr hτθ.le)] at hle
  calc ‖(fundamentalMatrix f D x₀ T p₀ τ θ).toEuclideanLin
          (∫ s in τ..θ, ((fundamentalMatrix f D x₀ T p₀ τ s)⁻¹).toEuclideanLin (r s))‖
      ≤ (M_Y + 1) * ‖∫ s in τ..θ,
          ((fundamentalMatrix f D x₀ T p₀ τ s)⁻¹).toEuclideanLin (r s)‖ := hY_norm _
    _ ≤ (M_Y + 1) * (M_inv * (ε₁ * ((C₁ + 1) * supNormOn τ θ (fun s ↦ p s - p₀ s))) *
          (θ - τ)) := mul_le_mul_of_nonneg_left hint_norm (by positivity)
    _ = (K_tot * ε₁) * supNormOn τ θ (fun s ↦ p s - p₀ s) := by
        simp only [K_tot]
        ring
    _ = ε * supNormOn τ θ (fun s ↦ p s - p₀ s) := by
        simp only [ε₁]
        exact congrArg (· * _) (mul_div_cancel₀ _ hK_tot_pos.ne')

end LinearizationRemainderAPI

/-! ## Global Cauchy Solvability Under Uniformly Small Parameter Perturbations -/

section PerturbedCauchyExistence

variable {n l : ℕ}
  {f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
  {D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))}
  {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {p₀ : ℝ → EuclideanSpace ℝ (Fin l)}

private lemma integral_exp_bound {L C t : ℝ} (hC : 0 ≤ C) :
    ∫ s in (0 : ℝ)..t, L * Real.exp (2 * L * s) * C ≤ (C / 2) * Real.exp (2 * L * t) := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ (C / 2) * Real.exp (2 * L * u))
        (L * Real.exp (2 * L * s) * C) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ 2 * L * u) (2 * L) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * L)
    exact ((h1.exp).const_mul (C / 2)).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun s : ℝ ↦ L * Real.exp (2 * L * s) * C)
      MeasureTheory.volume 0 t :=
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      continuous_const).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hexp0 : (C / 2) * Real.exp (2 * L * 0) = C / 2 := by simp
  linarith

/-- **Perturbed global Cauchy solvability on `[0, T]`**: if `f` is a regular vector field on `D`
and `p₀` is continuous on `[0, T]` with a Cauchy solution on `[0, T]`, then there exists `δ > 0`
such that every parameter `p` continuous on `[0, T]` with `supNormOn 0 T (p - p₀) ≤ δ` admits a
global Cauchy solution on `[0, T]` remaining inside `D`. -/
theorem exists_isCauchySolOn_of_supNormOn_sub_le (hT : 0 < T) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hp₀_sol : ∃ x₀', IsCauchySolOn f D x₀ T p₀ x₀') :
    ∃ δ > 0, ∀ p : ℝ → EuclideanSpace ℝ (Fin l),
      ContinuousOn p (Set.Icc 0 T) → supNormOn 0 T (fun s ↦ p s - p₀ s) ≤ δ →
      ∃ x, IsCauchySolOn f D x₀ T p x := by
  let I := Set.Icc (0 : ℝ) T
  let x₀Sol := cauchySol f D x₀ T p₀
  have hsol₀ := isCauchySolOn_cauchySol hp₀_sol
  obtain ⟨ρ, hρ, L₀, hL₀, K₁, _, hK₁_D, hK₁_sub, hK₁_L⟩ :=
    exists_tube_uniform_bound_of_isRegularField hT.le hf
      (continuousOn_id.prodMk (hsol₀.continuousOn.prodMk hp₀) :
        ContinuousOn (fun t ↦ (t, x₀Sol t, p₀ t)) I) hsol₀.mem_domain
  let L : ℝ := L₀ + 1
  have hL : 0 < L := by linarith
  let r₀ : ℝ := (ρ / 2) * Real.exp (-2 * L * T)
  have hr₀ : 0 < r₀ := by positivity
  let δ : ℝ := min (ρ / 2) (r₀ / (2 * L * T))
  have hδ : 0 < δ := lt_min (half_pos hρ) (by positivity)
  refine ⟨δ, hδ, fun p hp hp_sub ↦ ?_⟩
  have hp_diff_cont : ContinuousOn (fun s ↦ p s - p₀ s) I := hp.sub hp₀
  have hp_pt : ∀ s ∈ I, ‖p s - p₀ s‖ ≤ δ := fun s hs ↦
    (norm_le_supNormOn hs hp_diff_cont).trans hp_sub
  let clamp : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun v ↦ ((ρ / 2) / max (ρ / 2) ‖v‖) • v
  have hclamp_cont : Continuous clamp :=
    (continuous_const.div (continuous_const.max continuous_norm) fun v ↦
      (lt_of_lt_of_le (half_pos hρ) (le_max_left _ _)).ne').smul continuous_id
  have hclamp_norm : ∀ v, ‖clamp v‖ ≤ ρ / 2 := fun v ↦ by
    dsimp only [clamp]
    rcases le_total (ρ / 2) ‖v‖ with hv | hv
    · have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le (half_pos hρ) hv
      rw [max_eq_right hv, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hv_pos.ne']
    · rw [max_eq_left hv, div_self (half_pos hρ).ne', one_smul]; exact hv
  have hclamp_eq : ∀ {v}, ‖v‖ ≤ ρ / 2 → clamp v = v := fun {v} hv ↦ by
    dsimp only [clamp]; rw [max_eq_left hv, div_self (half_pos hρ).ne', one_smul]
  let projI : ℝ → I := fun s ↦
    ⟨max 0 (min T s), ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩⟩
  have hprojI_cont : Continuous projI :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hprojI_eq : ∀ {s : ℝ} (hs : s ∈ I), projI s = ⟨s, hs⟩ := fun {s} hs ↦
    Subtype.ext (by dsimp only [projI]; rw [min_eq_right hs.2, max_eq_right hs.1])
  have hmem_ball : ∀ (s : ℝ) (hs : s ∈ I) (y : EuclideanSpace ℝ (Fin n)), ‖y‖ ≤ ρ / 2 →
      (x₀Sol s + y, p s) ∈ Metric.ball (x₀Sol s, p₀ s) ρ := fun s hs y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def]
    refine max_lt ?_ (((hp_pt s hs).trans (min_le_left _ _)).trans_lt (half_lt_self hρ))
    simpa using hy.trans_lt (half_lt_self hρ)
  have hzw : ∀ {s : ℝ} {w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l)},
      w ∈ Metric.ball (x₀Sol s, p₀ s) ρ → (s, w) ∈ Metric.ball (s, x₀Sol s, p₀ s) ρ :=
    fun {s w} hw ↦ Metric.mem_ball.mpr (by
      rw [Prod.dist_eq, dist_self]; exact max_lt hρ (Metric.mem_ball.mp hw))
  have hlip_pt : ∀ (s : ℝ) (hs : s ∈ I)
      {w₁ w₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l)},
      w₁ ∈ Metric.ball (x₀Sol s, p₀ s) ρ → w₂ ∈ Metric.ball (x₀Sol s, p₀ s) ρ →
      ‖f (s, w₁) - f (s, w₂)‖ ≤ L * ‖w₁ - w₂‖ := fun s hs {w₁ w₂} hw₁ hw₂ ↦
    (convex_ball (x₀Sol s, p₀ s) ρ).norm_image_sub_le_of_norm_fderiv_le
      (f := fun w ↦ f (s, w)) (C := L)
      (fun w hw ↦ hf.differentiableAt_snd (hK₁_D (hK₁_sub s hs (hzw hw))))
      (fun w hw ↦ (hK₁_L (s, w) (hK₁_sub s hs (hzw hw))).trans (by linarith)) hw₂ hw₁
  let g : C(I, EuclideanSpace ℝ (Fin n)) → ℝ → EuclideanSpace ℝ (Fin n) := fun z s ↦
    let u := projI s
    f (u.1, x₀Sol u.1 + clamp (Real.exp (2 * L * u.1) • z u), p u.1) -
      f (u.1, x₀Sol u.1, p₀ u.1)
  have hg_cont : ∀ z, Continuous (g z) := fun z ↦ by
    have hc1 : Continuous (fun u : I ↦ (u.1, x₀Sol u.1 +
        clamp (Real.exp (2 * L * u.1) • z u), p u.1)) :=
      continuous_subtype_val.prodMk
        (((hsol₀.continuousOn.comp_continuous continuous_subtype_val fun u ↦ u.2).add
          (hclamp_cont.comp ((Real.continuous_exp.comp
            (continuous_const.mul continuous_subtype_val)).smul z.continuous))).prodMk
          (hp.comp_continuous continuous_subtype_val fun u ↦ u.2))
    have hc2 : Continuous (fun u : I ↦ (u.1, x₀Sol u.1, p₀ u.1)) :=
      continuous_subtype_val.prodMk
        ((hsol₀.continuousOn.comp_continuous continuous_subtype_val fun u ↦ u.2).prodMk
          (hp₀.comp_continuous continuous_subtype_val fun u ↦ u.2))
    have h1 : Continuous (fun u : I ↦
        f (u.1, x₀Sol u.1 + clamp (Real.exp (2 * L * u.1) • z u), p u.1)) :=
      hf.continuousOn.comp_continuous hc1 fun u ↦
        hK₁_D (hK₁_sub u.1 u.2 (hzw (hmem_ball u.1 u.2 _ (hclamp_norm _))))
    have h2 : Continuous (fun u : I ↦ f (u.1, x₀Sol u.1, p₀ u.1)) :=
      hf.continuousOn.comp_continuous hc2 fun u ↦ hsol₀.mem_domain u.1 u.2
    exact (h1.sub h2).comp hprojI_cont
  let Φ : C(I, EuclideanSpace ℝ (Fin n)) → C(I, EuclideanSpace ℝ (Fin n)) := fun z ↦
    ⟨fun t ↦ Real.exp (-2 * L * t.1) • ∫ s in (0 : ℝ)..t.1, g z s,
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
        ((continuous_iff_continuousAt.mpr fun u ↦
          (intervalIntegral.integral_hasDerivAt_right ((hg_cont z).intervalIntegrable 0 u)
            ((hg_cont z).stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 u))
            (hg_cont z).continuousAt).continuousAt).comp continuous_subtype_val)⟩
  let S : Set C(I, EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 r₀
  have hS_unclamp : ∀ {z}, z ∈ S → ∀ (s : ℝ) (hs : s ∈ I),
      clamp (Real.exp (2 * L * s) • z ⟨s, hs⟩) = Real.exp (2 * L * s) • z ⟨s, hs⟩ ∧
      ‖Real.exp (2 * L * s) • z ⟨s, hs⟩‖ ≤ ρ / 2 := fun {z} hz s hs ↦ by
    have hzn : ‖z ⟨s, hs⟩‖ ≤ r₀ :=
      (ContinuousMap.norm_coe_le_norm z ⟨s, hs⟩).trans (by simpa [S] using hz)
    have hle : ‖Real.exp (2 * L * s) • z ⟨s, hs⟩‖ ≤ ρ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (2 * L * s) * ‖z ⟨s, hs⟩‖
          ≤ Real.exp (2 * L * T) * r₀ := mul_le_mul
            (Real.exp_le_exp.mpr (by nlinarith [hs.2])) hzn (norm_nonneg _) (Real.exp_pos _).le
        _ = (ρ / 2) * (Real.exp (2 * L * T) * Real.exp (-2 * L * T)) := by dsimp [r₀]; ring
        _ = ρ / 2 := by rw [← Real.exp_add]; simp
    exact ⟨hclamp_eq hle, hle⟩
  have hmaps : Set.MapsTo Φ S S := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (ContinuousMap.norm_le _ hr₀.le).mpr fun t ↦ ?_
    change ‖Real.exp (-2 * L * t.1) • ∫ s in (0 : ℝ)..t.1, g z s‖ ≤ r₀
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hbd : ∀ s ∈ Set.Ioc (0 : ℝ) t.1,
        ‖g z s‖ ≤ L * Real.exp (2 * L * s) * r₀ + L * δ := fun s hs ↦ by
      have hsI : s ∈ I := ⟨hs.1.le, hs.2.trans t.2.2⟩
      obtain ⟨hunc, hyn⟩ := hS_unclamp hz s hsI
      have hzn : ‖z ⟨s, hsI⟩‖ ≤ r₀ :=
        (ContinuousMap.norm_coe_le_norm z ⟨s, hsI⟩).trans (by simpa [S] using hz)
      dsimp only [g]; rw [hprojI_eq hsI, hunc]
      calc ‖f (s, x₀Sol s + Real.exp (2 * L * s) • z ⟨s, hsI⟩, p s) - f (s, x₀Sol s, p₀ s)‖
          ≤ L * ‖(x₀Sol s + Real.exp (2 * L * s) • z ⟨s, hsI⟩, p s) - (x₀Sol s, p₀ s)‖ :=
            hlip_pt s hsI (hmem_ball s hsI _ hyn) (Metric.mem_ball_self hρ)
        _ ≤ L * (‖Real.exp (2 * L * s) • z ⟨s, hsI⟩‖ + ‖p s - p₀ s‖) := by
            refine mul_le_mul_of_nonneg_left ?_ hL.le
            rw [Prod.norm_def]; simp only [Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left]
            exact max_le (le_add_of_nonneg_right (norm_nonneg _))
              (le_add_of_nonneg_left (norm_nonneg _))
        _ ≤ L * (Real.exp (2 * L * s) * r₀ + δ) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ (hp_pt s hsI)) hL.le
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact mul_le_mul_of_nonneg_left hzn (Real.exp_pos _).le
        _ = L * Real.exp (2 * L * s) * r₀ + L * δ := by ring
    have hint_exp : IntervalIntegrable (fun s : ℝ ↦ L * Real.exp (2 * L * s) * r₀)
        MeasureTheory.volume 0 t.1 :=
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
        continuous_const).intervalIntegrable 0 t.1
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le t.2.1
      (Filter.Eventually.of_forall fun s hs ↦ hbd s hs)
      (hint_exp.add (continuous_const.intervalIntegrable 0 t.1))
    rw [intervalIntegral.integral_add hint_exp (continuous_const.intervalIntegrable 0 t.1),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
    have hexp_le1 : Real.exp (-2 * L * t.1) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [t.2.1])
    have hδ_prod : t.1 * (L * δ) ≤ r₀ / 2 := by
      have h1 : δ ≤ r₀ / (2 * L * T) := min_le_right _ _
      have h2 : t.1 * (L * δ) ≤ T * (L * (r₀ / (2 * L * T))) :=
        mul_le_mul t.2.2 (mul_le_mul_of_nonneg_left h1 hL.le) (by positivity) hT.le
      have hne : 2 * L * T ≠ 0 := by positivity
      calc t.1 * (L * δ) ≤ T * (L * (r₀ / (2 * L * T))) := h2
        _ = (r₀ / 2) * ((2 * L * T) / (2 * L * T)) := by ring
        _ = r₀ / 2 := by rw [div_self hne, mul_one]
    calc Real.exp (-2 * L * t.1) * ‖∫ s in (0 : ℝ)..t.1, g z s‖
        ≤ Real.exp (-2 * L * t.1) *
            ((r₀ / 2) * Real.exp (2 * L * t.1) + t.1 * (L * δ)) :=
          mul_le_mul_of_nonneg_left
            (hint_le.trans (add_le_add (integral_exp_bound hr₀.le) le_rfl))
            (Real.exp_pos _).le
      _ = (r₀ / 2) * (Real.exp (-2 * L * t.1) * Real.exp (2 * L * t.1)) +
            Real.exp (-2 * L * t.1) * (t.1 * (L * δ)) := by ring
      _ ≤ (r₀ / 2) * 1 + 1 * (r₀ / 2) := by
          have hmul := mul_le_mul hexp_le1 hδ_prod (mul_nonneg t.2.1 (by positivity)) zero_le_one
          rw [← Real.exp_add]; simp only [neg_mul, neg_add_cancel, Real.exp_zero]
          exact add_le_add le_rfl (by simpa only [neg_mul] using hmul)
      _ = r₀ := by ring
  have hcontr : ContractingWith ⟨1 / 2, by norm_num⟩ (hmaps.restrict Φ S S) := by
    refine ⟨Subtype.mk_lt_mk.mpr (by norm_num), lipschitzWith_iff_dist_le_mul.mpr fun z₁ z₂ ↦ ?_⟩
    change dist (Φ z₁.1) (Φ z₂.1) ≤ (1 / 2 : ℝ) * dist z₁.1 z₂.1
    refine (ContinuousMap.dist_le (by positivity)).mpr fun t ↦ ?_
    rw [dist_eq_norm]
    change ‖Real.exp (-2 * L * t.1) • (∫ s in (0 : ℝ)..t.1, g z₁.1 s) -
      Real.exp (-2 * L * t.1) • (∫ s in (0 : ℝ)..t.1, g z₂.1 s)‖ ≤ (1 / 2 : ℝ) * dist z₁.1 z₂.1
    rw [← smul_sub, ← intervalIntegral.integral_sub ((hg_cont z₁.1).intervalIntegrable 0 t.1)
      ((hg_cont z₂.1).intervalIntegrable 0 t.1), norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hbd : ∀ s ∈ Set.Ioc (0 : ℝ) t.1,
        ‖g z₁.1 s - g z₂.1 s‖ ≤ L * Real.exp (2 * L * s) * dist z₁.1 z₂.1 := fun s hs ↦ by
      have hsI : s ∈ I := ⟨hs.1.le, hs.2.trans t.2.2⟩
      obtain ⟨hunc₁, hyn₁⟩ := hS_unclamp z₁.2 s hsI
      obtain ⟨hunc₂, hyn₂⟩ := hS_unclamp z₂.2 s hsI
      dsimp only [g]; rw [hprojI_eq hsI, hunc₁, hunc₂, sub_sub_sub_cancel_right]
      calc ‖f (s, x₀Sol s + Real.exp (2 * L * s) • z₁.1 ⟨s, hsI⟩, p s) -
              f (s, x₀Sol s + Real.exp (2 * L * s) • z₂.1 ⟨s, hsI⟩, p s)‖
          ≤ L * ‖(x₀Sol s + Real.exp (2 * L * s) • z₁.1 ⟨s, hsI⟩, p s) -
              (x₀Sol s + Real.exp (2 * L * s) • z₂.1 ⟨s, hsI⟩, p s)‖ :=
            hlip_pt s hsI (hmem_ball s hsI _ hyn₁) (hmem_ball s hsI _ hyn₂)
        _ = L * (Real.exp (2 * L * s) * ‖z₁.1 ⟨s, hsI⟩ - z₂.1 ⟨s, hsI⟩‖) := by
            congr 1; rw [Prod.norm_def]
            simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
              add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
              Real.norm_of_nonneg (Real.exp_pos _).le]
            exact max_eq_left (by positivity)
        _ ≤ L * Real.exp (2 * L * s) * dist z₁.1 z₂.1 := by
            rw [← dist_eq_norm, ← mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (ContinuousMap.dist_apply_le_dist (⟨s, hsI⟩ : I)) (by positivity)
    have hint_lip : IntervalIntegrable (fun s : ℝ ↦ L * Real.exp (2 * L * s) * dist z₁.1 z₂.1)
        MeasureTheory.volume 0 t.1 :=
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
        continuous_const).intervalIntegrable 0 t.1
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le t.2.1
      (Filter.Eventually.of_forall fun s hs ↦ hbd s hs) hint_lip
    calc Real.exp (-2 * L * t.1) * ‖∫ s in (0 : ℝ)..t.1, (g z₁.1 s - g z₂.1 s)‖
        ≤ Real.exp (-2 * L * t.1) * ((dist z₁.1 z₂.1 / 2) * Real.exp (2 * L * t.1)) :=
          mul_le_mul_of_nonneg_left
            (hint_le.trans (integral_exp_bound dist_nonneg)) (Real.exp_pos _).le
      _ = (1 / 2 : ℝ) * dist z₁.1 z₂.1 * (Real.exp (-2 * L * t.1) * Real.exp (2 * L * t.1)) := by
          ring
      _ = (1 / 2 : ℝ) * dist z₁.1 z₂.1 := by
          rw [← Real.exp_add]; simp
  obtain ⟨z, hzS, hfix, -, -⟩ := hcontr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    hmaps (Metric.mem_closedBall_self hr₀.le) (edist_ne_top _ _)
  let x : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₀Sol t + ∫ s in (0 : ℝ)..t, g z s
  have hx_eq_I : ∀ (t : ℝ) (ht : t ∈ I),
      x t = x₀Sol t + Real.exp (2 * L * t) • z ⟨t, ht⟩ := fun t ht ↦ by
    have hz_pt : z ⟨t, ht⟩ = Φ z ⟨t, ht⟩ := congrArg (fun w : C(I, _) ↦ w ⟨t, ht⟩) hfix.symm
    dsimp only [Φ, ContinuousMap.coe_mk, x] at hz_pt ⊢
    rw [hz_pt, smul_smul, ← Real.exp_add]
    simp
  refine ⟨x, ?_⟩
  rw [isCauchySolOn_iff]
  refine ⟨by simp [x, x₀Sol, hp₀_sol], fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hx_eq_I t ht]
    exact hK₁_D (hK₁_sub t ht (hzw (hmem_ball t ht _ (hS_unclamp hzS t ht).2)))
  · have hftc : HasDerivWithinAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, g z s) (g z t) I t :=
      (intervalIntegral.integral_hasDerivAt_right ((hg_cont z).intervalIntegrable 0 t)
        ((hg_cont z).stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 t))
        (hg_cont z).continuousAt).hasDerivWithinAt
    have hgt : g z t = f (t, x t, p t) - f (t, x₀Sol t, p₀ t) := by
      dsimp only [g]; rw [hprojI_eq ht, (hS_unclamp hzS t ht).1, ← hx_eq_I t ht]
    exact ((hsol₀.hasDerivWithinAt t ht).add hftc).congr_deriv (by rw [hgt]; abel)

end PerturbedCauchyExistence

end Papers.arxiv_2512_22053
