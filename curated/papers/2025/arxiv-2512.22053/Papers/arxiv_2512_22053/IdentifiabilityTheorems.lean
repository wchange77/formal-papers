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

import Papers.arxiv_2512_22053.LinearizationRemainder
import Papers.arxiv_2512_22053.WeightedCoercivity

/-!
# Local Parametric Identifiability Theorems and Singular Nonlinear Benchmarks

This module proves the main local parametric identifiability theorems for the parameter-dependent
ordinary differential equation system
$$\dot{x}(t) = f(t, x(t), p(t)), \qquad t \in [0, T], \quad x(0) = x_0,$$
together with concrete nonlinear ODE benchmarks exhibiting interior determinant singularities,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Square-dimension local identifiability (`l = n`, arbitrary finite zero multiplicity)**:
   `Papers.arxiv_2512_22053.eqOn_subinterval_of_inKInterval`,
   `Papers.arxiv_2512_22053.eqOn_of_mem_classPK_of_obs_eq`,
   `Papers.arxiv_2512_22053.isLocallyIdentifiable_classPK_sdiff_zero`, and
   `Papers.arxiv_2512_22053.isLocallyIdentifiable_classPK`.
2. **Rectangular-dimension local identifiability (`l ≤ n`, second-order Gram determinant zeros)**:
   `Papers.arxiv_2512_22053.eqOn_subinterval_of_inHInterval`,
   `Papers.arxiv_2512_22053.eqOn_of_mem_classPH_of_obs_eq`,
   `Papers.arxiv_2512_22053.isLocallyIdentifiable_classPH_sdiff_zero`, and
   `Papers.arxiv_2512_22053.isLocallyIdentifiable_classPH`.
3. **Intended-domain nonlinear singular benchmarks**:
   * `Papers.arxiv_2512_22053.benchmarkFieldK` (`n = l = 2`, `T = 2`): nonlinear ODE with an
     interior multiplicity-2 zero at `t = 1` belonging to `InClassK` while failing `InClassH`
     (demonstrating $\mathcal{H}(p_0) \subsetneq \mathcal{K}(p_0)$), with partition `{0, 1, 2}`,
     explicit nontrivial perturbations `Papers.arxiv_2512_22053.benchmarkParamK` in `classPK`,
     and local identifiability via `isLocallyIdentifiable_classPK`.
   * `Papers.arxiv_2512_22053.benchmarkFieldH` (`l = 1 < n = 2`, `T = 2`): strictly rectangular
     nonlinear ODE with an interior second-order Gram determinant zero at `t = 1` belonging to
     `InClassH`, with partition `{0, 1, 2}`, explicit nontrivial constant perturbations
     `Papers.arxiv_2512_22053.benchmarkParamH` in `classPH`, and local identifiability via
     `isLocallyIdentifiable_classPH`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2512_22053`:

* `eqOn_subinterval_of_inKInterval`, `eqOn_of_mem_classPK_of_obs_eq`,
  `isLocallyIdentifiable_classPK_sdiff_zero`, `isLocallyIdentifiable_classPK`.
* `eqOn_subinterval_of_inHInterval`, `eqOn_of_mem_classPH_of_obs_eq`,
  `isLocallyIdentifiable_classPH_sdiff_zero`, `isLocallyIdentifiable_classPH`.
* `benchmarkFieldK`, `isRegularField_benchmarkFieldK`, `contDiffOn_dfdpMatrix_benchmarkFieldK`,
  `inClassK_benchmarkFieldK`, `not_inClassH_benchmarkFieldK`, `thetaKCount_benchmarkFieldK`,
  `thetaK_benchmarkFieldK`, `benchmarkParamK`, `mem_classPK_benchmarkParamK`,
  `supNormOn_benchmarkParamK`, `benchmarkParamK_ne_zero`, `isLocallyIdentifiable_benchmarkFieldK`.
* `benchmarkFieldH`, `isRegularField_benchmarkFieldH`, `contDiffOn_dfdpMatrix_benchmarkFieldH`,
  `inClassH_benchmarkFieldH`, `thetaHCount_benchmarkFieldH`, `thetaH_benchmarkFieldH`,
  `benchmarkParamH`, `mem_classPH_benchmarkParamH`, `supNormOn_benchmarkParamH`,
  `benchmarkParamH_ne_zero`, `isLocallyIdentifiable_benchmarkFieldH`.

## Source correspondence

* `main.tex` (`arXiv:2512.22053v1`, V. S. Shalgin):
  * Lines 333–339 and 496–557:
    `eqOn_subinterval_of_inKInterval`, `eqOn_of_mem_classPK_of_obs_eq`,
    `isLocallyIdentifiable_classPK_sdiff_zero`, `isLocallyIdentifiable_classPK`.
  * Lines 631–637 and 887:
    `eqOn_subinterval_of_inHInterval`, `eqOn_of_mem_classPH_of_obs_eq`,
    `isLocallyIdentifiable_classPH_sdiff_zero`, `isLocallyIdentifiable_classPH`.

## Formalization Notes

* Subinterval constants $(\alpha_k, \beta_k, \gamma_k, \kappa_k)$ in `classPK` and `classPH`
  (`main.tex` lines 226–253, 333–339, 597–624, and 631–637): following the perturbation stability
  calculation (`main.tex` line 288) and the uniform subinterval threshold $\delta_k$ in the main
  identifiability proof (`main.tex` lines 528–554), `classPK` and `classPH` are indexed by fixed
  subinterval constants rather than quantifying them existentially per parameter $p$; see
  `README.md#formalization-notes` and `Papers/arxiv_2512_22053/QuantifierCounterexamples.lean`.
-/

public section

open Filter Set Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2512_22053

/-! ## Shared Partition Covering and Variational Subinterval Vanishing -/

section SharedHelpers

private lemma exists_subinterval_mem_Icc {s : ℕ} {a b t : ℝ} (τ : Fin (s + 2) → ℝ)
    (h0 : τ 0 = a) (hlast : τ (Fin.last (s + 1)) = b) (ht : t ∈ Set.Icc a b) :
    ∃ k : Fin (s + 1), t ∈ Set.Icc (τ k.castSucc) (τ k.succ) := by
  induction s generalizing a b with
  | zero =>
    refine ⟨0, ?_⟩
    have h1 : (0 : Fin 1).castSucc = 0 := rfl
    have h2 : (0 : Fin 1).succ = Fin.last 1 := rfl
    rw [h1, h2, h0, hlast]; exact ht
  | succ s ih =>
    let c := τ (Fin.last (s + 1)).castSucc
    rcases le_total t c with htc | hct
    · obtain ⟨k, hk⟩ := ih (fun j ↦ τ j.castSucc) (by simpa using h0) rfl ⟨ht.1, htc⟩
      have hsucc : k.succ.castSucc = k.castSucc.succ := by ext; simp
      exact ⟨k.castSucc, by rwa [← hsucc]⟩
    · have hsucc : (Fin.last (s + 1)).succ = Fin.last (s + 2) := by ext; simp
      exact ⟨Fin.last (s + 1), by rw [hsucc, hlast]; exact ⟨hct, ht.2⟩⟩

private lemma exists_delta_eqOn_of_coercive {n l : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {p₀ : ℝ → EuclideanSpace ℝ (Fin l)}
    {τ θ α lam β : ℝ} (hT : 0 < T) (hτ : 0 ≤ τ) (hτθ : τ < θ) (hθ : θ ≤ T)
    (hf : IsRegularField f D) (hp₀ : ContinuousOn p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hα : 0 < α) (hlam : 0 < lam) (hβ : 0 < β) :
    ∃ δ > 0, ∀ p : ℝ → EuclideanSpace ℝ (Fin l),
      ContinuousOn p (Set.Icc 0 T) →
      (∃ x, IsCauchySolOn f D x₀ T p x) →
      cauchySol f D x₀ T p τ = cauchySol f D x₀ T p₀ τ →
      cauchySol f D x₀ T p θ = cauchySol f D x₀ T p₀ θ →
      α * supNormOn τ θ (fun t ↦ p t - p₀ t) ≤ l1NormOn τ θ (fun t ↦ p t - p₀ t) →
      lam * l1NormOn τ θ (fun t ↦ p t - p₀ t) ≤
        l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)) →
      β * l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)) ≤
        ‖psiOp f D x₀ T p₀ τ θ (fun t ↦ p t - p₀ t)‖ →
      supNormOn τ θ (fun t ↦ p t - p₀ t) < δ →
      ∀ t ∈ Set.Icc τ θ, p t = p₀ t := by
  obtain ⟨ν_Y, hν_Y, hν_Y_spec⟩ :=
    exists_pos_mininorm_fundamentalMatrix hT.le hf hp₀ hx₀ τ θ
  let c := α * lam * β * ν_Y
  have hc : 0 < c := by positivity
  obtain ⟨δ, hδ, hrem⟩ :=
    linearizationRemainder_o_supNormOn hT hτ hτθ hθ hf hp₀ hx₀ (c / 2) (half_pos hc)
  refine ⟨δ, hδ, fun p hp hx heqτ heqθ hα_le hlam_le hβ_le hsup_lt ↦ ?_⟩
  let r := fun t ↦ p t - p₀ t
  have hlow : c * supNormOn τ θ r ≤
      ‖(fundamentalMatrix f D x₀ T p₀ τ θ).toEuclideanLin (psiOp f D x₀ T p₀ τ θ r)‖ := by
    calc c * supNormOn τ θ r
        = ν_Y * (β * (lam * (α * supNormOn τ θ r))) := by dsimp [c]; ring
      _ ≤ ν_Y * (β * (lam * l1NormOn τ θ r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hα_le hlam.le) hβ.le) hν_Y.le
      _ ≤ ν_Y * (β * l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (r t))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlam_le hβ.le) hν_Y.le
      _ ≤ ν_Y * ‖psiOp f D x₀ T p₀ τ θ r‖ := mul_le_mul_of_nonneg_left hβ_le hν_Y.le
      _ ≤ ‖(fundamentalMatrix f D x₀ T p₀ τ θ).toEuclideanLin (psiOp f D x₀ T p₀ τ θ r)‖ :=
          hν_Y_spec _
  have hdecomp :=
    cauchySol_sub_eq_fundamentalMatrix_psiOp_add_linearizationRemainder f D x₀ T p₀ p τ θ
  rw [heqθ, sub_self] at hdecomp
  have hY_eq :
      (fundamentalMatrix f D x₀ T p₀ τ θ).toEuclideanLin (psiOp f D x₀ T p₀ τ θ r) =
        -linearizationRemainder f D x₀ T p₀ p τ θ :=
    eq_neg_of_add_eq_zero_left hdecomp.symm
  have hup :
      ‖(fundamentalMatrix f D x₀ T p₀ τ θ).toEuclideanLin (psiOp f D x₀ T p₀ τ θ r)‖ ≤
        (c / 2) * supNormOn τ θ r := by
    rw [hY_eq, norm_neg]; exact hrem p hp hx heqτ hsup_lt
  have hnn : 0 ≤ supNormOn τ θ r := supNormOn_nonneg hτθ.le r
  have hsup0 : supNormOn τ θ r = 0 :=
    le_antisymm (by have := hlow.trans hup; nlinarith) hnn
  have hr0 := (supNormOn_eq_zero_iff hτθ.le ((hp.sub hp₀).mono (Set.Icc_subset_Icc hτ hθ))).mp hsup0
  exact fun t ht ↦ sub_eq_zero.mp (hr0 t ht)

private lemma eqOn_Icc_of_partition_subintervals {n l s : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {p₀ : ℝ → EuclideanSpace ℝ (Fin l)}
    {P : Set (ℝ → EuclideanSpace ℝ (Fin l))} {τ : Fin (s + 2) → ℝ}
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hτ0 : τ 0 = 0) (hτlast : τ (Fin.last (s + 1)) = T)
    (hτ_mem : ∀ j, τ j ∈ Set.Icc 0 T) (hτ_lt : ∀ k : Fin (s + 1), τ k.castSucc < τ k.succ)
    (hP_sol : ∀ p ∈ P, ∃ x, IsCauchySolOn f D x₀ T p x)
    (hP_cont : ∀ p ∈ P, ContinuousOn p (Set.Icc 0 T))
    (hsub : ∀ k : Fin (s + 1), ∃ δ > 0, ∀ p ∈ P,
      cauchySol f D x₀ T p (τ k.castSucc) = cauchySol f D x₀ T p₀ (τ k.castSucc) →
      cauchySol f D x₀ T p (τ k.succ) = cauchySol f D x₀ T p₀ (τ k.succ) →
      supNormOn (τ k.castSucc) (τ k.succ) (fun t ↦ p t - p₀ t) < δ →
      ∀ t ∈ Set.Icc (τ k.castSucc) (τ k.succ), p t = p₀ t) :
    ∃ δ > 0, ∀ p ∈ P, supNormOn 0 T (fun t ↦ p t - p₀ t) < δ →
      (∀ k : Fin (s + 1), cauchySol f D x₀ T p (τ k.succ) = cauchySol f D x₀ T p₀ (τ k.succ)) →
      ∀ t ∈ Set.Icc 0 T, p t = p₀ t := by
  choose δk hδk_pos hδk_spec using hsub
  let δ := Finset.univ.inf' Finset.univ_nonempty δk
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hδk_pos k
  refine ⟨δ, hδ_pos, fun p hp hsup_lt hobs t ht ↦ ?_⟩
  have heq_all : ∀ j : Fin (s + 2),
      cauchySol f D x₀ T p (τ j) = cauchySol f D x₀ T p₀ (τ j) :=
    Fin.cases (by rw [hτ0, cauchySol_zero (hP_sol p hp), cauchySol_zero hx₀]) hobs
  obtain ⟨k, htk⟩ := exists_subinterval_mem_Icc τ hτ0 hτlast ht
  have hsub_sup : supNormOn (τ k.castSucc) (τ k.succ) (fun r ↦ p r - p₀ r) < δk k :=
    ((supNormOn_mono_Icc (hτ_mem k.castSucc).1 (hτ_lt k).le (hτ_mem k.succ).2
      ((hP_cont p hp).sub hp₀)).trans_lt hsup_lt).trans_le
      (Finset.inf'_le δk (Finset.mem_univ k))
  exact hδk_spec k p hp (heq_all k.castSucc) (heq_all k.succ) hsub_sup t htk

private lemma isLocallyIdentifiable_sdiff_zero_of_eqOn {n l s : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {p₀ : ℝ → EuclideanSpace ℝ (Fin l)}
    {P : Set (ℝ → EuclideanSpace ℝ (Fin l))} {Θ : Set ℝ} {τ : Fin (s + 2) → ℝ}
    (hT : 0 < T) (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hp₀_mem : p₀ ∈ P)
    (hP_cont : ∀ p ∈ P, ContinuousOn p (Set.Icc 0 T))
    (hΘ : Θ = Set.range τ) (hτ0 : τ 0 = 0) (hmono : StrictMono τ)
    (hzero : ∃ δ > 0, ∀ p ∈ P, supNormOn 0 T (fun t ↦ p t - p₀ t) < δ →
      (∀ k : Fin (s + 1), cauchySol f D x₀ T p (τ k.succ) = cauchySol f D x₀ T p₀ (τ k.succ)) →
      ∀ t ∈ Set.Icc 0 T, p t = p₀ t) :
    IsLocallyIdentifiable f D x₀ T P (Θ \ {0}) p₀ := by
  rw [isLocallyIdentifiable_iff]
  obtain ⟨δ, hδ_pos, hvanish⟩ := hzero
  refine ⟨hp₀_mem, δ, hδ_pos, fun p hp hpos hlt ↦ ?_⟩
  by_contra hndist
  have hobs : ∀ k : Fin (s + 1),
      cauchySol f D x₀ T p (τ k.succ) = cauchySol f D x₀ T p₀ (τ k.succ) := fun k ↦ by
    have hmem : τ k.succ ∈ Θ \ {0} := by
      refine ⟨by rw [hΘ]; exact ⟨k.succ, rfl⟩, ?_⟩
      simp only [Set.mem_singleton_iff]
      have h0lt : 0 < τ k.succ := by rw [← hτ0]; exact hmono (Fin.succ_pos k)
      exact h0lt.ne'
    by_contra hne
    refine hndist ?_
    rw [isDistinguishableOn_iff]
    exact ⟨_, hmem, Ne.symm hne⟩
  have heq := hvanish p hp hlt hobs
  have hsup0 : supNormOn 0 T (fun t ↦ p t - p₀ t) = 0 :=
    (supNormOn_eq_zero_iff hT.le ((hP_cont p hp).sub hp₀)).mpr
      fun t ht ↦ sub_eq_zero.mpr (heq t ht)
  exact hpos.ne' hsup0

end SharedHelpers

/-! ## 1. Square-Dimension Local Identifiability (`l = n`) -/

section SquareIdentifiability

variable {n : ℕ}
  {f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
  {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {p₀ : ℝ → EuclideanSpace ℝ (Fin n)}

private lemma exists_left_absAsymp_dmat (hT : 0 < T) (hK : InClassK f D x₀ T p₀)
    (k : Fin (thetaKCount f D x₀ T p₀ + 1)) :
    let τ := tauK f D x₀ T p₀ k.castSucc
    let θ := tauK f D x₀ T p₀ k.succ
    let ν_a := varthetaK f D x₀ T p₀ k.castSucc
    ∃ h_a : ℝ, (dmat f D x₀ T p₀ τ).det = 0 →
      h_a ≠ 0 ∧
        HasAbsZeroAsympOrder (fun t ↦ (dmat f D x₀ T p₀ t).det) τ ν_a h_a (Set.Icc τ θ) := by
  intro τ θ ν_a
  have hτ : 0 ≤ τ := (tauK_mem_Icc hT.le k.castSucc).1
  have hθ : θ ≤ T := (tauK_mem_Icc hT.le k.succ).2
  by_cases ha : (dmat f D x₀ T p₀ τ).det = 0
  · obtain ⟨_, h, hh, hasymp⟩ := nuAt_spec_of_eq_zero hK (tauK_mem_Icc hT.le k.castSucc) ha
    refine ⟨h, fun _ ↦ ⟨hh, ?_⟩⟩
    dsimp only [ν_a, τ]; rw [varthetaK_apply]
    exact hasAbsZeroAsympOrder_of_hasZeroAsympOrder_subset_Ici
      (hasymp.mono_set (Set.Icc_subset_Icc hτ hθ)) Set.Icc_subset_Ici_self
  · exact ⟨1, fun h0 ↦ absurd h0 ha⟩

private lemma exists_right_absAsymp_dmat (hT : 0 < T) (hK : InClassK f D x₀ T p₀)
    (k : Fin (thetaKCount f D x₀ T p₀ + 1)) :
    let τ := tauK f D x₀ T p₀ k.castSucc
    let θ := tauK f D x₀ T p₀ k.succ
    let ν_b := varthetaK f D x₀ T p₀ k.succ
    ∃ h_b : ℝ, (dmat f D x₀ T p₀ θ).det = 0 →
      h_b ≠ 0 ∧
        HasAbsZeroAsympOrder (fun t ↦ (dmat f D x₀ T p₀ t).det) θ ν_b h_b (Set.Icc τ θ) := by
  intro τ θ ν_b
  have hτ : 0 ≤ τ := (tauK_mem_Icc hT.le k.castSucc).1
  have hθ : θ ≤ T := (tauK_mem_Icc hT.le k.succ).2
  by_cases hb : (dmat f D x₀ T p₀ θ).det = 0
  · obtain ⟨_, h, hh, hasymp⟩ := nuAt_spec_of_eq_zero hK (tauK_mem_Icc hT.le k.succ) hb
    refine ⟨(-1 : ℝ) ^ ν_b * h, fun _ ↦ ⟨mul_ne_zero (pow_ne_zero _ (by norm_num)) hh, ?_⟩⟩
    dsimp only [ν_b, θ]; rw [varthetaK_apply]
    exact hasAbsZeroAsympOrder_of_hasZeroAsympOrder_subset_Iic
      (hasymp.mono_set (Set.Icc_subset_Icc hτ hθ)) Set.Icc_subset_Iic_self
  · exact ⟨1, fun h0 ↦ absurd h0 hb⟩

/-- Subinterval zero-deviation theorem on $[\tau_k, \tau_{k+1}]$ for square ODE systems in class
`InClassK`: there exists a uniform threshold `δ > 0` depending only on the reference data and
`(k, α, β, γ, κ)` such that any parameter `p` in `InKInterval` whose trajectory agrees with `p₀`
at both subinterval endpoints and satisfies `supNormOn τ_k τ_{k+1} (p - p₀) < δ` coincides with
`p₀` throughout $[\tau_k, \tau_{k+1}]$. -/
theorem eqOn_subinterval_of_inKInterval
    (hT : 0 < T) (hf : IsRegularField f D)
    (hdfdp : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ dfdpMatrix f z i j) D)
    (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hK : InClassK f D x₀ T p₀) (k : Fin (thetaKCount f D x₀ T p₀ + 1))
    {α β γ κ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hκ : 0 < κ) :
    ∃ δ > 0, ∀ p : ℝ → EuclideanSpace ℝ (Fin n),
      (∃ x, IsCauchySolOn f D x₀ T p x) →
      InKInterval f D x₀ T p₀ (tauK f D x₀ T p₀ k.castSucc) (tauK f D x₀ T p₀ k.succ)
        (max (varthetaK f D x₀ T p₀ k.castSucc) (varthetaK f D x₀ T p₀ k.succ)) α β γ κ p →
      cauchySol f D x₀ T p (tauK f D x₀ T p₀ k.castSucc) =
        cauchySol f D x₀ T p₀ (tauK f D x₀ T p₀ k.castSucc) →
      cauchySol f D x₀ T p (tauK f D x₀ T p₀ k.succ) =
        cauchySol f D x₀ T p₀ (tauK f D x₀ T p₀ k.succ) →
      supNormOn (tauK f D x₀ T p₀ k.castSucc) (tauK f D x₀ T p₀ k.succ)
        (fun t ↦ p t - p₀ t) < δ →
      ∀ t ∈ Set.Icc (tauK f D x₀ T p₀ k.castSucc) (tauK f D x₀ T p₀ k.succ), p t = p₀ t := by
  let τ := tauK f D x₀ T p₀ k.castSucc
  let θ := tauK f D x₀ T p₀ k.succ
  have hτ : 0 ≤ τ := (tauK_mem_Icc hT.le k.castSucc).1
  have hτθ : τ < θ := tauK_castSucc_lt_succ hT k
  have hθ : θ ≤ T := (tauK_mem_Icc hT.le k.succ).2
  have hsub : Set.Icc τ θ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc hτ hθ
  have hA : ∀ i j, ContDiffOn ℝ 1 (fun t ↦ dmat f D x₀ T p₀ t i j) (Set.Icc τ θ) :=
    fun i j ↦ (dmat_contDiffOn_of_contDiffOn hT hf hdfdp hp₀ hx₀ i j).mono hsub
  have hA_nz : ∀ t ∈ Set.Ioo τ θ, (dmat f D x₀ T p₀ t).det ≠ 0 :=
    fun t ht ↦ det_dmat_ne_zero_on_Ioo_tauK hT hf hp₀.continuousOn hx₀ hK k ht
  obtain ⟨h_a, ha_asymp⟩ := exists_left_absAsymp_dmat hT hK k
  obtain ⟨h_b, hb_asymp⟩ := exists_right_absAsymp_dmat hT hK k
  obtain ⟨lam, hlam, hcoer⟩ :=
    l1Norm_mulVec_ge_of_det_asymp hτθ hA hA_nz ha_asymp hb_asymp hα hγ hκ
  obtain ⟨δ, hδ, hvanish⟩ :=
    exists_delta_eqOn_of_coercive hT hτ hτθ hθ hf hp₀.continuousOn hx₀ hα hlam hβ
  refine ⟨δ, hδ, fun p hx hKint heqτ heqθ hsup_lt ↦ ?_⟩
  rw [inKInterval_iff] at hKint
  rcases hKint with ⟨hp_c1, _, _, hα_le, hβ_le, hcases⟩
  have hr_cont : ContinuousOn (fun t ↦ p t - p₀ t) (Set.Icc τ θ) :=
    (hp_c1.continuousOn.sub hp₀.continuousOn).mono hsub
  have hlam_le : lam * l1NormOn τ θ (fun t ↦ p t - p₀ t) ≤
      l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)) := by
    refine hcoer (fun t ↦ p t - p₀ t) hr_cont hα_le ?_
    rcases hcases with h1 | h2 | h3 | h4
    · exact Or.inl ⟨h1.1, h1.2.1,
        fun t ht ↦ h1.2.2.2.2.1 t ⟨ht.2, ht.1⟩,
        fun t ht ↦ h1.2.2.2.2.2 t ⟨ht.2, ht.1⟩⟩
    · have hνa0 : varthetaK f D x₀ T p₀ k.castSucc = 0 := by
        rw [varthetaK_apply]; exact nuAt_eq_zero_of_ne_zero h2.2.1
      refine Or.inr (Or.inl ⟨h2.2.1, h2.2.2.1, fun t ht ↦ ?_⟩)
      have hbd := h2.2.2.2.2.2 t ⟨ht.2, ht.1⟩
      rw [hνa0, Nat.zero_max] at hbd; exact hbd
    · have hνb0 : varthetaK f D x₀ T p₀ k.succ = 0 := by
        rw [varthetaK_apply]; exact nuAt_eq_zero_of_ne_zero h3.2.2.1
      refine Or.inr (Or.inr (Or.inl ⟨h3.2.1, h3.2.2.1, fun t ht ↦ ?_⟩))
      have hbd := h3.2.2.2.2.2 t ⟨ht.2, ht.1⟩
      rw [hνb0, Nat.max_zero] at hbd; exact hbd
    · exact Or.inr (Or.inr (Or.inr ⟨h4.2.2.1, h4.2.2.2⟩))
  exact hvanish p hp_c1.continuousOn hx heqτ heqθ hα_le hlam_le hβ_le hsup_lt

/-- Global zero-deviation theorem for `classPK`: there exists `δ > 0` such that any parameter
`p ∈ classPK f D x₀ T p₀ α β γ κ` within supremum distance `δ` of `p₀` whose Cauchy trajectory
coincides with that of `p₀` at all positive partition points `tauK ... k.succ` equals `p₀`
everywhere on `[0, T]`. -/
theorem eqOn_of_mem_classPK_of_obs_eq
    {α β γ κ : Fin (thetaKCount f D x₀ T p₀ + 1) → ℝ}
    (hT : 0 < T) (hf : IsRegularField f D)
    (hdfdp : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ dfdpMatrix f z i j) D)
    (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hK : InClassK f D x₀ T p₀)
    (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k) (hγ : ∀ k, 0 < γ k) (hκ : ∀ k, 0 < κ k) :
    ∃ δ > 0, ∀ p ∈ classPK f D x₀ T p₀ α β γ κ,
      supNormOn 0 T (fun t ↦ p t - p₀ t) < δ →
      (∀ k : Fin (thetaKCount f D x₀ T p₀ + 1),
        cauchySol f D x₀ T p (tauK f D x₀ T p₀ k.succ) =
          cauchySol f D x₀ T p₀ (tauK f D x₀ T p₀ k.succ)) →
      ∀ t ∈ Set.Icc 0 T, p t = p₀ t := by
  refine eqOn_Icc_of_partition_subintervals hp₀.continuousOn hx₀
    (tauK_zero f D x₀ T p₀) (tauK_last f D x₀ T p₀) (tauK_mem_Icc hT.le)
    (tauK_castSucc_lt_succ hT) (fun p hp ↦ by rw [mem_classPK_iff] at hp; exact hp.1)
    (fun p hp ↦ by rw [mem_classPK_iff] at hp; have hk := hp.2 0; rw [inKInterval_iff] at hk
                   exact hk.1.continuousOn) (fun k ↦ ?_)
  obtain ⟨δ, hδ, hspec⟩ :=
    eqOn_subinterval_of_inKInterval hT hf hdfdp hp₀ hx₀ hK k (hα k) (hβ k) (hγ k) (hκ k)
  exact ⟨δ, hδ, fun p hp ↦ by rw [mem_classPK_iff] at hp; exact hspec p hp.1 (hp.2 k)⟩

/-- Local parametric identifiability in `classPK` at `p₀` from observations on the reduced
partition set `thetaK f D x₀ T p₀ \ {0}` (excluding the known initial time `0`). -/
theorem isLocallyIdentifiable_classPK_sdiff_zero
    {α β γ κ : Fin (thetaKCount f D x₀ T p₀ + 1) → ℝ}
    (hT : 0 < T) (hf : IsRegularField f D)
    (hdfdp : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ dfdpMatrix f z i j) D)
    (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hK : InClassK f D x₀ T p₀)
    (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k) (hγ : ∀ k, 0 < γ k) (hκ : ∀ k, 0 < κ k) :
    IsLocallyIdentifiable f D x₀ T (classPK f D x₀ T p₀ α β γ κ)
      (thetaK f D x₀ T p₀ \ {0}) p₀ :=
  isLocallyIdentifiable_sdiff_zero_of_eqOn hT hp₀.continuousOn
    (mem_classPK_self hf hp₀ hx₀ hK hα hβ hγ hκ)
    (fun p hp ↦ by rw [mem_classPK_iff] at hp; have hk := hp.2 0; rw [inKInterval_iff] at hk
                   exact hk.1.continuousOn)
    (thetaK_def f D x₀ T p₀) (tauK_zero f D x₀ T p₀) (strictMono_tauK hT)
    (eqOn_of_mem_classPK_of_obs_eq hT hf hdfdp hp₀ hx₀ hK hα hβ hγ hκ)

/-- Square-dimension local parametric identifiability theorem: for a regular ODE system with
`C¹` parameter Jacobian belonging to `InClassK` at `p₀`, the parameter `p₀` is locally
identifiable in `classPK f D x₀ T p₀ α β γ κ` from observations on the finite set
`thetaK f D x₀ T p₀`. -/
theorem isLocallyIdentifiable_classPK
    {α β γ κ : Fin (thetaKCount f D x₀ T p₀ + 1) → ℝ}
    (hT : 0 < T) (hf : IsRegularField f D)
    (hdfdp : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ dfdpMatrix f z i j) D)
    (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hK : InClassK f D x₀ T p₀)
    (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k) (hγ : ∀ k, 0 < γ k) (hκ : ∀ k, 0 < κ k) :
    IsLocallyIdentifiable f D x₀ T (classPK f D x₀ T p₀ α β γ κ) (thetaK f D x₀ T p₀) p₀ :=
  (isLocallyIdentifiable_classPK_sdiff_zero hT hf hdfdp hp₀ hx₀ hK hα hβ hγ hκ).mono_obs
    Set.sdiff_subset

end SquareIdentifiability

/-! ## 2. Rectangular-Dimension Local Identifiability (`l ≤ n`) -/

section RectangularIdentifiability

variable {n l : ℕ}
  {f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
  {D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))}
  {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {p₀ : ℝ → EuclideanSpace ℝ (Fin l)}

private lemma exists_endpoint_asymp_bmat (hH : InClassH f D x₀ T p₀)
    {τ θ c : ℝ} (hsub : Set.Icc τ θ ⊆ Set.Icc 0 T) (hc : c ∈ Set.Icc 0 T) :
    ∃ h_c : ℝ, ((dmat f D x₀ T p₀ c)ᵀ * dmat f D x₀ T p₀ c).det = 0 →
      0 < h_c ∧ HasZeroAsympOrder (fun t ↦ ((dmat f D x₀ T p₀ t)ᵀ * dmat f D x₀ T p₀ t).det)
        c 2 (h_c ^ 2) (Set.Icc τ θ) := by
  by_cases hc0 : ((dmat f D x₀ T p₀ c)ᵀ * dmat f D x₀ T p₀ c).det = 0
  · have hb0 : (bmat f D x₀ T p₀ c).det = 0 := by rwa [bmat_def]
    rw [inClassH_iff] at hH
    obtain ⟨h, hh, hasymp⟩ := hH c hc hb0
    refine ⟨h, fun _ ↦ ⟨hh, ?_⟩⟩
    have hasymp_sub := hasymp.mono_set hsub
    rw [hasZeroAsympOrder_iff] at hasymp_sub ⊢
    exact hasymp_sub.congr (fun t ↦ by rw [bmat_def]) fun _ ↦ rfl
  · exact ⟨1, fun h0 ↦ absurd h0 hc0⟩

/-- Subinterval zero-deviation theorem on $[\tau_k, \tau_{k+1}]$ for rectangular ODE systems
(`l ≤ n`) in class `InClassH`: there exists a uniform threshold `δ > 0` depending only on the
reference data and `(k, α, β, γ, κ)` such that any parameter `p` in `InHInterval` whose trajectory
agrees with `p₀` at both subinterval endpoints and satisfies
`supNormOn τ_k τ_{k+1} (p - p₀) < δ` coincides with `p₀` throughout $[\tau_k, \tau_{k+1}]$. -/
theorem eqOn_subinterval_of_inHInterval
    (hle : l ≤ n) (hT : 0 < T) (hf : IsRegularField f D)
    (hdfdp : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ dfdpMatrix f z i j) D)
    (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hH : InClassH f D x₀ T p₀) (k : Fin (thetaHCount f D x₀ T p₀ + 1))
    {α β γ κ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hκ : 0 < κ) :
    ∃ δ > 0, ∀ p : ℝ → EuclideanSpace ℝ (Fin l),
      (∃ x, IsCauchySolOn f D x₀ T p x) →
      InHInterval f D x₀ T p₀ (tauH f D x₀ T p₀ k.castSucc) (tauH f D x₀ T p₀ k.succ)
        α β γ κ p →
      cauchySol f D x₀ T p (tauH f D x₀ T p₀ k.castSucc) =
        cauchySol f D x₀ T p₀ (tauH f D x₀ T p₀ k.castSucc) →
      cauchySol f D x₀ T p (tauH f D x₀ T p₀ k.succ) =
        cauchySol f D x₀ T p₀ (tauH f D x₀ T p₀ k.succ) →
      supNormOn (tauH f D x₀ T p₀ k.castSucc) (tauH f D x₀ T p₀ k.succ)
        (fun t ↦ p t - p₀ t) < δ →
      ∀ t ∈ Set.Icc (tauH f D x₀ T p₀ k.castSucc) (tauH f D x₀ T p₀ k.succ), p t = p₀ t := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exact ⟨1, one_pos, fun p _ _ _ _ _ t _ ↦ Subsingleton.elim (p t) (p₀ t)⟩
  · have : NeZero l := ⟨hl.ne'⟩
    let τ := tauH f D x₀ T p₀ k.castSucc
    let θ := tauH f D x₀ T p₀ k.succ
    have hτ : 0 ≤ τ := (tauH_mem_Icc hT.le k.castSucc).1
    have hτθ : τ < θ := tauH_castSucc_lt_succ hT k
    have hθ : θ ≤ T := (tauH_mem_Icc hT.le k.succ).2
    have hsub : Set.Icc τ θ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc hτ hθ
    have hA : ∀ i j, ContDiffOn ℝ 1 (fun t ↦ dmat f D x₀ T p₀ t i j) (Set.Icc τ θ) :=
      fun i j ↦ (dmat_contDiffOn_of_contDiffOn hT hf hdfdp hp₀ hx₀ i j).mono hsub
    have hB_nz : ∀ t ∈ Set.Ioo τ θ, ((dmat f D x₀ T p₀ t)ᵀ * dmat f D x₀ T p₀ t).det ≠ 0 := by
      intro t ht; rw [← bmat_def]
      exact det_bmat_ne_zero_on_Ioo_tauH hT hf hp₀.continuousOn hx₀ hH k ht
    obtain ⟨h_a, ha_asymp⟩ :=
      exists_endpoint_asymp_bmat hH hsub (tauH_mem_Icc hT.le k.castSucc)
    obtain ⟨h_b, hb_asymp⟩ :=
      exists_endpoint_asymp_bmat hH hsub (tauH_mem_Icc hT.le k.succ)
    obtain ⟨lam, hlam, hcoer⟩ :=
      l1Norm_mulVec_ge_of_det_transpose_mul_self_asymp hle hτθ hA hB_nz ha_asymp hb_asymp hα hγ hκ
    obtain ⟨δ, hδ, hvanish⟩ :=
      exists_delta_eqOn_of_coercive hT hτ hτθ hθ hf hp₀.continuousOn hx₀ hα hlam hβ
    refine ⟨δ, hδ, fun p hx hHint heqτ heqθ hsup_lt ↦ ?_⟩
    rw [inHInterval_iff] at hHint
    rcases hHint with ⟨hp_c1, _, _, hα_le, hβ_le, hcases⟩
    have hr_cont : ContinuousOn (fun t ↦ p t - p₀ t) (Set.Icc τ θ) :=
      (hp_c1.continuousOn.sub hp₀.continuousOn).mono hsub
    have hlam_le : lam * l1NormOn τ θ (fun t ↦ p t - p₀ t) ≤
        l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)) := by
      refine hcoer (fun t ↦ p t - p₀ t) hr_cont hα_le ?_
      rcases hcases with h1 | h2 | h3 | h4
      · exact Or.inl ⟨by rw [← bmat_def]; exact h1.1, by rw [← bmat_def]; exact h1.2.1,
          fun t ht ↦ h1.2.2.2.2.1 t ⟨ht.2, ht.1⟩,
          fun t ht ↦ h1.2.2.2.2.2 t ⟨ht.2, ht.1⟩⟩
      · exact Or.inr (Or.inl ⟨by rw [← bmat_def]; exact h2.2.1,
          by rw [← bmat_def]; exact h2.2.2.1,
          fun t ht ↦ h2.2.2.2.2.2 t ⟨ht.2, ht.1⟩⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by rw [← bmat_def]; exact h3.2.1,
          by rw [← bmat_def]; exact h3.2.2.1,
          fun t ht ↦ h3.2.2.2.2.2 t ⟨ht.2, ht.1⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by rw [← bmat_def]; exact h4.2.2.1,
          by rw [← bmat_def]; exact h4.2.2.2⟩))
    exact hvanish p hp_c1.continuousOn hx heqτ heqθ hα_le hlam_le hβ_le hsup_lt

/-- Global zero-deviation theorem for `classPH`: for `l ≤ n`, there exists `δ > 0` such that any
parameter `p ∈ classPH f D x₀ T p₀ α β γ κ` within supremum distance `δ` of `p₀` whose Cauchy
trajectory coincides with that of `p₀` at all positive partition points `tauH ... k.succ` equals
`p₀` everywhere on `[0, T]`. -/
theorem eqOn_of_mem_classPH_of_obs_eq
    {α β γ κ : Fin (thetaHCount f D x₀ T p₀ + 1) → ℝ}
    (hle : l ≤ n) (hT : 0 < T) (hf : IsRegularField f D)
    (hdfdp : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ dfdpMatrix f z i j) D)
    (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hH : InClassH f D x₀ T p₀)
    (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k) (hγ : ∀ k, 0 < γ k) (hκ : ∀ k, 0 < κ k) :
    ∃ δ > 0, ∀ p ∈ classPH f D x₀ T p₀ α β γ κ,
      supNormOn 0 T (fun t ↦ p t - p₀ t) < δ →
      (∀ k : Fin (thetaHCount f D x₀ T p₀ + 1),
        cauchySol f D x₀ T p (tauH f D x₀ T p₀ k.succ) =
          cauchySol f D x₀ T p₀ (tauH f D x₀ T p₀ k.succ)) →
      ∀ t ∈ Set.Icc 0 T, p t = p₀ t := by
  refine eqOn_Icc_of_partition_subintervals hp₀.continuousOn hx₀
    (tauH_zero f D x₀ T p₀) (tauH_last f D x₀ T p₀) (tauH_mem_Icc hT.le)
    (tauH_castSucc_lt_succ hT) (fun p hp ↦ by rw [mem_classPH_iff] at hp; exact hp.1)
    (fun p hp ↦ by rw [mem_classPH_iff] at hp; have hk := hp.2 0; rw [inHInterval_iff] at hk
                   exact hk.1.continuousOn) (fun k ↦ ?_)
  obtain ⟨δ, hδ, hspec⟩ :=
    eqOn_subinterval_of_inHInterval hle hT hf hdfdp hp₀ hx₀ hH k (hα k) (hβ k) (hγ k) (hκ k)
  exact ⟨δ, hδ, fun p hp ↦ by rw [mem_classPH_iff] at hp; exact hspec p hp.1 (hp.2 k)⟩

/-- Local parametric identifiability in `classPH` (`l ≤ n`) at `p₀` from observations on the
reduced partition set `thetaH f D x₀ T p₀ \ {0}` (excluding the known initial time `0`). -/
theorem isLocallyIdentifiable_classPH_sdiff_zero
    {α β γ κ : Fin (thetaHCount f D x₀ T p₀ + 1) → ℝ}
    (hle : l ≤ n) (hT : 0 < T) (hf : IsRegularField f D)
    (hdfdp : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ dfdpMatrix f z i j) D)
    (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hH : InClassH f D x₀ T p₀)
    (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k) (hγ : ∀ k, 0 < γ k) (hκ : ∀ k, 0 < κ k) :
    IsLocallyIdentifiable f D x₀ T (classPH f D x₀ T p₀ α β γ κ)
      (thetaH f D x₀ T p₀ \ {0}) p₀ :=
  isLocallyIdentifiable_sdiff_zero_of_eqOn hT hp₀.continuousOn
    (mem_classPH_self hf hp₀ hx₀ hH hα hβ hγ hκ)
    (fun p hp ↦ by rw [mem_classPH_iff] at hp; have hk := hp.2 0; rw [inHInterval_iff] at hk
                   exact hk.1.continuousOn)
    (thetaH_def f D x₀ T p₀) (tauH_zero f D x₀ T p₀) (strictMono_tauH hT)
    (eqOn_of_mem_classPH_of_obs_eq hle hT hf hdfdp hp₀ hx₀ hH hα hβ hγ hκ)

/-- Rectangular-dimension local parametric identifiability theorem: for `l ≤ n` and a regular ODE
system with `C¹` parameter Jacobian belonging to `InClassH` at `p₀`, the parameter `p₀` is locally
identifiable in `classPH f D x₀ T p₀ α β γ κ` from observations on the finite set
`thetaH f D x₀ T p₀`. -/
theorem isLocallyIdentifiable_classPH
    {α β γ κ : Fin (thetaHCount f D x₀ T p₀ + 1) → ℝ}
    (hle : l ≤ n) (hT : 0 < T) (hf : IsRegularField f D)
    (hdfdp : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ dfdpMatrix f z i j) D)
    (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hH : InClassH f D x₀ T p₀)
    (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k) (hγ : ∀ k, 0 < γ k) (hκ : ∀ k, 0 < κ k) :
    IsLocallyIdentifiable f D x₀ T (classPH f D x₀ T p₀ α β γ κ) (thetaH f D x₀ T p₀) p₀ :=
  (isLocallyIdentifiable_classPH_sdiff_zero hle hT hf hdfdp hp₀ hx₀ hH hα hβ hγ hκ).mono_obs
    Set.sdiff_subset

end RectangularIdentifiability

/-! ## 3. Non-Degenerate Intended-Domain Benchmarks -/

section SingularBenchmarks

private abbrev eProj (m : ℕ) (i : Fin m) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) i

private lemma contDiffOn_zero_param (m : ℕ) :
    ContDiffOn ℝ 1 (0 : ℝ → EuclideanSpace ℝ (Fin m)) (Set.Icc 0 2) :=
  contDiffOn_const

private lemma isRegularField_univ_and_dfdp_contDiffOn {n l : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 2 f) :
    IsRegularField f Set.univ ∧ ∀ i j, ContDiffOn ℝ 1 (fun z ↦ dfdpMatrix f z i j) Set.univ := by
  have hfd : ∀ z : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l),
      HasFDerivAt (fun w ↦ f (z.1, w))
        ((fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ ℝ _)) z.2 :=
    fun z ↦ ((hf.differentiable (by norm_num) z).hasFDerivAt).comp z.2
      (hasFDerivAt_prodMk_right z.1 z.2)
  let Lc := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))
    (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin n))).flip
      (ContinuousLinearMap.inr ℝ ℝ _)
  have hsnd_eq : (fun z : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) ↦
      fderiv ℝ (fun w ↦ f (z.1, w)) z.2) = fun z ↦ Lc (fderiv ℝ f z) :=
    funext fun z ↦ (hfd z).fderiv
  have hsnd_c1 : ContDiff ℝ 1
      (fun z : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) ↦
        fderiv ℝ (fun w ↦ f (z.1, w)) z.2) := by
    rw [hsnd_eq]; exact Lc.contDiff.comp (hf.fderiv_right (by norm_num))
  have hf_reg : IsRegularField f Set.univ := by
    rw [isRegularField_iff]
    exact ⟨isOpen_univ, hf.continuous.continuousOn, fun z _ ↦ (hfd z).differentiableAt,
      hsnd_c1.continuous.continuousOn⟩
  refine ⟨hf_reg, fun i j ↦ ?_⟩
  let ej : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) :=
    ContinuousLinearMap.inr ℝ _ _ (EuclideanSpace.single j 1)
  have hentry : (fun z : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) ↦
      dfdpMatrix f z i j) =
      fun z ↦ eProj n i (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ej
        (fderiv ℝ (fun w ↦ f (z.1, w)) z.2)) := by
    ext z; rw [dfdpMatrix_apply, hf_reg.fderiv_param_eq (Set.mem_univ z)]; rfl
  rw [hentry]
  exact ((eProj n i).contDiff.comp
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ej).contDiff.comp hsnd_c1)).contDiffOn

private lemma isCauchySolOn_and_amat_zero_of_quad_snd {l : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin 2)}
    (hf : IsRegularField f Set.univ)
    (hf0 : ∀ t (y : EuclideanSpace ℝ (Fin 2)),
      f (t, y, 0) = (eProj 2 0 y ^ 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :
    IsCauchySolOn f Set.univ 0 2 0 0 ∧
      ∀ t ∈ Set.Icc 0 2, amat f Set.univ 0 2 0 t = 0 := by
  have hsol : IsCauchySolOn f Set.univ 0 2 0 0 := by
    rw [isCauchySolOn_iff]
    refine ⟨rfl, fun _ _ ↦ Set.mem_univ _, fun t _ ↦ ?_⟩
    simp only [Pi.zero_apply, hf0 t 0, map_zero, sq, mul_zero, zero_smul]
    exact hasDerivWithinAt_const t (Set.Icc 0 2) 0
  refine ⟨hsol, fun t ht ↦ ?_⟩
  have hx0 : cauchySol f Set.univ 0 2 0 t = 0 :=
    cauchySol_eqOn_of_isCauchySolOn (by norm_num) hf (contDiffOn_zero_param l).continuousOn hsol ht
  rw [amat_def, hx0]
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      f (t, y, (0 : EuclideanSpace ℝ (Fin l))))
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 := by
    have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (t, y, 0)) =
        fun y ↦ (eProj 2 0 y ^ 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := funext (hf0 t)
    rw [heq]
    have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ eProj 2 0 y ^ 2)
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
      simpa using (((eProj 2 0).hasFDerivAt (x := 0)).pow 2)
    simpa using hsq.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  ext i j; rw [dfdxMatrix_apply]; dsimp only
  change fderiv ℝ (fun y ↦ f (t, y, (0 : EuclideanSpace ℝ (Fin l)))) 0 _ i = 0
  rw [hfd.fderiv]; simp

private lemma psiOp_eq_integral_dmat_of_amat_eq_zero {n l : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {T τ θ : ℝ} {p₀ q : ℝ → EuclideanSpace ℝ (Fin l)}
    (hT : 0 < T) (hτ : 0 ≤ τ) (hτθ : τ ≤ θ) (hθ : θ ≤ T)
    (hf : IsRegularField f D) (hp₀ : ContinuousOn p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hamat : ∀ t ∈ Set.Icc 0 T, amat f D x₀ T p₀ t = 0) :
    psiOp f D x₀ T p₀ τ θ q = ∫ s in τ..θ, (dmat f D x₀ T p₀ s).toEuclideanLin (q s) := by
  rw [psiOp_def]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hτθ] at hs
  let G := fun r ↦
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) ((fundamentalMatrix f D x₀ T p₀ τ r)⁻¹)
  have hG_cont : ContinuousOn G (Set.Icc τ s) :=
    Matrix.continuous_toEuclideanCLM.comp_continuousOn
      (continuousOn_fundamentalMatrix_inv hT.le hf hp₀ hx₀)
  have hG_deriv : ∀ r ∈ Set.Ioo τ s, HasDerivAt G 0 r := fun r hr ↦ by
    have hr0T : r ∈ Set.Icc 0 T := ⟨hτ.trans hr.1.le, hr.2.le.trans (hs.2.trans hθ)⟩
    simpa [G, hamat r hr0T] using
      hasDerivAt_toEuclideanCLM_fundamentalMatrix_inv hT.le hf hp₀ hx₀ τ hr0T
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hG_cont hG_deriv
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have hGs : G s = 1 := by
    rw [sub_eq_zero.mp hftc.symm]; dsimp [G]
    rw [fundamentalMatrix_self hT.le hf hp₀ hx₀ τ, inv_one, map_one]
  change G s ((dmat f D x₀ T p₀ s).toEuclideanLin (q s)) = _
  rw [hGs]; rfl

private lemma abs_integral_coord_le_norm_psiOp {n l : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n)}
    {q : ℝ → EuclideanSpace ℝ (Fin l)} {τ θ : ℝ}
    (hτ : 0 ≤ τ) (hτθ : τ ≤ θ) (hθ : θ ≤ 2) (hf : IsRegularField f Set.univ)
    (hsol : IsCauchySolOn f Set.univ 0 2 0 0)
    (hamat : ∀ t ∈ Set.Icc 0 2, amat f Set.univ 0 2 0 t = 0)
    (hdq : ContinuousOn (fun s ↦ (dmat f Set.univ 0 2 0 s).toEuclideanLin (q s)) (Set.Icc τ θ))
    (i : Fin n) :
    |∫ s in τ..θ, (dmat f Set.univ 0 2 0 s).toEuclideanLin (q s) i| ≤
      ‖psiOp f Set.univ 0 2 0 τ θ q‖ := by
  have hpsi := psiOp_eq_integral_dmat_of_amat_eq_zero (q := q) (by norm_num) hτ hτθ hθ hf
    (contDiffOn_zero_param l).continuousOn ⟨0, hsol⟩ hamat
  have hproj := (eProj n i).intervalIntegral_comp_comm
    (hdq.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hτθ)
  have hcoord : (psiOp f Set.univ 0 2 0 τ θ q) i =
      ∫ s in τ..θ, (dmat f Set.univ 0 2 0 s).toEuclideanLin (q s) i := by
    change eProj n i (psiOp f Set.univ 0 2 0 τ θ q) = _
    rw [hpsi, ← hproj]; rfl
  have hle := PiLp.norm_apply_le (psiOp f Set.univ 0 2 0 τ θ q) i
  rwa [Real.norm_eq_abs, hcoord] at hle

private lemma hasZeroAsympOrder_sq_sub_one :
    HasZeroAsympOrder (fun t : ℝ ↦ (t - 1) ^ 2) 1 2 1 (Set.Icc 0 2) := by
  rw [hasZeroAsympOrder_iff]
  refine (Asymptotics.isLittleO_zero _ _).congr'
    (Filter.Eventually.of_forall fun s ↦ ?_) Filter.EventuallyEq.rfl
  dsimp; ring

private lemma interiorZeros_sq_sub_one :
    interiorZeros (fun t : ℝ ↦ (t - 1) ^ 2) 2 = {1} := by
  ext t
  simp only [mem_interiorZeros_iff, Set.mem_Ioo, Set.mem_singleton_iff, sq_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by linarith, by linarith⟩, h⟩⟩

private lemma partition_sq_sub_one_spec {g : ℝ → ℝ} {c : ℕ} {τ : Fin (c + 2) → ℝ}
    (hg : g = fun t ↦ (t - 1) ^ 2) (hc : c = zeroPartitionCount g 2)
    (hτ : ∀ j, τ j = zeroPartition g 2 (j.cast (by rw [hc]))) :
    c = 1 ∧ Set.range τ = {0, 1, 2} ∧
      ∀ k : Fin (c + 1),
        (k.val = 0 ∧ τ k.castSucc = 0 ∧ τ k.succ = 1) ∨
        (k.val = 1 ∧ τ k.castSucc = 1 ∧ τ k.succ = 2) := by
  subst hg; subst hc
  have hτ_eq : τ = zeroPartition (fun t : ℝ ↦ (t - 1) ^ 2) 2 := funext fun j ↦ by rw [hτ]; rfl
  rw [hτ_eq]
  have hcnt : zeroPartitionCount (fun t : ℝ ↦ (t - 1) ^ 2) 2 = 1 := by
    rw [zeroPartitionCount_def, interiorZeros_sq_sub_one, Set.ncard_singleton]
  have hfin : (interiorZeros (fun t : ℝ ↦ (t - 1) ^ 2) 2).Finite := by
    rw [interiorZeros_sq_sub_one]; exact Set.finite_singleton 1
  refine ⟨hcnt, ?_, fun k ↦ ?_⟩
  · rw [range_zeroPartition hfin, interiorZeros_sq_sub_one]
    ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · have hmid : ∀ j : Fin (zeroPartitionCount (fun t : ℝ ↦ (t - 1) ^ 2) 2 + 2),
        j.val = 1 → zeroPartition (fun t : ℝ ↦ (t - 1) ^ 2) 2 j = 1 := fun j hj1 ↦ by
      have hmem := zeroPartition_mem_interiorZeros hfin (j := j)
        (by intro h0; rw [h0] at hj1; simp at hj1)
        (by intro hl; rw [hl] at hj1; simp [hcnt] at hj1)
      rwa [interiorZeros_sq_sub_one, Set.mem_singleton_iff] at hmem
    have hklt : k.val < 2 := by have := k.isLt; omega
    rcases (by omega : k.val = 0 ∨ k.val = 1) with hk0 | hk1
    · refine Or.inl ⟨hk0, ?_, hmid k.succ (by simp [hk0])⟩
      have hc0 : k.castSucc = 0 := Fin.ext (by simp [hk0])
      rw [hc0, zeroPartition_zero]
    · refine Or.inr ⟨hk1, hmid k.castSucc (by simp [hk1]), ?_⟩
      have hcl : k.succ = Fin.last _ := Fin.ext (by simp [hk1, hcnt])
      rw [hcl, zeroPartition_last]

private lemma toLp_fin2_eq_single (a b : ℝ) :
    WithLp.toLp 2 ![a, b] =
      a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

private lemma norm_toLp_zero_fst (y : ℝ) :
    ‖(WithLp.toLp 2 ![0, y] : EuclideanSpace ℝ (Fin 2))‖ = |y| := by
  have h : (WithLp.toLp 2 ![0, y] : EuclideanSpace ℝ (Fin 2)) =
      EuclideanSpace.single (1 : Fin 2) y := by
    ext i; fin_cases i <;> simp [EuclideanSpace.single]
  rw [h, PiLp.norm_single, Real.norm_eq_abs]

private lemma norm_toLp_zero_snd (x : ℝ) :
    ‖(WithLp.toLp 2 ![x, 0] : EuclideanSpace ℝ (Fin 2))‖ = |x| := by
  have h : (WithLp.toLp 2 ![x, 0] : EuclideanSpace ℝ (Fin 2)) =
      EuclideanSpace.single (0 : Fin 2) x := by
    ext i; fin_cases i <;> simp [EuclideanSpace.single]
  rw [h, PiLp.norm_single, Real.norm_eq_abs]

private lemma norm_toLp_fin1 (x : ℝ) :
    ‖(WithLp.toLp 2 ![x] : EuclideanSpace ℝ (Fin 1))‖ = |x| := by
  have h : (WithLp.toLp 2 ![x] : EuclideanSpace ℝ (Fin 1)) =
      EuclideanSpace.single (0 : Fin 1) x := by
    ext i; fin_cases i; simp [EuclideanSpace.single]
  rw [h, PiLp.norm_single, Real.norm_eq_abs]

private lemma integral_sq_sub_one (a b : ℝ) :
    ∫ t in a..b, (t - 1) ^ 2 = ((b - 1) ^ 3 - (a - 1) ^ 3) / 3 := by
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 3 / 3) ((t - 1) ^ 2) t := fun t _ ↦
    ((((hasDerivAt_id t).sub_const 1).pow 3).div_const 3).congr_deriv (by dsimp only [id]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_id.sub continuous_const).pow 2).intervalIntegrable _ _)]
  ring

private lemma integral_sub_one (a b : ℝ) :
    ∫ t in a..b, (t - 1) = ((b - 1) ^ 2 - (a - 1) ^ 2) / 2 := by
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2 / 2) (t - 1) t := fun t _ ↦
    ((((hasDerivAt_id t).sub_const 1).pow 2).div_const 2).congr_deriv (by dsimp only [id]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.sub continuous_const).intervalIntegrable _ _)]
  ring

/-! ### Benchmark 1: Square Nonlinear ODE with Interior Multiplicity-2 Singularity -/

/-- Nonlinear square benchmark ODE field $(t, x, p) \mapsto ((t - 1)^2 p_0,\; p_1 + x_0^2)$ on
$\mathbb{R} \times \mathbb{R}^2 \times \mathbb{R}^2$ exhibiting an interior multiplicity-2
parameter-Jacobian zero at $t = 1$. -/
@[nolint defsWithUnderscore]
noncomputable def benchmarkFieldK
    (z : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(z.1 - 1) ^ 2 * z.2.2 0, z.2.2 1 + (z.2.1 0) ^ 2]

/-- Definitional unfolding of `Papers.arxiv_2512_22053.benchmarkFieldK`. -/
theorem benchmarkFieldK_def (z : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    benchmarkFieldK z = WithLp.toLp 2 ![(z.1 - 1) ^ 2 * z.2.2 0, z.2.2 1 + (z.2.1 0) ^ 2] := by
  rfl

private lemma contDiff_benchmarkFieldK : ContDiff ℝ 2 benchmarkFieldK := by
  have heq : benchmarkFieldK = fun z ↦
      ((z.1 - 1) ^ 2 * eProj 2 0 z.2.2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (eProj 2 1 z.2.2 + (eProj 2 0 z.2.1) ^ 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext z i; rw [benchmarkFieldK_def, toLp_fin2_eq_single]; rfl
  rw [heq]
  have hp0 : ContDiff ℝ 2
      (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ eProj 2 0 z.2.2) :=
    (eProj 2 0).contDiff.comp (contDiff_snd.comp contDiff_snd)
  have hp1 : ContDiff ℝ 2
      (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ eProj 2 1 z.2.2) :=
    (eProj 2 1).contDiff.comp (contDiff_snd.comp contDiff_snd)
  have hx0 : ContDiff ℝ 2
      (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ eProj 2 0 z.2.1) :=
    (eProj 2 0).contDiff.comp (contDiff_fst.comp contDiff_snd)
  exact (((contDiff_fst.sub contDiff_const).pow 2).mul hp0 |>.smul contDiff_const).add
    ((hp1.add (hx0.pow 2)).smul contDiff_const)

/-- Regularity of `benchmarkFieldK` on `Set.univ`. -/
theorem isRegularField_benchmarkFieldK : IsRegularField benchmarkFieldK Set.univ :=
  (isRegularField_univ_and_dfdp_contDiffOn contDiff_benchmarkFieldK).1

/-- Entrywise `C¹` regularity of `dfdpMatrix benchmarkFieldK` on `Set.univ`. -/
theorem contDiffOn_dfdpMatrix_benchmarkFieldK :
    ∀ i j, ContDiffOn ℝ 1 (fun z ↦ dfdpMatrix benchmarkFieldK z i j) Set.univ :=
  (isRegularField_univ_and_dfdp_contDiffOn contDiff_benchmarkFieldK).2

private lemma sol_and_amat_benchmarkFieldK :
    IsCauchySolOn benchmarkFieldK Set.univ 0 2 0 0 ∧
      ∀ t ∈ Set.Icc 0 2, amat benchmarkFieldK Set.univ 0 2 0 t = 0 :=
  isCauchySolOn_and_amat_zero_of_quad_snd isRegularField_benchmarkFieldK fun t y ↦ by
    ext i; fin_cases i <;> simp [benchmarkFieldK_def, EuclideanSpace.single]

private lemma dmat_toEuclideanLin_benchmarkFieldK (t : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    (dmat benchmarkFieldK Set.univ 0 2 0 t).toEuclideanLin u =
      WithLp.toLp 2 ![(t - 1) ^ 2 * u 0, u 1] := by
  rw [dmat_def, toEuclideanLin_dfdpMatrix]; dsimp only [Pi.zero_apply]
  let x := cauchySol benchmarkFieldK Set.univ 0 2 0 t
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((t - 1) ^ 2 • (eProj 2 0).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) +
      (eProj 2 1).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hfd : HasFDerivAt (fun q ↦ benchmarkFieldK (t, x, q)) L 0 := by
    have heq : (fun q ↦ benchmarkFieldK (t, x, q)) =
        fun q ↦ L q + (x 0) ^ 2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext q i; fin_cases i <;> simp [benchmarkFieldK_def, L, EuclideanSpace.single]
    rw [heq]; exact L.hasFDerivAt.add_const _
  rw [hfd.fderiv]; ext i; fin_cases i <;> simp [L, EuclideanSpace.single]

private lemma det_dmat_benchmarkFieldK (t : ℝ) :
    (dmat benchmarkFieldK Set.univ 0 2 0 t).det = (t - 1) ^ 2 := by
  have hent : ∀ i j : Fin 2, dmat benchmarkFieldK Set.univ 0 2 0 t i j =
      (WithLp.toLp 2 ![(t - 1) ^ 2 * (EuclideanSpace.single j (1 : ℝ)) 0,
        (EuclideanSpace.single j (1 : ℝ)) 1] : EuclideanSpace ℝ (Fin 2)) i := fun i j ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i)
      (dmat_toEuclideanLin_benchmarkFieldK t (EuclideanSpace.single j 1))
    simpa [Matrix.toLpLin_apply, EuclideanSpace.single, Matrix.mulVec_single_one] using h
  rw [Matrix.det_fin_two, hent 0 0, hent 0 1, hent 1 1]
  simp [EuclideanSpace.single]

private lemma partition_benchmarkFieldK_spec :
    thetaKCount benchmarkFieldK Set.univ 0 2 0 = 1 ∧
      Set.range (tauK benchmarkFieldK Set.univ 0 2 0) = {0, 1, 2} ∧
      ∀ k : Fin (thetaKCount benchmarkFieldK Set.univ 0 2 0 + 1),
        (k.val = 0 ∧ tauK benchmarkFieldK Set.univ 0 2 0 k.castSucc = 0 ∧
          tauK benchmarkFieldK Set.univ 0 2 0 k.succ = 1) ∨
        (k.val = 1 ∧ tauK benchmarkFieldK Set.univ 0 2 0 k.castSucc = 1 ∧
          tauK benchmarkFieldK Set.univ 0 2 0 k.succ = 2) :=
  partition_sq_sub_one_spec (funext det_dmat_benchmarkFieldK)
    (thetaKCount_def benchmarkFieldK Set.univ 0 2 0) (tauK_apply benchmarkFieldK Set.univ 0 2 0)

/-- Membership of `benchmarkFieldK` at `p₀ = 0` on `[0, 2]` in `InClassK`. -/
theorem inClassK_benchmarkFieldK : InClassK benchmarkFieldK Set.univ 0 2 0 := by
  rw [inClassK_iff]
  intro τ _ hdet
  rw [det_dmat_benchmarkFieldK, sq_eq_zero_iff, sub_eq_zero] at hdet
  subst hdet
  refine ⟨2, 1, one_ne_zero, by norm_num, ?_⟩
  rw [hasZeroAsympOrder_iff]
  exact (hasZeroAsympOrder_iff.mp hasZeroAsympOrder_sq_sub_one).congr
    (fun s ↦ by rw [det_dmat_benchmarkFieldK]) fun _ ↦ rfl

/-- Non-membership of `benchmarkFieldK` at `p₀ = 0` on `[0, 2]` in `InClassH`, confirming that
`InClassH` is strictly smaller than `InClassK` in the square case `l = n`. -/
theorem not_inClassH_benchmarkFieldK : ¬ InClassH benchmarkFieldK Set.univ 0 2 0 := by
  intro hH
  have h01 : (dmat benchmarkFieldK Set.univ 0 2 0 1).det = 0 := by
    rw [det_dmat_benchmarkFieldK]; ring
  obtain ⟨h, hh, hasymp1⟩ := (inClassH_iff_simple_zero_dmat (by norm_num)
    isRegularField_benchmarkFieldK contDiffOn_dfdpMatrix_benchmarkFieldK (contDiffOn_zero_param 2)
    ⟨0, sol_and_amat_benchmarkFieldK.1⟩ |>.mp hH) 1 (by norm_num) h01
  have hnu1 := nuAt_unique (by norm_num) (by norm_num) h01 hh hasymp1
  have hasymp2 : HasZeroAsympOrder (fun t ↦ (dmat benchmarkFieldK Set.univ 0 2 0 t).det)
      1 2 1 (Set.Icc 0 2) := by
    rw [hasZeroAsympOrder_iff]
    exact (hasZeroAsympOrder_iff.mp hasZeroAsympOrder_sq_sub_one).congr
      (fun s ↦ by rw [det_dmat_benchmarkFieldK]) fun _ ↦ rfl
  have hnu2 := nuAt_unique (by norm_num) (by norm_num) h01 one_ne_zero hasymp2
  omega

/-- The interior zero count `thetaKCount` for `benchmarkFieldK` at `p₀ = 0` on `[0, 2]` is `1`. -/
theorem thetaKCount_benchmarkFieldK : thetaKCount benchmarkFieldK Set.univ 0 2 0 = 1 :=
  partition_benchmarkFieldK_spec.1

/-- The observation partition set `thetaK` for `benchmarkFieldK` at `p₀ = 0` on `[0, 2]` equals
`{0, 1, 2}`. -/
theorem thetaK_benchmarkFieldK : thetaK benchmarkFieldK Set.univ 0 2 0 = {0, 1, 2} := by
  rw [thetaK_def]; exact partition_benchmarkFieldK_spec.2.1

/-- Explicit nontrivial perturbation family $p_c(t) = (0, c(t - 1)^2)$ for `benchmarkFieldK`. -/
@[nolint defsWithUnderscore]
noncomputable def benchmarkParamK (c : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, c * (t - 1) ^ 2]

/-- Definitional unfolding of `Papers.arxiv_2512_22053.benchmarkParamK`. -/
theorem benchmarkParamK_def (c t : ℝ) :
    benchmarkParamK c t = WithLp.toLp 2 ![0, c * (t - 1) ^ 2] := by rfl

private lemma isCauchySolOn_benchmarkParamK (c : ℝ) :
    IsCauchySolOn benchmarkFieldK Set.univ 0 2 (benchmarkParamK c)
      (fun t ↦ WithLp.toLp 2 ![0, c * ((t - 1) ^ 3 + 1) / 3]) := by
  rw [isCauchySolOn_iff]
  refine ⟨by ext i; fin_cases i <;> norm_num, fun _ _ ↦ Set.mem_univ _, fun t _ ↦ ?_⟩
  have heq : (fun s : ℝ ↦ (WithLp.toLp 2 ![0, c * ((s - 1) ^ 3 + 1) / 3] :
      EuclideanSpace ℝ (Fin 2))) =
      fun s ↦ (c * ((s - 1) ^ 3 + 1) / 3) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext s i; fin_cases i <;> simp [EuclideanSpace.single]
  have hrhs : benchmarkFieldK (t, WithLp.toLp 2 ![0, c * ((t - 1) ^ 3 + 1) / 3],
      benchmarkParamK c t) =
      (c * (t - 1) ^ 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [benchmarkFieldK_def, benchmarkParamK_def, EuclideanSpace.single]
  rw [heq, hrhs]
  have hd : HasDerivAt (fun s : ℝ ↦ c * ((s - 1) ^ 3 + 1) / 3) (c * (t - 1) ^ 2) t :=
    (((((hasDerivAt_id t).sub_const 1).pow 3).add_const 1).const_mul c |>.div_const 3).congr_deriv
      (by dsimp only [id]; ring)
  exact (hd.smul_const _).hasDerivWithinAt

private lemma contDiffOn_benchmarkParamK (c : ℝ) :
    ContDiffOn ℝ 1 (benchmarkParamK c) (Set.Icc 0 2) := by
  have heq : benchmarkParamK c = fun t ↦
      (c * (t - 1) ^ 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext t i; fin_cases i <;> simp [benchmarkParamK_def, EuclideanSpace.single]
  rw [heq]
  exact (contDiffOn_const.mul ((contDiffOn_id.sub contDiffOn_const).pow 2)).smul contDiffOn_const

private lemma supNormOn_benchmarkParamK_Icc (c : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 2) (hend : a = 0 ∨ b = 2) :
    supNormOn a b (benchmarkParamK c) = |c| := by
  have hcont : ContinuousOn (benchmarkParamK c) (Set.Icc a b) :=
    (contDiffOn_benchmarkParamK c).continuousOn.mono (Set.Icc_subset_Icc ha hb)
  refine le_antisymm ((supNormOn_le_iff hab hcont |c|).mpr fun t ht ↦ ?_) ?_
  · rw [benchmarkParamK_def, norm_toLp_zero_fst, abs_mul, abs_of_nonneg (sq_nonneg (t - 1))]
    have hsq : (t - 1) ^ 2 ≤ 1 := by nlinarith [ha.trans ht.1, ht.2.trans hb]
    nlinarith [abs_nonneg c]
  · rcases hend with rfl | rfl
    · have h0 := norm_le_supNormOn (Set.left_mem_Icc.mpr hab) hcont
      rw [benchmarkParamK_def, norm_toLp_zero_fst] at h0; norm_num at h0; exact h0
    · have h2 := norm_le_supNormOn (Set.right_mem_Icc.mpr hab) hcont
      rw [benchmarkParamK_def, norm_toLp_zero_fst] at h2; norm_num at h2; exact h2

/-- Supremum norm of `benchmarkParamK c - 0` on `[0, 2]` equals `|c|`. -/
theorem supNormOn_benchmarkParamK (c : ℝ) :
    supNormOn 0 2 (fun t ↦ benchmarkParamK c t - (0 : ℝ → EuclideanSpace ℝ (Fin 2)) t) = |c| := by
  simpa only [Pi.zero_apply, sub_zero] using
    supNormOn_benchmarkParamK_Icc c le_rfl (by norm_num) le_rfl (Or.inl rfl)

/-- For every `c ≠ 0`, `benchmarkParamK c` is nonzero. -/
theorem benchmarkParamK_ne_zero {c : ℝ} (hc : c ≠ 0) : benchmarkParamK c ≠ 0 := by
  intro h0
  have h := supNormOn_benchmarkParamK c
  rw [h0] at h
  simp only [sub_self, show (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2))) = 0 from rfl,
    supNormOn_zero] at h
  exact hc (abs_eq_zero.mp h.symm)

/-- Every perturbation `benchmarkParamK c` belongs to `classPK` for `benchmarkFieldK` at `p₀ = 0`
on `[0, 2]` with explicit positive subinterval constants `(1/3, 1, 1, 1)`. -/
theorem mem_classPK_benchmarkParamK (c : ℝ) :
    benchmarkParamK c ∈ classPK benchmarkFieldK Set.univ 0 2 0
      (fun _ ↦ 1 / 3) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) := by
  rw [mem_classPK_iff]
  refine ⟨⟨_, isCauchySolOn_benchmarkParamK c⟩, fun k ↦ ?_⟩
  have hnu1 : nuAt benchmarkFieldK Set.univ 0 2 0 1 = 2 := by
    refine nuAt_unique (by norm_num) (by norm_num) (by rw [det_dmat_benchmarkFieldK]; ring)
      one_ne_zero ?_
    rw [hasZeroAsympOrder_iff]
    exact (hasZeroAsympOrder_iff.mp hasZeroAsympOrder_sq_sub_one).congr
      (fun s ↦ by rw [det_dmat_benchmarkFieldK]) fun _ ↦ rfl
  have hd_eq : ∀ t, (dmat benchmarkFieldK Set.univ 0 2 0 t).toEuclideanLin
      (benchmarkParamK c t) = benchmarkParamK c t := fun t ↦ by
    rw [dmat_toEuclideanLin_benchmarkFieldK, benchmarkParamK_def]
    ext i; fin_cases i <;> simp
  have hl1 : ∀ a b : ℝ, l1NormOn a b (benchmarkParamK c) =
      |c| * (((b - 1) ^ 3 - (a - 1) ^ 3) / 3) := fun a b ↦ by
    rw [l1NormOn_def, ← integral_sq_sub_one, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun (t : ℝ) _ ↦ by
      rw [benchmarkParamK_def, norm_toLp_zero_fst, abs_mul, abs_of_nonneg (sq_nonneg (t - 1))]
  have hpsi_ge : ∀ τ θ : ℝ, 0 ≤ τ → τ ≤ θ → θ ≤ 2 →
      |c| * (((θ - 1) ^ 3 - (τ - 1) ^ 3) / 3) ≤
        ‖psiOp benchmarkFieldK Set.univ 0 2 0 τ θ (benchmarkParamK c)‖ := by
    intro τ θ hτ hτθ hθ
    have hge := abs_integral_coord_le_norm_psiOp (q := benchmarkParamK c) hτ hτθ hθ
      isRegularField_benchmarkFieldK sol_and_amat_benchmarkFieldK.1 sol_and_amat_benchmarkFieldK.2
      (by simpa only [hd_eq] using
        (contDiffOn_benchmarkParamK c).continuousOn.mono (Set.Icc_subset_Icc hτ hθ)) 1
    have hint : (∫ s in τ..θ,
        (dmat benchmarkFieldK Set.univ 0 2 0 s).toEuclideanLin (benchmarkParamK c s) 1) =
        c * (((θ - 1) ^ 3 - (τ - 1) ^ 3) / 3) := by
      rw [← integral_sq_sub_one, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by rw [hd_eq, benchmarkParamK_def]; simp
    have hint_nn : 0 ≤ ((θ - 1) ^ 3 - (τ - 1) ^ 3) / 3 := by
      rw [← integral_sq_sub_one]
      exact intervalIntegral.integral_nonneg hτθ fun s _ ↦ sq_nonneg _
    rwa [hint, abs_mul, abs_of_nonneg hint_nn] at hge
  rw [inKInterval_iff]
  simp only [Pi.zero_apply, sub_zero]
  rcases partition_benchmarkFieldK_spec.2.2 k with ⟨_, hτ, hθ⟩ | ⟨_, hτ, hθ⟩
  · have hmax : max (varthetaK benchmarkFieldK Set.univ 0 2 0 k.castSucc)
        (varthetaK benchmarkFieldK Set.univ 0 2 0 k.succ) = 2 := by
      rw [varthetaK_apply, varthetaK_apply, hτ, hθ,
        nuAt_eq_zero_of_ne_zero (by rw [det_dmat_benchmarkFieldK]; norm_num), hnu1]; rfl
    rw [hτ, hθ, hmax]
    refine ⟨contDiffOn_benchmarkParamK c, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · rw [supNormOn_benchmarkParamK_Icc c le_rfl zero_le_one (by norm_num) (Or.inl rfl), hl1]
      linarith
    · rw [one_mul, l1NormOn_congr (fun t _ ↦ hd_eq t), hl1]
      exact hpsi_ge 0 1 le_rfl zero_le_one (by norm_num)
    · refine Or.inr (Or.inl ⟨rfl, by rw [det_dmat_benchmarkFieldK]; norm_num,
        by rw [det_dmat_benchmarkFieldK]; ring, one_pos, one_pos, fun t _ ↦ ?_⟩)
      rw [hd_eq, benchmarkParamK_def, norm_toLp_zero_fst,
        supNormOn_benchmarkParamK_Icc c le_rfl zero_le_one (by norm_num) (Or.inl rfl),
        abs_mul, abs_of_nonneg (sq_nonneg (t - 1))]
      exact le_of_eq (by ring)
  · have hmax : max (varthetaK benchmarkFieldK Set.univ 0 2 0 k.castSucc)
        (varthetaK benchmarkFieldK Set.univ 0 2 0 k.succ) = 2 := by
      rw [varthetaK_apply, varthetaK_apply, hτ, hθ, hnu1,
        nuAt_eq_zero_of_ne_zero (by rw [det_dmat_benchmarkFieldK]; norm_num)]; rfl
    rw [hτ, hθ, hmax]
    refine ⟨contDiffOn_benchmarkParamK c, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · rw [supNormOn_benchmarkParamK_Icc c zero_le_one (by norm_num) le_rfl (Or.inr rfl), hl1]
      linarith
    · rw [one_mul, l1NormOn_congr (fun t _ ↦ hd_eq t), hl1]
      exact hpsi_ge 1 2 zero_le_one (by norm_num) le_rfl
    · refine Or.inr (Or.inr (Or.inl ⟨rfl, by rw [det_dmat_benchmarkFieldK]; ring,
        by rw [det_dmat_benchmarkFieldK]; norm_num, one_pos, one_pos, fun t _ ↦ ?_⟩))
      rw [hd_eq, benchmarkParamK_def, norm_toLp_zero_fst,
        supNormOn_benchmarkParamK_Icc c zero_le_one (by norm_num) le_rfl (Or.inr rfl),
        abs_mul, abs_of_nonneg (sq_nonneg (t - 1))]
      exact le_of_eq (by ring)

/-- Local parametric identifiability of `benchmarkFieldK` at `p₀ = 0` on `[0, 2]` in `classPK`
from observations on `thetaK = {0, 1, 2}`. -/
theorem isLocallyIdentifiable_benchmarkFieldK :
    IsLocallyIdentifiable benchmarkFieldK Set.univ 0 2
      (classPK benchmarkFieldK Set.univ 0 2 0
        (fun _ ↦ 1 / 3) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1))
      (thetaK benchmarkFieldK Set.univ 0 2 0) 0 :=
  isLocallyIdentifiable_classPK (by norm_num) isRegularField_benchmarkFieldK
    contDiffOn_dfdpMatrix_benchmarkFieldK (contDiffOn_zero_param 2)
    ⟨0, sol_and_amat_benchmarkFieldK.1⟩ inClassK_benchmarkFieldK (fun _ ↦ by norm_num)
    (fun _ ↦ one_pos) (fun _ ↦ one_pos) (fun _ ↦ one_pos)

/-! ### Benchmark 2: Strictly Rectangular Nonlinear ODE (`l = 1 < n = 2`) -/

/-- Strictly rectangular nonlinear benchmark ODE field $(t, x, p) \mapsto ((t - 1) p_0,\; x_0^2)$
on $\mathbb{R} \times \mathbb{R}^2 \times \mathbb{R}^1$ (`l = 1 < n = 2`) with an interior
second-order Gram determinant zero at $t = 1$. -/
@[nolint defsWithUnderscore]
noncomputable def benchmarkFieldH
    (z : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(z.1 - 1) * z.2.2 0, (z.2.1 0) ^ 2]

/-- Definitional unfolding of `Papers.arxiv_2512_22053.benchmarkFieldH`. -/
theorem benchmarkFieldH_def (z : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    benchmarkFieldH z = WithLp.toLp 2 ![(z.1 - 1) * z.2.2 0, (z.2.1 0) ^ 2] := by rfl

private lemma contDiff_benchmarkFieldH : ContDiff ℝ 2 benchmarkFieldH := by
  have heq : benchmarkFieldH = fun z ↦
      ((z.1 - 1) * eProj 1 0 z.2.2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      ((eProj 2 0 z.2.1) ^ 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext z i; rw [benchmarkFieldH_def, toLp_fin2_eq_single]; rfl
  rw [heq]
  have hp0 : ContDiff ℝ 2
      (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦ eProj 1 0 z.2.2) :=
    (eProj 1 0).contDiff.comp (contDiff_snd.comp contDiff_snd)
  have hx0 : ContDiff ℝ 2
      (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦ eProj 2 0 z.2.1) :=
    (eProj 2 0).contDiff.comp (contDiff_fst.comp contDiff_snd)
  exact (((contDiff_fst.sub contDiff_const).mul hp0).smul contDiff_const).add
    ((hx0.pow 2).smul contDiff_const)

/-- Regularity of `benchmarkFieldH` on `Set.univ`. -/
theorem isRegularField_benchmarkFieldH : IsRegularField benchmarkFieldH Set.univ :=
  (isRegularField_univ_and_dfdp_contDiffOn contDiff_benchmarkFieldH).1

/-- Entrywise `C¹` regularity of `dfdpMatrix benchmarkFieldH` on `Set.univ`. -/
theorem contDiffOn_dfdpMatrix_benchmarkFieldH :
    ∀ i j, ContDiffOn ℝ 1 (fun z ↦ dfdpMatrix benchmarkFieldH z i j) Set.univ :=
  (isRegularField_univ_and_dfdp_contDiffOn contDiff_benchmarkFieldH).2

private lemma sol_and_amat_benchmarkFieldH :
    IsCauchySolOn benchmarkFieldH Set.univ 0 2 0 0 ∧
      ∀ t ∈ Set.Icc 0 2, amat benchmarkFieldH Set.univ 0 2 0 t = 0 :=
  isCauchySolOn_and_amat_zero_of_quad_snd isRegularField_benchmarkFieldH fun t y ↦ by
    ext i; fin_cases i <;> simp [benchmarkFieldH_def, EuclideanSpace.single]

private lemma dmat_toEuclideanLin_benchmarkFieldH (t : ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    (dmat benchmarkFieldH Set.univ 0 2 0 t).toEuclideanLin u =
      WithLp.toLp 2 ![(t - 1) * u 0, 0] := by
  rw [dmat_def, toEuclideanLin_dfdpMatrix]; dsimp only [Pi.zero_apply]
  let x := cauchySol benchmarkFieldH Set.univ 0 2 0 t
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (t - 1) • (eProj 1 0).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hfd : HasFDerivAt (fun q ↦ benchmarkFieldH (t, x, q)) L 0 := by
    have heq : (fun q ↦ benchmarkFieldH (t, x, q)) =
        fun q ↦ L q + (x 0) ^ 2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext q i; fin_cases i <;> simp [benchmarkFieldH_def, L, EuclideanSpace.single]
    rw [heq]; exact L.hasFDerivAt.add_const _
  rw [hfd.fderiv]; ext i; fin_cases i <;> simp [L, EuclideanSpace.single]

private lemma det_bmat_benchmarkFieldH (t : ℝ) :
    (bmat benchmarkFieldH Set.univ 0 2 0 t).det = (t - 1) ^ 2 := by
  have hent : ∀ i : Fin 2, dmat benchmarkFieldH Set.univ 0 2 0 t i 0 =
      (WithLp.toLp 2 ![(t - 1) * (1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) i := fun i ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i)
      (dmat_toEuclideanLin_benchmarkFieldH t (EuclideanSpace.single 0 1))
    simpa [Matrix.toLpLin_apply, EuclideanSpace.single, Matrix.mulVec_single_one] using h
  rw [Matrix.det_fin_one, bmat_def, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.transpose_apply, hent 0, hent 1]; simp; ring

private lemma partition_benchmarkFieldH_spec :
    thetaHCount benchmarkFieldH Set.univ 0 2 0 = 1 ∧
      Set.range (tauH benchmarkFieldH Set.univ 0 2 0) = {0, 1, 2} ∧
      ∀ k : Fin (thetaHCount benchmarkFieldH Set.univ 0 2 0 + 1),
        (k.val = 0 ∧ tauH benchmarkFieldH Set.univ 0 2 0 k.castSucc = 0 ∧
          tauH benchmarkFieldH Set.univ 0 2 0 k.succ = 1) ∨
        (k.val = 1 ∧ tauH benchmarkFieldH Set.univ 0 2 0 k.castSucc = 1 ∧
          tauH benchmarkFieldH Set.univ 0 2 0 k.succ = 2) :=
  partition_sq_sub_one_spec (funext det_bmat_benchmarkFieldH)
    (thetaHCount_def benchmarkFieldH Set.univ 0 2 0) (tauH_apply benchmarkFieldH Set.univ 0 2 0)

/-- Membership of `benchmarkFieldH` at `p₀ = 0` on `[0, 2]` in `InClassH`. -/
theorem inClassH_benchmarkFieldH : InClassH benchmarkFieldH Set.univ 0 2 0 := by
  rw [inClassH_iff]
  intro τ _ hdet
  rw [det_bmat_benchmarkFieldH, sq_eq_zero_iff, sub_eq_zero] at hdet
  subst hdet
  refine ⟨1, one_pos, ?_⟩
  rw [one_pow, hasZeroAsympOrder_iff]
  exact (hasZeroAsympOrder_iff.mp hasZeroAsympOrder_sq_sub_one).congr
    (fun s ↦ by rw [det_bmat_benchmarkFieldH]) fun _ ↦ rfl

/-- The interior Gram zero count `thetaHCount` for `benchmarkFieldH` at `p₀ = 0` on `[0, 2]`
equals `1`. -/
theorem thetaHCount_benchmarkFieldH : thetaHCount benchmarkFieldH Set.univ 0 2 0 = 1 :=
  partition_benchmarkFieldH_spec.1

/-- The observation partition set `thetaH` for `benchmarkFieldH` at `p₀ = 0` on `[0, 2]` equals
`{0, 1, 2}`. -/
theorem thetaH_benchmarkFieldH : thetaH benchmarkFieldH Set.univ 0 2 0 = {0, 1, 2} := by
  rw [thetaH_def]; exact partition_benchmarkFieldH_spec.2.1

/-- Explicit constant perturbation family $p_c(t) = (c)$ for `benchmarkFieldH`. -/
@[nolint defsWithUnderscore]
noncomputable def benchmarkParamH (c : ℝ) (_ : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![c]

/-- Definitional unfolding of `Papers.arxiv_2512_22053.benchmarkParamH`. -/
theorem benchmarkParamH_def (c t : ℝ) : benchmarkParamH c t = WithLp.toLp 2 ![c] := by rfl

private lemma isCauchySolOn_benchmarkParamH (c : ℝ) :
    IsCauchySolOn benchmarkFieldH Set.univ 0 2 (benchmarkParamH c)
      (fun t ↦ WithLp.toLp 2
        ![c * (t ^ 2 / 2 - t), c ^ 2 * (t ^ 5 / 20 - t ^ 4 / 4 + t ^ 3 / 3)]) := by
  rw [isCauchySolOn_iff]
  refine ⟨by ext i; fin_cases i <;> norm_num, fun _ _ ↦ Set.mem_univ _, fun t _ ↦ ?_⟩
  have heq : (fun s : ℝ ↦ (WithLp.toLp 2
      ![c * (s ^ 2 / 2 - s), c ^ 2 * (s ^ 5 / 20 - s ^ 4 / 4 + s ^ 3 / 3)] :
      EuclideanSpace ℝ (Fin 2))) =
      fun s ↦ (c * (s ^ 2 / 2 - s)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (c ^ 2 * (s ^ 5 / 20 - s ^ 4 / 4 + s ^ 3 / 3)) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext s i; rw [toLp_fin2_eq_single]
  have hrhs : benchmarkFieldH (t, WithLp.toLp 2
      ![c * (t ^ 2 / 2 - t), c ^ 2 * (t ^ 5 / 20 - t ^ 4 / 4 + t ^ 3 / 3)],
      benchmarkParamH c t) =
      ((t - 1) * c) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        ((c * (t ^ 2 / 2 - t)) ^ 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [benchmarkFieldH_def, benchmarkParamH_def, EuclideanSpace.single]
  rw [heq, hrhs]
  have hd0 : HasDerivAt (fun s : ℝ ↦ c * (s ^ 2 / 2 - s)) ((t - 1) * c) t :=
    ((((hasDerivAt_pow 2 t).div_const 2).sub (hasDerivAt_id t)).const_mul c).congr_deriv (by ring)
  have hd1 : HasDerivAt (fun s : ℝ ↦ c ^ 2 * (s ^ 5 / 20 - s ^ 4 / 4 + s ^ 3 / 3))
      ((c * (t ^ 2 / 2 - t)) ^ 2) t :=
    ((((((hasDerivAt_pow 5 t).div_const 20).sub ((hasDerivAt_pow 4 t).div_const 4)).add
      ((hasDerivAt_pow 3 t).div_const 3)).const_mul (c ^ 2))).congr_deriv (by ring)
  exact ((hd0.smul_const _).add (hd1.smul_const _)).hasDerivWithinAt

private lemma supNormOn_benchmarkParamH_Icc (c a b : ℝ) (hab : a ≤ b) :
    supNormOn a b (benchmarkParamH c) = |c| := by
  have hcont : ContinuousOn (benchmarkParamH c) (Set.Icc a b) := continuousOn_const
  refine le_antisymm
    ((supNormOn_le_iff hab hcont |c|).mpr fun t _ ↦ by rw [benchmarkParamH_def, norm_toLp_fin1])
    (by have h := norm_le_supNormOn (Set.left_mem_Icc.mpr hab) hcont
        rwa [benchmarkParamH_def, norm_toLp_fin1] at h)

/-- Supremum norm of `benchmarkParamH c - 0` on `[0, 2]` equals `|c|`. -/
theorem supNormOn_benchmarkParamH (c : ℝ) :
    supNormOn 0 2 (fun t ↦ benchmarkParamH c t - (0 : ℝ → EuclideanSpace ℝ (Fin 1)) t) = |c| := by
  simpa only [Pi.zero_apply, sub_zero] using
    supNormOn_benchmarkParamH_Icc c 0 2 (by norm_num)

/-- For every `c ≠ 0`, `benchmarkParamH c` is nonzero. -/
theorem benchmarkParamH_ne_zero {c : ℝ} (hc : c ≠ 0) : benchmarkParamH c ≠ 0 := by
  intro h0
  have h := supNormOn_benchmarkParamH c
  rw [h0] at h
  simp only [sub_self, show (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))) = 0 from rfl,
    supNormOn_zero] at h
  exact hc (abs_eq_zero.mp h.symm)

/-- Every constant perturbation `benchmarkParamH c` belongs to `classPH` for `benchmarkFieldH` at
`p₀ = 0` on `[0, 2]` with explicit positive subinterval constants `(1, 1, 1, 1)`. -/
theorem mem_classPH_benchmarkParamH (c : ℝ) :
    benchmarkParamH c ∈ classPH benchmarkFieldH Set.univ 0 2 0
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) := by
  rw [mem_classPH_iff]
  refine ⟨⟨_, isCauchySolOn_benchmarkParamH c⟩, fun k ↦ ?_⟩
  have hd_eq : ∀ t, (dmat benchmarkFieldH Set.univ 0 2 0 t).toEuclideanLin
      (benchmarkParamH c t) = WithLp.toLp 2 ![(t - 1) * c, 0] := fun t ↦ by
    rw [dmat_toEuclideanLin_benchmarkFieldH, benchmarkParamH_def]; rfl
  have hl1_p : ∀ a b : ℝ, l1NormOn a b (benchmarkParamH c) = (b - a) * |c| := fun a b ↦ by
    rw [l1NormOn_def, show (∫ t in a..b, ‖benchmarkParamH c t‖) = ∫ _ in a..b, |c| from
      intervalIntegral.integral_congr fun t _ ↦ by rw [benchmarkParamH_def, norm_toLp_fin1],
      intervalIntegral.integral_const, smul_eq_mul]
  have hpsi_coord : ∀ τ θ : ℝ, 0 ≤ τ → τ ≤ θ → θ ≤ 2 →
      |(c * (((θ - 1) ^ 2 - (τ - 1) ^ 2) / 2))| ≤
        ‖psiOp benchmarkFieldH Set.univ 0 2 0 τ θ (benchmarkParamH c)‖ := by
    intro τ θ hτ hτθ hθ
    have hcont_d : ContinuousOn
        (fun s ↦ (dmat benchmarkFieldH Set.univ 0 2 0 s).toEuclideanLin (benchmarkParamH c s))
        (Set.Icc τ θ) := by
      have heq : (fun s ↦ (dmat benchmarkFieldH Set.univ 0 2 0 s).toEuclideanLin
          (benchmarkParamH c s)) =
          fun s ↦ ((s - 1) * c) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
        ext s i; rw [hd_eq]; fin_cases i <;> simp [EuclideanSpace.single]
      rw [heq]; exact ((continuousOn_id.sub continuousOn_const).mul continuousOn_const).smul
        continuousOn_const
    have hge := abs_integral_coord_le_norm_psiOp hτ hτθ hθ isRegularField_benchmarkFieldH
      sol_and_amat_benchmarkFieldH.1 sol_and_amat_benchmarkFieldH.2 hcont_d 0
    have hint : (∫ s in τ..θ,
        (dmat benchmarkFieldH Set.univ 0 2 0 s).toEuclideanLin (benchmarkParamH c s) 0) =
        c * (((θ - 1) ^ 2 - (τ - 1) ^ 2) / 2) := by
      rw [← integral_sub_one, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by rw [hd_eq]; dsimp; ring
    rwa [hint] at hge
  rw [inHInterval_iff]
  simp only [Pi.zero_apply, sub_zero]
  rcases partition_benchmarkFieldH_spec.2.2 k with ⟨_, hτ, hθ⟩ | ⟨_, hτ, hθ⟩
  · rw [hτ, hθ]
    refine ⟨contDiffOn_const, one_pos, one_pos, ?_, ?_, ?_⟩
    · rw [supNormOn_benchmarkParamH_Icc c 0 1 zero_le_one, hl1_p]; linarith
    · have hl1_d : l1NormOn 0 1 (fun t ↦ (dmat benchmarkFieldH Set.univ 0 2 0 t).toEuclideanLin
          (benchmarkParamH c t)) = |c| / 2 := by
        rw [l1NormOn_def, show (∫ t in (0 : ℝ)..1,
            ‖(dmat benchmarkFieldH Set.univ 0 2 0 t).toEuclideanLin (benchmarkParamH c t)‖) =
            ∫ t in (0 : ℝ)..1, (-|c|) * (t - 1) from
          intervalIntegral.integral_congr fun t ht ↦ by
            rw [Set.uIcc_of_le zero_le_one] at ht
            rw [hd_eq, norm_toLp_zero_snd, abs_mul, abs_of_nonpos (by linarith [ht.2])]; ring,
          intervalIntegral.integral_const_mul, integral_sub_one]
        ring
      rw [one_mul, hl1_d]
      have hge := hpsi_coord 0 1 le_rfl zero_le_one (by norm_num)
      have habs : |c * (((1 - 1 : ℝ) ^ 2 - (0 - 1) ^ 2) / 2)| = |c| / 2 := by
        rw [show ((1 - 1 : ℝ) ^ 2 - (0 - 1) ^ 2) / 2 = -(1 / 2) by norm_num,
          mul_neg, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
      rwa [habs] at hge
    · refine Or.inr (Or.inl ⟨rfl, by rw [det_bmat_benchmarkFieldH]; norm_num,
        by rw [det_bmat_benchmarkFieldH]; ring, one_pos, one_pos, fun t ht ↦ ?_⟩)
      rw [hd_eq, norm_toLp_zero_snd, supNormOn_benchmarkParamH_Icc c 0 1 zero_le_one,
        abs_mul, abs_of_nonpos (by linarith [ht.2.2])]
      exact le_of_eq (by ring)
  · rw [hτ, hθ]
    refine ⟨contDiffOn_const, one_pos, one_pos, ?_, ?_, ?_⟩
    · rw [supNormOn_benchmarkParamH_Icc c 1 2 (by norm_num), hl1_p]; linarith
    · have hl1_d : l1NormOn 1 2 (fun t ↦ (dmat benchmarkFieldH Set.univ 0 2 0 t).toEuclideanLin
          (benchmarkParamH c t)) = |c| / 2 := by
        rw [l1NormOn_def, show (∫ t in (1 : ℝ)..2,
            ‖(dmat benchmarkFieldH Set.univ 0 2 0 t).toEuclideanLin (benchmarkParamH c t)‖) =
            ∫ t in (1 : ℝ)..2, |c| * (t - 1) from
          intervalIntegral.integral_congr fun t ht ↦ by
            rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
            rw [hd_eq, norm_toLp_zero_snd, abs_mul, abs_of_nonneg (by linarith [ht.1])]; ring,
          intervalIntegral.integral_const_mul, integral_sub_one]
        ring
      rw [one_mul, hl1_d]
      have hge := hpsi_coord 1 2 zero_le_one (by norm_num) le_rfl
      have habs : |c * (((2 - 1 : ℝ) ^ 2 - (1 - 1) ^ 2) / 2)| = |c| / 2 := by
        rw [show ((2 - 1 : ℝ) ^ 2 - (1 - 1) ^ 2) / 2 = (1 / 2 : ℝ) by norm_num,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
      rwa [habs] at hge
    · refine Or.inr (Or.inr (Or.inl ⟨rfl, by rw [det_bmat_benchmarkFieldH]; ring,
        by rw [det_bmat_benchmarkFieldH]; norm_num, one_pos, one_pos, fun t ht ↦ ?_⟩))
      rw [hd_eq, norm_toLp_zero_snd, supNormOn_benchmarkParamH_Icc c 1 2 (by norm_num),
        abs_mul, abs_of_nonneg (by linarith [ht.2.1])]
      exact le_of_eq (by ring)

/-- Local parametric identifiability of the strictly rectangular nonlinear ODE `benchmarkFieldH`
(`l = 1 < n = 2`) at `p₀ = 0` on `[0, 2]` in `classPH` from observations on
`thetaH = {0, 1, 2}`. -/
theorem isLocallyIdentifiable_benchmarkFieldH :
    IsLocallyIdentifiable benchmarkFieldH Set.univ 0 2
      (classPH benchmarkFieldH Set.univ 0 2 0
        (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1))
      (thetaH benchmarkFieldH Set.univ 0 2 0) 0 :=
  isLocallyIdentifiable_classPH (by omega) (by norm_num) isRegularField_benchmarkFieldH
    contDiffOn_dfdpMatrix_benchmarkFieldH (contDiffOn_zero_param 1)
    ⟨0, sol_and_amat_benchmarkFieldH.1⟩ inClassH_benchmarkFieldH (fun _ ↦ one_pos)
    (fun _ ↦ one_pos) (fun _ ↦ one_pos) (fun _ ↦ one_pos)

end SingularBenchmarks

end Papers.arxiv_2512_22053
