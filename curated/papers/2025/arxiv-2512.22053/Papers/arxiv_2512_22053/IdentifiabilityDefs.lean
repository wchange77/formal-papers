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

public import Papers.arxiv_2512_22053.AsymptoticZeros
public import Papers.arxiv_2512_22053.FunctionNorms
public import Papers.arxiv_2512_22053.VariationalOperator

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Local Parametric Identifiability and Square Partition Classes $\mathcal{K}(p_0)$

This module formalizes distinguishability, local parametric identifiability, and the square-case
($l = n$) zero-order partition classes for a parameter function $p(t)$ in the ODE system
$$\dot{x}(t) = f(t, x(t), p(t)), \qquad t \in [0, T], \quad x(0) = x_0,$$
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Distinguishability and local parametric identifiability**:
   `Papers.arxiv_2512_22053.IsDistinguishableOn` and
   `Papers.arxiv_2512_22053.IsLocallyIdentifiable`, together with symmetry, observation-set
   monotonicity, parameter-class anti-monotonicity, and Cauchy-solution characterizations.
2. **Class $\mathcal{K}(p_0)$ and zero-order partition (`l = n`)**:
   `Papers.arxiv_2512_22053.InClassK`, `Papers.arxiv_2512_22053.thetaKCount`,
   `Papers.arxiv_2512_22053.tauK`, `Papers.arxiv_2512_22053.thetaK`,
   `Papers.arxiv_2512_22053.nuAt`, `Papers.arxiv_2512_22053.varthetaK`,
   `Papers.arxiv_2512_22053.InKInterval`, `Papers.arxiv_2512_22053.classPK`,
   and `Papers.arxiv_2512_22053.mem_classPK_self`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2512_22053`:

* `IsDistinguishableOn`, `IsLocallyIdentifiable`, monotonicity and solution-independence lemmas.
* `InClassK`, `thetaKCount`, `tauK`, `thetaK`, `nuAt`, `varthetaK`.
* `InKInterval`, `classPK`, `mem_classPK_self`.

## Source correspondence

* `main.tex` (`arXiv:2512.22053v1`, V. S. Shalgin):
  * Lines 131–138: `IsDistinguishableOn`, `IsLocallyIdentifiable`.
  * Lines 202–219: `InClassK`,
    `thetaKCount`, `tauK`, `thetaK`, `nuAt`, `varthetaK`.
  * Lines 226–253 and 336: `InKInterval`,
    `classPK`, `mem_classPK_self`.

## Formalization Notes

* Interval constants $(\alpha, \beta, \gamma, \kappa)$ in $K(\tau_k, \tau_{k+1})$ and
  $\mathcal{P}_K$ (`main.tex` lines 226–253 and 333–339): following the perturbation calculation
  (`main.tex` line 288) and the proof of Theorem 1 (`main.tex` lines 528–554), `classPK` indexes
  the class by fixed subinterval constants $(\alpha_k, \beta_k, \gamma_k, \kappa_k)$ rather than
  quantifying them existentially per parameter $p$; see `README.md#formalization-notes` and
  `not_isLocallyIdentifiable_existentialClassPK` in `QuantifierCounterexamples.lean`.
-/

public section

open Filter Set Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2512_22053

/-! ## 1. Distinguishability and Local Parametric Identifiability -/

section LocalIdentifiability

variable {n l : ℕ}
  (f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n))
  (D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l)))
  (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ)

/-- Distinguishability of parameter functions `p₁` and `p₂` by observations on `Θ`. -/
@[nolint defsWithUnderscore]
def IsDistinguishableOn (Θ : Set ℝ) (p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin l)) : Prop :=
  ∃ θ ∈ Θ, cauchySol f D x₀ T p₁ θ ≠ cauchySol f D x₀ T p₂ θ

/-- Definitional unfolding of `Papers.arxiv_2512_22053.IsDistinguishableOn`. -/
theorem isDistinguishableOn_def (Θ : Set ℝ) (p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin l)) :
    IsDistinguishableOn f D x₀ T Θ p₁ p₂ =
      (∃ θ ∈ Θ, cauchySol f D x₀ T p₁ θ ≠ cauchySol f D x₀ T p₂ θ) := by rfl

/-- Characterization of `Papers.arxiv_2512_22053.IsDistinguishableOn`. -/
@[grind =]
theorem isDistinguishableOn_iff {Θ : Set ℝ} {p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin l)} :
    IsDistinguishableOn f D x₀ T Θ p₁ p₂ ↔
      ∃ θ ∈ Θ, cauchySol f D x₀ T p₁ θ ≠ cauchySol f D x₀ T p₂ θ := by rfl

/-- Local parametric identifiability in parameter class `P` at `p₀` by observations on `Θ`. -/
@[nolint defsWithUnderscore]
def IsLocallyIdentifiable (P : Set (ℝ → EuclideanSpace ℝ (Fin l))) (Θ : Set ℝ)
    (p₀ : ℝ → EuclideanSpace ℝ (Fin l)) : Prop :=
  p₀ ∈ P ∧ ∃ ε > 0, ∀ p ∈ P,
    0 < supNormOn 0 T (fun t ↦ p t - p₀ t) →
    supNormOn 0 T (fun t ↦ p t - p₀ t) < ε →
    IsDistinguishableOn f D x₀ T Θ p₀ p

/-- Definitional unfolding of `Papers.arxiv_2512_22053.IsLocallyIdentifiable`. -/
theorem isLocallyIdentifiable_def (P : Set (ℝ → EuclideanSpace ℝ (Fin l))) (Θ : Set ℝ)
    (p₀ : ℝ → EuclideanSpace ℝ (Fin l)) :
    IsLocallyIdentifiable f D x₀ T P Θ p₀ =
      (p₀ ∈ P ∧ ∃ ε > 0, ∀ p ∈ P,
        0 < supNormOn 0 T (fun t ↦ p t - p₀ t) →
        supNormOn 0 T (fun t ↦ p t - p₀ t) < ε →
        IsDistinguishableOn f D x₀ T Θ p₀ p) := by rfl

/-- Characterization of `Papers.arxiv_2512_22053.IsLocallyIdentifiable`. -/
@[grind =]
theorem isLocallyIdentifiable_iff {P : Set (ℝ → EuclideanSpace ℝ (Fin l))} {Θ : Set ℝ}
    {p₀ : ℝ → EuclideanSpace ℝ (Fin l)} :
    IsLocallyIdentifiable f D x₀ T P Θ p₀ ↔
      p₀ ∈ P ∧ ∃ ε > 0, ∀ p ∈ P,
        0 < supNormOn 0 T (fun t ↦ p t - p₀ t) →
        supNormOn 0 T (fun t ↦ p t - p₀ t) < ε →
        IsDistinguishableOn f D x₀ T Θ p₀ p := by rfl

variable {f D x₀ T}

/-- Symmetry of distinguishability with respect to `p₁` and `p₂`. -/
theorem isDistinguishableOn_symm {Θ : Set ℝ} {p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin l)}
    (h : IsDistinguishableOn f D x₀ T Θ p₁ p₂) :
    IsDistinguishableOn f D x₀ T Θ p₂ p₁ := by
  rw [isDistinguishableOn_iff] at h ⊢
  obtain ⟨θ, hθ, hne⟩ := h
  exact ⟨θ, hθ, hne.symm⟩

/-- Monotonicity of `IsDistinguishableOn` with respect to the observation set `Θ`. -/
theorem isDistinguishableOn_mono_set {Θ₁ Θ₂ : Set ℝ}
    {p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin l)} (hsub : Θ₁ ⊆ Θ₂)
    (h : IsDistinguishableOn f D x₀ T Θ₁ p₁ p₂) :
    IsDistinguishableOn f D x₀ T Θ₂ p₁ p₂ := by
  rw [isDistinguishableOn_iff] at h ⊢
  obtain ⟨θ, hθ, hne⟩ := h
  exact ⟨θ, hsub hθ, hne⟩

/-- Distinguishability agrees with testing any pair of Cauchy solutions on `[0, T]` when
`Θ ⊆ [0, T]`. -/
theorem isDistinguishableOn_iff_of_isCauchySolOn {Θ : Set ℝ}
    {p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin l)} {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 < T) (hf : IsRegularField f D)
    (hp₁ : ContinuousOn p₁ (Set.Icc 0 T)) (hp₂ : ContinuousOn p₂ (Set.Icc 0 T))
    (hx₁ : IsCauchySolOn f D x₀ T p₁ x₁) (hx₂ : IsCauchySolOn f D x₀ T p₂ x₂)
    (hΘ : Θ ⊆ Set.Icc 0 T) :
    IsDistinguishableOn f D x₀ T Θ p₁ p₂ ↔ ∃ θ ∈ Θ, x₁ θ ≠ x₂ θ := by
  have heq₁ := cauchySol_eqOn_of_isCauchySolOn hT hf hp₁ hx₁
  have heq₂ := cauchySol_eqOn_of_isCauchySolOn hT hf hp₂ hx₂
  rw [isDistinguishableOn_iff]
  constructor
  · rintro ⟨θ, hθ, hne⟩; exact ⟨θ, hθ, by rwa [← heq₁ (hΘ hθ), ← heq₂ (hΘ hθ)]⟩
  · rintro ⟨θ, hθ, hne⟩; exact ⟨θ, hθ, by rwa [heq₁ (hΘ hθ), heq₂ (hΘ hθ)]⟩

/-- Distinguishability is equivalent to distinguishability across all pairs of Cauchy solutions
on `[0, T]` whenever solutions exist for both parameters and `Θ ⊆ [0, T]`. -/
theorem isDistinguishableOn_iff_forall_sol {Θ : Set ℝ}
    {p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin l)}
    (hT : 0 < T) (hf : IsRegularField f D)
    (hp₁ : ContinuousOn p₁ (Set.Icc 0 T)) (hp₂ : ContinuousOn p₂ (Set.Icc 0 T))
    (hx₁_ex : ∃ x, IsCauchySolOn f D x₀ T p₁ x) (hx₂_ex : ∃ x, IsCauchySolOn f D x₀ T p₂ x)
    (hΘ : Θ ⊆ Set.Icc 0 T) :
    IsDistinguishableOn f D x₀ T Θ p₁ p₂ ↔
      ∀ x₁ x₂, IsCauchySolOn f D x₀ T p₁ x₁ → IsCauchySolOn f D x₀ T p₂ x₂ →
        ∃ θ ∈ Θ, x₁ θ ≠ x₂ θ := by
  constructor
  · intro h x₁ x₂ hx₁ hx₂
    exact (isDistinguishableOn_iff_of_isCauchySolOn hT hf hp₁ hp₂ hx₁ hx₂ hΘ).mp h
  · intro h
    obtain ⟨θ, hθ, hne⟩ := h _ _ (isCauchySolOn_cauchySol hx₁_ex) (isCauchySolOn_cauchySol hx₂_ex)
    rw [isDistinguishableOn_iff]
    exact ⟨θ, hθ, hne⟩

/-- Monotonicity of `IsLocallyIdentifiable` under enlarging the observation set `Θ₁ ⊆ Θ₂`. -/
theorem IsLocallyIdentifiable.mono_obs {P : Set (ℝ → EuclideanSpace ℝ (Fin l))}
    {Θ₁ Θ₂ : Set ℝ} {p₀ : ℝ → EuclideanSpace ℝ (Fin l)}
    (h : IsLocallyIdentifiable f D x₀ T P Θ₁ p₀) (hΘ : Θ₁ ⊆ Θ₂) :
    IsLocallyIdentifiable f D x₀ T P Θ₂ p₀ := by
  rw [isLocallyIdentifiable_iff] at h ⊢
  rcases h with ⟨hp₀, ε, hε, hdist⟩
  exact ⟨hp₀, ε, hε, fun p hp hpos hlt ↦
    isDistinguishableOn_mono_set hΘ (hdist p hp hpos hlt)⟩

/-- Anti-monotonicity of `IsLocallyIdentifiable` under shrinking the parameter class `P₁ ⊆ P₂`
with `p₀ ∈ P₁`. -/
theorem IsLocallyIdentifiable.mono_class {P₁ P₂ : Set (ℝ → EuclideanSpace ℝ (Fin l))}
    {Θ : Set ℝ} {p₀ : ℝ → EuclideanSpace ℝ (Fin l)}
    (h : IsLocallyIdentifiable f D x₀ T P₂ Θ p₀) (hP : P₁ ⊆ P₂) (hp₀ : p₀ ∈ P₁) :
    IsLocallyIdentifiable f D x₀ T P₁ Θ p₀ := by
  rw [isLocallyIdentifiable_iff] at h ⊢
  rcases h with ⟨_, ε, hε, hdist⟩
  exact ⟨hp₀, ε, hε, fun p hp hpos hlt ↦ hdist p (hP hp) hpos hlt⟩

/-- Joint monotonicity of `IsLocallyIdentifiable` under shrinking `P₁ ⊆ P₂` (with `p₀ ∈ P₁`)
and enlarging `Θ₁ ⊆ Θ₂`. -/
theorem IsLocallyIdentifiable.mono {P₁ P₂ : Set (ℝ → EuclideanSpace ℝ (Fin l))}
    {Θ₁ Θ₂ : Set ℝ} {p₀ : ℝ → EuclideanSpace ℝ (Fin l)}
    (h : IsLocallyIdentifiable f D x₀ T P₂ Θ₁ p₀)
    (hP : P₁ ⊆ P₂) (hp₀ : p₀ ∈ P₁) (hΘ : Θ₁ ⊆ Θ₂) :
    IsLocallyIdentifiable f D x₀ T P₁ Θ₂ p₀ :=
  (h.mono_class hP hp₀).mono_obs hΘ

end LocalIdentifiability

/-! ## 2. Class $\mathcal{K}(p_0)$ and Canonical Zero Partition (`l = n`) -/

section Helpers

private lemma contDiffOn_det_of_entries {m : ℕ} {S : Set ℝ}
    {A : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun t ↦ A t i j) S) :
    ContDiffOn ℝ 1 (fun t ↦ (A t).det) S := by
  have hfun : (fun t ↦ (A t).det) =
      fun t ↦ ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin m, A t (σ i) i := by
    ext t; rw [Matrix.det_apply']
  rw [hfun]
  exact ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul (contDiffOn_prod fun i _ ↦ hA (σ i) i)

private lemma mem_closure_Icc_sdiff_singleton {T τ : ℝ} (hT : 0 < T) (hτ : τ ∈ Set.Icc 0 T) :
    τ ∈ closure (Set.Icc 0 T \ {τ}) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  rcases lt_or_ge τ T with hτT | hτT
  · let δ := min (ε / 2) ((T - τ) / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hτT))
    refine ⟨τ + δ, ⟨⟨⟨by linarith [hτ.1], by linarith [min_le_right (ε / 2) ((T - τ) / 2)]⟩,
      by simp [hδ.ne']⟩, ?_⟩⟩
    rw [dist_comm, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  · have hτ0 : 0 < τ := hT.trans_le hτT
    let δ := min (ε / 2) (τ / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hτ0)
    refine ⟨τ - δ, ⟨⟨⟨by linarith [min_le_right (ε / 2) (τ / 2)],
      by linarith [hτ.2]⟩, by simp [hδ.ne']⟩, ?_⟩⟩
    rw [dist_comm, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)

private lemma zeroPartition_endpoint_cases {g : ℝ → ℝ} {T : ℝ}
    (hs : (interiorZeros g T).Finite) (k : Fin (zeroPartitionCount g T + 1)) :
    (g (zeroPartition g T k.castSucc) = 0 ∨ zeroPartition g T k.castSucc = 0) ∧
      (g (zeroPartition g T k.succ) = 0 ∨ zeroPartition g T k.succ = T) := by
  refine ⟨?_, ?_⟩
  · by_cases hk0 : k.val = 0
    · right; have hk : k.castSucc = 0 := Fin.ext hk0; rw [hk, zeroPartition_zero]
    · left
      have hmem := zeroPartition_mem_interiorZeros hs (j := k.castSucc)
        (by simpa using hk0) (by have := k.isLt; simp; omega)
      exact (mem_interiorZeros_iff.mp hmem).2
  · by_cases hklast : k.val = zeroPartitionCount g T
    · right
      have hk : k.succ = Fin.last (zeroPartitionCount g T + 1) := by ext; simp [hklast]
      rw [hk, zeroPartition_last]
    · left
      have hmem := zeroPartition_mem_interiorZeros hs (j := k.succ)
        (by simp) (by have := k.isLt; simp; omega)
      exact (mem_interiorZeros_iff.mp hmem).2

end Helpers

section ClassKDefs

variable {n : ℕ}
  (f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  (D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
  (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ) (p₀ : ℝ → EuclideanSpace ℝ (Fin n))

/-- Finite asymptotic zero-order property for the parameter-Jacobian determinant at `p₀`. -/
@[nolint defsWithUnderscore]
def InClassK : Prop :=
  ∀ τ ∈ Set.Icc 0 T, (dmat f D x₀ T p₀ τ).det = 0 →
    ∃ (ν : ℕ) (h : ℝ), h ≠ 0 ∧ 0 < ν ∧
      HasZeroAsympOrder (fun t ↦ (dmat f D x₀ T p₀ t).det) τ ν h (Set.Icc 0 T)

/-- Definitional unfolding of `Papers.arxiv_2512_22053.InClassK`. -/
theorem inClassK_def :
    InClassK f D x₀ T p₀ =
      (∀ τ ∈ Set.Icc 0 T, (dmat f D x₀ T p₀ τ).det = 0 →
        ∃ (ν : ℕ) (h : ℝ), h ≠ 0 ∧ 0 < ν ∧
          HasZeroAsympOrder (fun t ↦ (dmat f D x₀ T p₀ t).det) τ ν h (Set.Icc 0 T)) := by rfl

/-- Characterization of `Papers.arxiv_2512_22053.InClassK`. -/
@[grind =]
theorem inClassK_iff :
    InClassK f D x₀ T p₀ ↔
      ∀ τ ∈ Set.Icc 0 T, (dmat f D x₀ T p₀ τ).det = 0 →
        ∃ (ν : ℕ) (h : ℝ), h ≠ 0 ∧ 0 < ν ∧
          HasZeroAsympOrder (fun t ↦ (dmat f D x₀ T p₀ t).det) τ ν h (Set.Icc 0 T) := by rfl

/-- Number of interior zeros of `(dmat ... t).det` in `(0, T)`. -/
@[nolint defsWithUnderscore]
noncomputable def thetaKCount : ℕ :=
  zeroPartitionCount (fun t ↦ (dmat f D x₀ T p₀ t).det) T

/-- Definitional unfolding of `Papers.arxiv_2512_22053.thetaKCount`. -/
theorem thetaKCount_def :
    thetaKCount f D x₀ T p₀ = zeroPartitionCount (fun t ↦ (dmat f D x₀ T p₀ t).det) T := by
  rfl

/-- Canonical sorted partition `τ₀ < τ₁ < ... < τ_{s+1}` of `[0, T]` at the interior zeros of
`(dmat ... t).det`. -/
@[nolint defsWithUnderscore]
noncomputable def tauK : Fin (thetaKCount f D x₀ T p₀ + 2) → ℝ :=
  fun k ↦ zeroPartition (fun t ↦ (dmat f D x₀ T p₀ t).det) T
    (k.cast (by rw [thetaKCount_def]))

/-- Definitional unfolding of `Papers.arxiv_2512_22053.tauK`. -/
theorem tauK_def :
    tauK f D x₀ T p₀ =
      fun k ↦ zeroPartition (fun t ↦ (dmat f D x₀ T p₀ t).det) T
        (k.cast (by rw [thetaKCount_def])) := by rfl

/-- Pointwise evaluation of `tauK` via `zeroPartition`. -/
theorem tauK_apply (k : Fin (thetaKCount f D x₀ T p₀ + 2)) :
    tauK f D x₀ T p₀ k =
      zeroPartition (fun t ↦ (dmat f D x₀ T p₀ t).det) T
        (k.cast (by rw [thetaKCount_def])) := by rfl

/-- Observation set $\Theta_{\mathcal{K}}(p_0)$ of partition points `tauK`. -/
@[nolint defsWithUnderscore]
noncomputable def thetaK : Set ℝ := Set.range (tauK f D x₀ T p₀)

/-- Definitional unfolding of `Papers.arxiv_2512_22053.thetaK`. -/
theorem thetaK_def : thetaK f D x₀ T p₀ = Set.range (tauK f D x₀ T p₀) := by rfl

/-- Canonical asymptotic zero order of `(dmat ... t).det` at `τ`: `0` when `det ≠ 0`, and the
unique positive asymptotic order when `det = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def nuAt (τ : ℝ) : ℕ :=
  @ite ℕ ((dmat f D x₀ T p₀ τ).det = 0) (Classical.propDecidable _)
    (sInf {ν : ℕ | 0 < ν ∧ ∃ h : ℝ, h ≠ 0 ∧
      HasZeroAsympOrder (fun t ↦ (dmat f D x₀ T p₀ t).det) τ ν h (Set.Icc 0 T)})
    0

/-- Definitional unfolding of `Papers.arxiv_2512_22053.nuAt`. -/
theorem nuAt_def (τ : ℝ) :
    nuAt f D x₀ T p₀ τ =
      @ite ℕ ((dmat f D x₀ T p₀ τ).det = 0) (Classical.propDecidable _)
        (sInf {ν : ℕ | 0 < ν ∧ ∃ h : ℝ, h ≠ 0 ∧
          HasZeroAsympOrder (fun t ↦ (dmat f D x₀ T p₀ t).det) τ ν h (Set.Icc 0 T)})
        0 := by rfl

/-- Tuple of asymptotic zero orders $\vartheta_{\mathcal{K}}(p_0)$ along the partition `tauK`. -/
@[nolint defsWithUnderscore]
noncomputable def varthetaK : Fin (thetaKCount f D x₀ T p₀ + 2) → ℕ :=
  fun k ↦ nuAt f D x₀ T p₀ (tauK f D x₀ T p₀ k)

/-- Definitional unfolding of `Papers.arxiv_2512_22053.varthetaK`. -/
theorem varthetaK_def :
    varthetaK f D x₀ T p₀ = fun k ↦ nuAt f D x₀ T p₀ (tauK f D x₀ T p₀ k) := by rfl

/-- Pointwise evaluation of `varthetaK`. -/
@[simp]
theorem varthetaK_apply (k : Fin (thetaKCount f D x₀ T p₀ + 2)) :
    varthetaK f D x₀ T p₀ k = nuAt f D x₀ T p₀ (tauK f D x₀ T p₀ k) := by rfl

/-- Finiteness of `thetaK`. -/
theorem thetaK_finite : (thetaK f D x₀ T p₀).Finite := by
  rw [thetaK_def]
  exact Set.finite_range _

/-- The initial partition point `tauK ... 0` equals `0`. -/
@[simp, grind =]
theorem tauK_zero : tauK f D x₀ T p₀ 0 = 0 := by
  rw [tauK_apply]
  exact zeroPartition_zero _ _

/-- The terminal partition point `tauK ... (Fin.last _)` equals `T`. -/
@[simp, grind =]
theorem tauK_last : tauK f D x₀ T p₀ (Fin.last (thetaKCount f D x₀ T p₀ + 1)) = T := by
  rw [tauK_apply]
  have hcast : (Fin.last (thetaKCount f D x₀ T p₀ + 1)).cast (by rw [thetaKCount_def]) =
      Fin.last (zeroPartitionCount (fun t ↦ (dmat f D x₀ T p₀ t).det) T + 1) := by
    ext; rw [Fin.val_cast, Fin.val_last, Fin.val_last, thetaKCount_def]
  rw [hcast, zeroPartition_last]

variable {f D x₀ T p₀}

/-- Continuity of `t ↦ (dmat f D x₀ T p₀ t).det` on `[0, T]`. -/
theorem continuousOn_det_dmat (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) :
    ContinuousOn (fun t ↦ (dmat f D x₀ T p₀ t).det) (Set.Icc 0 T) :=
  continuous_id.matrix_det.comp_continuousOn (continuousOn_dmat hf hp₀ hx₀)

/-- `C¹` regularity of `t ↦ (dmat f D x₀ T p₀ t).det` on `[0, T]`. -/
theorem contDiffOn_det_dmat (hT : 0 < T) (hf : IsRegularField f D)
    (hdfdp : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ dfdpMatrix f z i j) D)
    (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) :
    ContDiffOn ℝ 1 (fun t ↦ (dmat f D x₀ T p₀ t).det) (Set.Icc 0 T) :=
  contDiffOn_det_of_entries (dmat_contDiffOn_of_contDiffOn hT hf hdfdp hp₀ hx₀)

/-- Equivalence showing strict positivity `0 < ν` in `InClassK` is automatic from
`det = 0` and `h ≠ 0`. -/
theorem inClassK_iff_exists_order :
    InClassK f D x₀ T p₀ ↔
      ∀ τ ∈ Set.Icc 0 T, (dmat f D x₀ T p₀ τ).det = 0 →
        ∃ (ν : ℕ) (h : ℝ), h ≠ 0 ∧
          HasZeroAsympOrder (fun t ↦ (dmat f D x₀ T p₀ t).det) τ ν h (Set.Icc 0 T) := by
  rw [inClassK_iff]
  refine ⟨fun hK τ hτ hdet ↦ ?_, fun hK τ hτ hdet ↦ ?_⟩
  · obtain ⟨ν, h, hh, _, hasymp⟩ := hK τ hτ hdet
    exact ⟨ν, h, hh, hasymp⟩
  · obtain ⟨ν, h, hh, hasymp⟩ := hK τ hτ hdet
    exact ⟨ν, h, hh, hasymp.pos_of_eq_zero hτ hdet hh, hasymp⟩

/-- Finiteness of the zero set of `(dmat ... t).det` on `[0, T]` under `InClassK`. -/
theorem InClassK.finite_zeroSet (hK : InClassK f D x₀ T p₀) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) :
    ({τ ∈ Set.Icc 0 T | (dmat f D x₀ T p₀ τ).det = 0}).Finite := by
  rw [inClassK_iff] at hK
  exact finite_zeroSet_of_continuousOn_of_asymp (continuousOn_det_dmat hf hp₀ hx₀) fun τ hτ hdet ↦
    let ⟨ν, h, hh, _, hasymp⟩ := hK τ hτ hdet
    ⟨ν, h, hh, hasymp⟩

/-- Finiteness of the interior zero set of `(dmat ... t).det` on `(0, T)` under `InClassK`. -/
theorem InClassK.finite_interiorZeros (hK : InClassK f D x₀ T p₀) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) :
    (interiorZeros (fun t ↦ (dmat f D x₀ T p₀ t).det) T).Finite := by
  rw [inClassK_iff] at hK
  exact finite_interiorZeros_of_continuousOn_of_asymp (continuousOn_det_dmat hf hp₀ hx₀)
    fun τ hτ hdet ↦
      let ⟨ν, h, hh, _, hasymp⟩ := hK τ hτ hdet
      ⟨ν, h, hh, hasymp⟩

/-- Every point of `thetaK` lies in `[0, T]` when `0 ≤ T`. -/
theorem thetaK_subset_Icc (hT : 0 ≤ T) : thetaK f D x₀ T p₀ ⊆ Set.Icc 0 T := by
  rw [thetaK_def]
  rintro _ ⟨k, rfl⟩
  rw [tauK_apply]
  exact zeroPartition_mem_Icc hT _

/-- Every point `tauK ... k` lies in `[0, T]` when `0 ≤ T`. -/
theorem tauK_mem_Icc (hT : 0 ≤ T) (k : Fin (thetaKCount f D x₀ T p₀ + 2)) :
    tauK f D x₀ T p₀ k ∈ Set.Icc 0 T := by
  rw [tauK_apply]
  exact zeroPartition_mem_Icc hT _

/-- Strict monotonicity of `tauK` when `0 < T`. -/
theorem strictMono_tauK (hT : 0 < T) : StrictMono (tauK f D x₀ T p₀) := fun _ _ hij ↦ by
  rw [tauK_apply, tauK_apply]
  exact strictMono_zeroPartition hT hij

/-- Adjacent partition points satisfy `tauK ... k.castSucc < tauK ... k.succ` when `0 < T`. -/
theorem tauK_castSucc_lt_succ (hT : 0 < T) (k : Fin (thetaKCount f D x₀ T p₀ + 1)) :
    tauK f D x₀ T p₀ k.castSucc < tauK f D x₀ T p₀ k.succ :=
  strictMono_tauK hT Fin.castSucc_lt_succ

/-- Nonvanishing of `(dmat ... t).det` on each open partition subinterval `(τ_k, τ_{k+1})`. -/
theorem det_dmat_ne_zero_on_Ioo_tauK (hT : 0 < T) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hK : InClassK f D x₀ T p₀) (k : Fin (thetaKCount f D x₀ T p₀ + 1)) {t : ℝ}
    (ht : t ∈ Set.Ioo (tauK f D x₀ T p₀ k.castSucc) (tauK f D x₀ T p₀ k.succ)) :
    (dmat f D x₀ T p₀ t).det ≠ 0 := by
  rw [tauK_apply, tauK_apply] at ht
  exact ne_zero_on_Ioo_zeroPartition (hK.finite_interiorZeros hf hp₀ hx₀) hT
    (k.cast (by rw [thetaKCount_def])) ht

/-- Vanishing of `(dmat ... (tauK ... k)).det` at every interior partition index. -/
theorem det_dmat_tauK_interior_eq_zero (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hK : InClassK f D x₀ T p₀) {k : Fin (thetaKCount f D x₀ T p₀ + 2)}
    (hk0 : k.val ≠ 0) (hklast : k.val ≠ thetaKCount f D x₀ T p₀ + 1) :
    (dmat f D x₀ T p₀ (tauK f D x₀ T p₀ k)).det = 0 := by
  rw [tauK_apply]
  have hmem := zeroPartition_mem_interiorZeros (hK.finite_interiorZeros hf hp₀ hx₀)
    (j := k.cast (by rw [thetaKCount_def])) hk0 (by simpa [thetaKCount_def] using hklast)
  exact (mem_interiorZeros_iff.mp hmem).2

/-- `nuAt ... τ` equals `0` whenever `(dmat ... τ).det ≠ 0`. -/
theorem nuAt_eq_zero_of_ne_zero {τ : ℝ} (hdet : (dmat f D x₀ T p₀ τ).det ≠ 0) :
    nuAt f D x₀ T p₀ τ = 0 := by
  rw [nuAt_def, ite_eq_right_iff.mpr fun h ↦ (hdet h).elim]

/-- Under `InClassK`, at any zero `τ ∈ [0, T]` of `(dmat ... τ).det`, `nuAt ... τ` is a
positive asymptotic zero order witnessed by some `h ≠ 0`. -/
theorem nuAt_spec_of_eq_zero (hK : InClassK f D x₀ T p₀) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T)
    (hdet : (dmat f D x₀ T p₀ τ).det = 0) :
    0 < nuAt f D x₀ T p₀ τ ∧ ∃ h : ℝ, h ≠ 0 ∧
      HasZeroAsympOrder (fun t ↦ (dmat f D x₀ T p₀ t).det) τ
        (nuAt f D x₀ T p₀ τ) h (Set.Icc 0 T) := by
  classical
  rw [inClassK_iff] at hK
  let S : Set ℕ := {ν : ℕ | 0 < ν ∧ ∃ h : ℝ, h ≠ 0 ∧
    HasZeroAsympOrder (fun t ↦ (dmat f D x₀ T p₀ t).det) τ ν h (Set.Icc 0 T)}
  obtain ⟨ν, h, hh, hν_pos, hasymp⟩ := hK τ hτ hdet
  have hne : S.Nonempty := ⟨ν, hν_pos, h, hh, hasymp⟩
  have hnu : nuAt f D x₀ T p₀ τ = sInf S := by
    rw [nuAt_def, ite_eq_left_iff.mpr fun hc ↦ (hc hdet).elim]
  rw [hnu]
  exact Nat.sInf_mem hne

/-- Uniqueness of `nuAt`: any nonzero asymptotic zero order witness at `τ ∈ [0, T]` (`0 < T`)
agrees with `nuAt ... τ`. -/
theorem nuAt_unique (hT : 0 < T) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T)
    (hdet : (dmat f D x₀ T p₀ τ).det = 0) {ν : ℕ} {h : ℝ} (hh : h ≠ 0)
    (hasymp : HasZeroAsympOrder (fun t ↦ (dmat f D x₀ T p₀ t).det) τ ν h (Set.Icc 0 T)) :
    nuAt f D x₀ T p₀ τ = ν := by
  classical
  let S : Set ℕ := {ν' : ℕ | 0 < ν' ∧ ∃ h' : ℝ, h' ≠ 0 ∧
    HasZeroAsympOrder (fun t ↦ (dmat f D x₀ T p₀ t).det) τ ν' h' (Set.Icc 0 T)}
  have hν_pos : 0 < ν := hasymp.pos_of_eq_zero hτ hdet hh
  have hne : S.Nonempty := ⟨ν, hν_pos, h, hh, hasymp⟩
  obtain ⟨_, h', hh', hasymp'⟩ := Nat.sInf_mem hne
  have hnu : nuAt f D x₀ T p₀ τ = sInf S := by
    rw [nuAt_def, ite_eq_left_iff.mpr fun hc ↦ (hc hdet).elim]
  rw [hnu]
  exact (hasymp'.unique_exponent (mem_closure_Icc_sdiff_singleton hT hτ) hh' hh hasymp).1

/-- When `(dmat ... 0).det ≠ 0`, `varthetaK ... 0 = 0`. -/
theorem varthetaK_zero_of_det_ne_zero (hdet : (dmat f D x₀ T p₀ 0).det ≠ 0) :
    varthetaK f D x₀ T p₀ 0 = 0 := by
  rw [varthetaK_apply, tauK_zero]
  exact nuAt_eq_zero_of_ne_zero hdet

/-- When `(dmat ... T).det ≠ 0`, `varthetaK ... (Fin.last _) = 0`. -/
theorem varthetaK_last_of_det_ne_zero (hdet : (dmat f D x₀ T p₀ T).det ≠ 0) :
    varthetaK f D x₀ T p₀ (Fin.last (thetaKCount f D x₀ T p₀ + 1)) = 0 := by
  rw [varthetaK_apply, tauK_last]
  exact nuAt_eq_zero_of_ne_zero hdet

end ClassKDefs

/-! ## 3. Parameter Classes $K(\tau, \theta)$ and $\mathcal{P}_K$ -/

section ClassPK

variable {n : ℕ}
  (f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  (D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
  (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ) (p₀ : ℝ → EuclideanSpace ℝ (Fin n))

/-- Membership predicate for the interval parameter class $K(\tau, \theta)$ with order $\nu$ and
constants `α, β, γ, κ`. -/
@[nolint defsWithUnderscore]
def InKInterval (τ θ : ℝ) (ν : ℕ) (α β γ κ : ℝ) (p : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContDiffOn ℝ 1 p (Set.Icc 0 T) ∧ 0 < α ∧ 0 < β ∧
    α * supNormOn τ θ (fun t ↦ p t - p₀ t) ≤ l1NormOn τ θ (fun t ↦ p t - p₀ t) ∧
    β * l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)) ≤
      ‖psiOp f D x₀ T p₀ τ θ (fun t ↦ p t - p₀ t)‖ ∧
    (((dmat f D x₀ T p₀ τ).det = 0 ∧ (dmat f D x₀ T p₀ θ).det = 0 ∧ 0 < γ ∧ 0 < κ ∧
        (∀ t ∈ Set.Ico τ (τ + γ) ∩ Set.Icc τ θ,
          ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖ ≤
            κ * (t - τ) ^ ν * supNormOn τ θ (fun s ↦ p s - p₀ s)) ∧
        (∀ t ∈ Set.Ioc (θ - γ) θ ∩ Set.Icc τ θ,
          ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖ ≤
            κ * (θ - t) ^ ν * supNormOn τ θ (fun s ↦ p s - p₀ s))) ∨
     (τ = 0 ∧ (dmat f D x₀ T p₀ τ).det ≠ 0 ∧ (dmat f D x₀ T p₀ θ).det = 0 ∧ 0 < γ ∧ 0 < κ ∧
        ∀ t ∈ Set.Ioc (θ - γ) θ ∩ Set.Icc τ θ,
          ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖ ≤
            κ * (θ - t) ^ ν * supNormOn τ θ (fun s ↦ p s - p₀ s)) ∨
     (θ = T ∧ (dmat f D x₀ T p₀ τ).det = 0 ∧ (dmat f D x₀ T p₀ θ).det ≠ 0 ∧ 0 < γ ∧ 0 < κ ∧
        ∀ t ∈ Set.Ico τ (τ + γ) ∩ Set.Icc τ θ,
          ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖ ≤
            κ * (t - τ) ^ ν * supNormOn τ θ (fun s ↦ p s - p₀ s)) ∨
     (τ = 0 ∧ θ = T ∧ (dmat f D x₀ T p₀ τ).det ≠ 0 ∧ (dmat f D x₀ T p₀ θ).det ≠ 0))

/-- Definitional unfolding of `Papers.arxiv_2512_22053.InKInterval`. -/
theorem inKInterval_def (τ θ : ℝ) (ν : ℕ) (α β γ κ : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin n)) :
    InKInterval f D x₀ T p₀ τ θ ν α β γ κ p =
      (ContDiffOn ℝ 1 p (Set.Icc 0 T) ∧ 0 < α ∧ 0 < β ∧
        α * supNormOn τ θ (fun t ↦ p t - p₀ t) ≤ l1NormOn τ θ (fun t ↦ p t - p₀ t) ∧
        β * l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)) ≤
          ‖psiOp f D x₀ T p₀ τ θ (fun t ↦ p t - p₀ t)‖ ∧
        (((dmat f D x₀ T p₀ τ).det = 0 ∧ (dmat f D x₀ T p₀ θ).det = 0 ∧ 0 < γ ∧ 0 < κ ∧
            (∀ t ∈ Set.Ico τ (τ + γ) ∩ Set.Icc τ θ,
              ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖ ≤
                κ * (t - τ) ^ ν * supNormOn τ θ (fun s ↦ p s - p₀ s)) ∧
            (∀ t ∈ Set.Ioc (θ - γ) θ ∩ Set.Icc τ θ,
              ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖ ≤
                κ * (θ - t) ^ ν * supNormOn τ θ (fun s ↦ p s - p₀ s))) ∨
         (τ = 0 ∧ (dmat f D x₀ T p₀ τ).det ≠ 0 ∧ (dmat f D x₀ T p₀ θ).det = 0 ∧
            0 < γ ∧ 0 < κ ∧
            ∀ t ∈ Set.Ioc (θ - γ) θ ∩ Set.Icc τ θ,
              ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖ ≤
                κ * (θ - t) ^ ν * supNormOn τ θ (fun s ↦ p s - p₀ s)) ∨
         (θ = T ∧ (dmat f D x₀ T p₀ τ).det = 0 ∧ (dmat f D x₀ T p₀ θ).det ≠ 0 ∧
            0 < γ ∧ 0 < κ ∧
            ∀ t ∈ Set.Ico τ (τ + γ) ∩ Set.Icc τ θ,
              ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖ ≤
                κ * (t - τ) ^ ν * supNormOn τ θ (fun s ↦ p s - p₀ s)) ∨
         (τ = 0 ∧ θ = T ∧ (dmat f D x₀ T p₀ τ).det ≠ 0 ∧
            (dmat f D x₀ T p₀ θ).det ≠ 0))) := by rfl

/-- Characterization of `Papers.arxiv_2512_22053.InKInterval`. -/
@[grind =]
theorem inKInterval_iff {τ θ : ℝ} {ν : ℕ} {α β γ κ : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin n)} :
    InKInterval f D x₀ T p₀ τ θ ν α β γ κ p ↔
      ContDiffOn ℝ 1 p (Set.Icc 0 T) ∧ 0 < α ∧ 0 < β ∧
      α * supNormOn τ θ (fun t ↦ p t - p₀ t) ≤ l1NormOn τ θ (fun t ↦ p t - p₀ t) ∧
      β * l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)) ≤
        ‖psiOp f D x₀ T p₀ τ θ (fun t ↦ p t - p₀ t)‖ ∧
      (((dmat f D x₀ T p₀ τ).det = 0 ∧ (dmat f D x₀ T p₀ θ).det = 0 ∧ 0 < γ ∧ 0 < κ ∧
          (∀ t ∈ Set.Ico τ (τ + γ) ∩ Set.Icc τ θ,
            ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖ ≤
              κ * (t - τ) ^ ν * supNormOn τ θ (fun s ↦ p s - p₀ s)) ∧
          (∀ t ∈ Set.Ioc (θ - γ) θ ∩ Set.Icc τ θ,
            ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖ ≤
              κ * (θ - t) ^ ν * supNormOn τ θ (fun s ↦ p s - p₀ s))) ∨
       (τ = 0 ∧ (dmat f D x₀ T p₀ τ).det ≠ 0 ∧ (dmat f D x₀ T p₀ θ).det = 0 ∧
          0 < γ ∧ 0 < κ ∧
          ∀ t ∈ Set.Ioc (θ - γ) θ ∩ Set.Icc τ θ,
            ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖ ≤
              κ * (θ - t) ^ ν * supNormOn τ θ (fun s ↦ p s - p₀ s)) ∨
       (θ = T ∧ (dmat f D x₀ T p₀ τ).det = 0 ∧ (dmat f D x₀ T p₀ θ).det ≠ 0 ∧
          0 < γ ∧ 0 < κ ∧
          ∀ t ∈ Set.Ico τ (τ + γ) ∩ Set.Icc τ θ,
            ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖ ≤
              κ * (t - τ) ^ ν * supNormOn τ θ (fun s ↦ p s - p₀ s)) ∨
       (τ = 0 ∧ θ = T ∧ (dmat f D x₀ T p₀ τ).det ≠ 0 ∧
          (dmat f D x₀ T p₀ θ).det ≠ 0)) := by rfl

/-- Parameter class $\mathcal{P}_K$ given by the intersection of $K(\tau_k, \tau_{k+1})$ over
all partition subintervals together with existence of a Cauchy solution on `[0, T]`. -/
@[nolint defsWithUnderscore]
def classPK (α β γ κ : Fin (thetaKCount f D x₀ T p₀ + 1) → ℝ) :
    Set (ℝ → EuclideanSpace ℝ (Fin n)) :=
  {p | (∃ x, IsCauchySolOn f D x₀ T p x) ∧
    ∀ k : Fin (thetaKCount f D x₀ T p₀ + 1),
      InKInterval f D x₀ T p₀ (tauK f D x₀ T p₀ k.castSucc) (tauK f D x₀ T p₀ k.succ)
        (max (varthetaK f D x₀ T p₀ k.castSucc) (varthetaK f D x₀ T p₀ k.succ))
        (α k) (β k) (γ k) (κ k) p}

/-- Definitional unfolding of `Papers.arxiv_2512_22053.classPK`. -/
theorem classPK_def (α β γ κ : Fin (thetaKCount f D x₀ T p₀ + 1) → ℝ) :
    classPK f D x₀ T p₀ α β γ κ =
      {p | (∃ x, IsCauchySolOn f D x₀ T p x) ∧
        ∀ k : Fin (thetaKCount f D x₀ T p₀ + 1),
          InKInterval f D x₀ T p₀ (tauK f D x₀ T p₀ k.castSucc) (tauK f D x₀ T p₀ k.succ)
            (max (varthetaK f D x₀ T p₀ k.castSucc) (varthetaK f D x₀ T p₀ k.succ))
            (α k) (β k) (γ k) (κ k) p} := by rfl

/-- Membership characterization for `Papers.arxiv_2512_22053.classPK`. -/
@[grind =]
theorem mem_classPK_iff {α β γ κ : Fin (thetaKCount f D x₀ T p₀ + 1) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin n)} :
    p ∈ classPK f D x₀ T p₀ α β γ κ ↔
      (∃ x, IsCauchySolOn f D x₀ T p x) ∧
      ∀ k : Fin (thetaKCount f D x₀ T p₀ + 1),
        InKInterval f D x₀ T p₀ (tauK f D x₀ T p₀ k.castSucc) (tauK f D x₀ T p₀ k.succ)
          (max (varthetaK f D x₀ T p₀ k.castSucc) (varthetaK f D x₀ T p₀ k.succ))
          (α k) (β k) (γ k) (κ k) p := by rfl

variable {f D x₀ T p₀}

/-- Self-membership `p₀ ∈ classPK f D x₀ T p₀ α β γ κ` for any `C¹` reference parameter `p₀`
with a Cauchy solution, positive interval parameters, and `InClassK`. -/
theorem mem_classPK_self {α β γ κ : Fin (thetaKCount f D x₀ T p₀ + 1) → ℝ}
    (hf : IsRegularField f D) (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) (hK : InClassK f D x₀ T p₀)
    (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k) (hγ : ∀ k, 0 < γ k) (hκ : ∀ k, 0 < κ k) :
    p₀ ∈ classPK f D x₀ T p₀ α β γ κ := by
  rw [mem_classPK_iff]
  refine ⟨hx₀, fun k ↦ ?_⟩
  rw [inKInterval_iff]
  let τ := tauK f D x₀ T p₀ k.castSucc
  let θ := tauK f D x₀ T p₀ k.succ
  have hsub : (fun t ↦ p₀ t - p₀ t) = (0 : ℝ → EuclideanSpace ℝ (Fin n)) := by ext t; simp
  have hdsub : (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p₀ t - p₀ t)) =
      (0 : ℝ → EuclideanSpace ℝ (Fin n)) := by ext t; simp
  refine ⟨hp₀, hα k, hβ k, ?_, ?_, ?_⟩
  · simp only [hsub, supNormOn_zero, l1NormOn_zero, mul_zero, le_refl]
  · simp only [hsub, hdsub, l1NormOn_zero, psiOp_zero, norm_zero, mul_zero, le_refl]
  · have hend := zeroPartition_endpoint_cases (hK.finite_interiorZeros hf hp₀.continuousOn hx₀)
      (k.cast (by rw [thetaKCount_def]))
    have hleft : (dmat f D x₀ T p₀ τ).det = 0 ∨ τ = 0 := by
      have hc : k.castSucc.cast (by rw [thetaKCount_def]) =
          (k.cast (by rw [thetaKCount_def])).castSucc := rfl
      simpa only [τ, tauK_apply, hc] using hend.1
    have hright : (dmat f D x₀ T p₀ θ).det = 0 ∨ θ = T := by
      have hc : k.succ.cast (by rw [thetaKCount_def]) =
          (k.cast (by rw [thetaKCount_def])).succ := rfl
      simpa only [θ, tauK_apply, hc] using hend.2
    have hpt : ∀ (t : ℝ) (c : ℝ),
        ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p₀ t - p₀ t)‖ ≤
          c * supNormOn τ θ (fun s ↦ p₀ s - p₀ s) := fun t c ↦ by
      rw [hsub, supNormOn_zero, mul_zero, sub_self, map_zero, norm_zero]
    by_cases hτdet : (dmat f D x₀ T p₀ τ).det = 0
    · by_cases hθdet : (dmat f D x₀ T p₀ θ).det = 0
      · exact Or.inl ⟨hτdet, hθdet, hγ k, hκ k, fun t _ ↦ hpt t _, fun t _ ↦ hpt t _⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hright.resolve_left hθdet, hτdet, hθdet, hγ k, hκ k,
          fun t _ ↦ hpt t _⟩))
    · have hτ0 : τ = 0 := hleft.resolve_left hτdet
      by_cases hθdet : (dmat f D x₀ T p₀ θ).det = 0
      · exact Or.inr (Or.inl ⟨hτ0, hτdet, hθdet, hγ k, hκ k, fun t _ ↦ hpt t _⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨hτ0, hright.resolve_left hθdet, hτdet, hθdet⟩))

end ClassPK

end Papers.arxiv_2512_22053
