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

public import Papers.arxiv_2512_22053.IdentifiabilityDefs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Gram Matrix $\mathcal{B}(t)$, Class $\mathcal{H}(p_0)$, and Square-Dimension Comparison

This module formalizes the rectangular-parameter identifiability classes ($l \le n$) and their
comparison with the square case ($l = n$) for the parameter-dependent ODE system
$$\dot{x}(t) = f(t, x(t), p(t)), \qquad t \in [0, T], \quad x(0) = x_0,$$
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Gram matrix $\mathcal{B}(t) = \mathcal{D}(t)^T \mathcal{D}(t)$ and class $\mathcal{H}(p_0)$**:
   `Papers.arxiv_2512_22053.bmat`, `Papers.arxiv_2512_22053.InClassH`,
   `Papers.arxiv_2512_22053.thetaHCount`, `Papers.arxiv_2512_22053.tauH`,
   `Papers.arxiv_2512_22053.thetaH`, `Papers.arxiv_2512_22053.InHInterval`,
   `Papers.arxiv_2512_22053.classPH`, and `Papers.arxiv_2512_22053.mem_classPH_self`.
2. **Square-dimension comparison (`l = n`, Remark 1)**:
   `Papers.arxiv_2512_22053.ker_bmat_eq_ker_dmat`,
   `Papers.arxiv_2512_22053.det_bmat_eq_det_dmat_sq`,
   `Papers.arxiv_2512_22053.thetaHCount_eq_thetaKCount`,
   `Papers.arxiv_2512_22053.thetaH_eq_thetaK`, and
   `Papers.arxiv_2512_22053.inClassH_iff_simple_zero_dmat`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2512_22053`:

* `bmat`, `bmat_def`, `isSymm_bmat`, `posSemidef_bmat`, `det_bmat_nonneg`.
* `InClassH`, `inClassH_def`, `inClassH_iff`, `thetaHCount`, `tauH`, `thetaH`,
  `InClassH.finite_zeroSet`, `InClassH.finite_interiorZeros`.
* `InHInterval`, `inHInterval_def`, `inHInterval_iff`, `classPH`, `classPH_def`,
  `mem_classPH_iff`, `mem_classPH_self`.
* `ker_bmat_eq_ker_dmat`, `det_bmat_eq_det_dmat_sq`, `thetaHCount_eq_thetaKCount`,
  `thetaH_eq_thetaK`, `inClassH_iff_simple_zero_dmat`.

## Source correspondence

* `main.tex` (`arXiv:2512.22053v1`, V. S. Shalgin):
  * Lines 572–637: `bmat`, `InClassH`, `thetaHCount`,
    `tauH`, `thetaH`, `InHInterval`, `classPH`, `mem_classPH_self`.
  * Lines 588–590 (Remark 1): `det_bmat_eq_det_dmat_sq`, `ker_bmat_eq_ker_dmat`,
    `thetaHCount_eq_thetaKCount`, `thetaH_eq_thetaK`, `inClassH_iff_simple_zero_dmat`.

## Formalization Notes

* Interval constants $(\alpha, \beta, \gamma, \kappa)$ in $H(\tau_k, \tau_{k+1})$ and
  $\mathcal{P}_H$ (`main.tex` lines 597–624 and 631–637): following the perturbation calculation
  (`main.tex` line 288) and the proof of Theorem 1 (`main.tex` lines 528–554), `classPH` indexes
  the class by fixed subinterval constants $(\alpha_k, \beta_k, \gamma_k, \kappa_k)$ rather than
  quantifying them existentially per parameter $p$; see `README.md#formalization-notes` and
  `not_isLocallyIdentifiable_existentialClassPH` in `QuantifierCounterexamples.lean`.
-/

public section

open Filter Set Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2512_22053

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

private lemma range_zeroPartition_eq_of_interiorZeros_eq {g₁ g₂ : ℝ → ℝ} {T : ℝ}
    (hint : interiorZeros g₁ T = interiorZeros g₂ T) :
    Set.range (zeroPartition g₁ T) = Set.range (zeroPartition g₂ T) := by
  by_cases hs : (interiorZeros g₁ T).Finite
  · have hs₂ : (interiorZeros g₂ T).Finite := hint ▸ hs
    rw [range_zeroPartition hs, range_zeroPartition hs₂, hint]
  · have hs₂ : ¬ (interiorZeros g₂ T).Finite := hint ▸ hs
    have hc₁ : zeroPartitionCount g₁ T = 0 := by rw [zeroPartitionCount_def, Set.Infinite.ncard hs]
    have hc₂ : zeroPartitionCount g₂ T = 0 := by rw [zeroPartitionCount_def, Set.Infinite.ncard hs₂]
    have hrange : ∀ (g : ℝ → ℝ), zeroPartitionCount g T = 0 →
        Set.range (zeroPartition g T) = {0, T} := fun g hc ↦ by
      ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, rfl⟩
        rcases eq_or_ne j.val 0 with hj0 | hj0
        · left; have hj : j = 0 := Fin.ext hj0; rw [hj, zeroPartition_zero]
        · right
          have hjlast : j = Fin.last (zeroPartitionCount g T + 1) := by
            ext; have := j.isLt; simp only [Fin.val_last]; omega
          rw [hjlast, zeroPartition_last]
      · rintro (rfl | hT_eq)
        · exact ⟨0, zeroPartition_zero g T⟩
        · exact ⟨Fin.last (zeroPartitionCount g T + 1), (zeroPartition_last g T).trans hT_eq.symm⟩
    rw [hrange g₁ hc₁, hrange g₂ hc₂]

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

/-! ## 1. Gram Matrix $\mathcal{B}(t)$, Class $\mathcal{H}(p_0)$, and $\mathcal{P}_H$ -/

section ClassHDefs

variable {n l : ℕ}
  (f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n))
  (D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l)))
  (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ) (p₀ : ℝ → EuclideanSpace ℝ (Fin l))

/-- Gram matrix $\mathcal{B}(t) = \mathcal{D}(t)^T \mathcal{D}(t)$. -/
@[nolint defsWithUnderscore]
noncomputable def bmat (t : ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  (dmat f D x₀ T p₀ t)ᵀ * dmat f D x₀ T p₀ t

/-- Definitional unfolding of `Papers.arxiv_2512_22053.bmat`. -/
theorem bmat_def (t : ℝ) :
    bmat f D x₀ T p₀ t = (dmat f D x₀ T p₀ t)ᵀ * dmat f D x₀ T p₀ t := by rfl

/-- Second-order zero property for the Gram determinant `det (bmat ... t)` defining class
$\mathcal{H}(p_0)$. -/
@[nolint defsWithUnderscore]
def InClassH : Prop :=
  ∀ τ ∈ Set.Icc 0 T, (bmat f D x₀ T p₀ τ).det = 0 →
    ∃ h > 0, HasZeroAsympOrder (fun t ↦ (bmat f D x₀ T p₀ t).det) τ 2 (h ^ 2) (Set.Icc 0 T)

/-- Definitional unfolding of `Papers.arxiv_2512_22053.InClassH`. -/
theorem inClassH_def :
    InClassH f D x₀ T p₀ =
      (∀ τ ∈ Set.Icc 0 T, (bmat f D x₀ T p₀ τ).det = 0 →
        ∃ h > 0, HasZeroAsympOrder (fun t ↦ (bmat f D x₀ T p₀ t).det) τ 2 (h ^ 2)
          (Set.Icc 0 T)) := by rfl

/-- Characterization of `Papers.arxiv_2512_22053.InClassH`. -/
@[grind =]
theorem inClassH_iff :
    InClassH f D x₀ T p₀ ↔
      ∀ τ ∈ Set.Icc 0 T, (bmat f D x₀ T p₀ τ).det = 0 →
        ∃ h > 0, HasZeroAsympOrder (fun t ↦ (bmat f D x₀ T p₀ t).det) τ 2 (h ^ 2)
          (Set.Icc 0 T) := by rfl

/-- Number of interior zeros of `(bmat ... t).det` in `(0, T)`. -/
@[nolint defsWithUnderscore]
noncomputable def thetaHCount : ℕ :=
  zeroPartitionCount (fun t ↦ (bmat f D x₀ T p₀ t).det) T

/-- Definitional unfolding of `Papers.arxiv_2512_22053.thetaHCount`. -/
theorem thetaHCount_def :
    thetaHCount f D x₀ T p₀ = zeroPartitionCount (fun t ↦ (bmat f D x₀ T p₀ t).det) T := by
  rfl

/-- Canonical sorted partition `τ₀ < τ₁ < ... < τ_{s+1}` of `[0, T]` at the interior zeros of
`(bmat ... t).det`. -/
@[nolint defsWithUnderscore]
noncomputable def tauH : Fin (thetaHCount f D x₀ T p₀ + 2) → ℝ :=
  fun k ↦ zeroPartition (fun t ↦ (bmat f D x₀ T p₀ t).det) T
    (k.cast (by rw [thetaHCount_def]))

/-- Definitional unfolding of `Papers.arxiv_2512_22053.tauH`. -/
theorem tauH_def :
    tauH f D x₀ T p₀ =
      fun k ↦ zeroPartition (fun t ↦ (bmat f D x₀ T p₀ t).det) T
        (k.cast (by rw [thetaHCount_def])) := by rfl

/-- Pointwise evaluation of `tauH` via `zeroPartition`. -/
theorem tauH_apply (k : Fin (thetaHCount f D x₀ T p₀ + 2)) :
    tauH f D x₀ T p₀ k =
      zeroPartition (fun t ↦ (bmat f D x₀ T p₀ t).det) T
        (k.cast (by rw [thetaHCount_def])) := by rfl

/-- Observation set $\Theta(p_0)$ of partition points `tauH`. -/
@[nolint defsWithUnderscore]
noncomputable def thetaH : Set ℝ := Set.range (tauH f D x₀ T p₀)

/-- Definitional unfolding of `Papers.arxiv_2512_22053.thetaH`. -/
theorem thetaH_def : thetaH f D x₀ T p₀ = Set.range (tauH f D x₀ T p₀) := by rfl

/-- Symmetry of `bmat f D x₀ T p₀ t`. -/
theorem isSymm_bmat (t : ℝ) : (bmat f D x₀ T p₀ t).IsSymm :=
  isSymm_transpose_mul_self_rect (dmat f D x₀ T p₀ t)

/-- Positive semidefiniteness of `bmat f D x₀ T p₀ t`. -/
theorem posSemidef_bmat (t : ℝ) : (bmat f D x₀ T p₀ t).PosSemidef :=
  posSemidef_transpose_mul_self_rect (dmat f D x₀ T p₀ t)

/-- Nonnegativity of `(bmat f D x₀ T p₀ t).det`. -/
theorem det_bmat_nonneg (t : ℝ) : 0 ≤ (bmat f D x₀ T p₀ t).det :=
  det_transpose_mul_self_nonneg (dmat f D x₀ T p₀ t)

/-- Finiteness of `thetaH`. -/
theorem thetaH_finite : (thetaH f D x₀ T p₀).Finite := by
  rw [thetaH_def]
  exact Set.finite_range _

/-- The initial partition point `tauH ... 0` equals `0`. -/
@[simp, grind =]
theorem tauH_zero : tauH f D x₀ T p₀ 0 = 0 := by
  rw [tauH_apply]
  exact zeroPartition_zero _ _

/-- The terminal partition point `tauH ... (Fin.last _)` equals `T`. -/
@[simp, grind =]
theorem tauH_last : tauH f D x₀ T p₀ (Fin.last (thetaHCount f D x₀ T p₀ + 1)) = T := by
  rw [tauH_apply]
  have hcast : (Fin.last (thetaHCount f D x₀ T p₀ + 1)).cast (by rw [thetaHCount_def]) =
      Fin.last (zeroPartitionCount (fun t ↦ (bmat f D x₀ T p₀ t).det) T + 1) := by
    ext; rw [Fin.val_cast, Fin.val_last, Fin.val_last, thetaHCount_def]
  rw [hcast, zeroPartition_last]

variable {f D x₀ T p₀}

/-- Continuity of `bmat f D x₀ T p₀` on `[0, T]`. -/
theorem continuousOn_bmat (hf : IsRegularField f D) (hp₀ : ContinuousOn p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) :
    ContinuousOn (bmat f D x₀ T p₀) (Set.Icc 0 T) := by
  have hd : ContinuousOn (dmat f D x₀ T p₀) (Set.Icc 0 T) := continuousOn_dmat hf hp₀ hx₀
  change ContinuousOn (fun t i j ↦ bmat f D x₀ T p₀ t i j) (Set.Icc 0 T)
  rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
  have hfun : (fun t ↦ bmat f D x₀ T p₀ t i j) =
      fun t ↦ ∑ r : Fin n, dmat f D x₀ T p₀ t r i * dmat f D x₀ T p₀ t r j := by
    ext t; simp [bmat_def, Matrix.mul_apply]
  rw [hfun]
  exact continuousOn_sum_finset Finset.univ fun r _ ↦
    (continuousOn_pi.mp (continuousOn_pi.mp hd r) i).mul
      (continuousOn_pi.mp (continuousOn_pi.mp hd r) j)

/-- Entrywise `C¹` regularity of `bmat` on `[0, T]`. -/
theorem bmat_contDiffOn_of_contDiffOn (hT : 0 < T) (hf : IsRegularField f D)
    (hdfdp : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ dfdpMatrix f z i j) D)
    (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) :
    ∀ i j, ContDiffOn ℝ 1 (fun t ↦ bmat f D x₀ T p₀ t i j) (Set.Icc 0 T) := by
  intro i j
  have hd := dmat_contDiffOn_of_contDiffOn hT hf hdfdp hp₀ hx₀
  have hfun : (fun t ↦ bmat f D x₀ T p₀ t i j) =
      fun t ↦ ∑ r : Fin n, dmat f D x₀ T p₀ t r i * dmat f D x₀ T p₀ t r j := by
    ext t; simp [bmat_def, Matrix.mul_apply]
  rw [hfun]
  exact ContDiffOn.sum fun r _ ↦ (hd r i).mul (hd r j)

/-- Continuity of `t ↦ (bmat f D x₀ T p₀ t).det` on `[0, T]`. -/
theorem continuousOn_det_bmat (hf : IsRegularField f D) (hp₀ : ContinuousOn p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) :
    ContinuousOn (fun t ↦ (bmat f D x₀ T p₀ t).det) (Set.Icc 0 T) :=
  continuous_id.matrix_det.comp_continuousOn (continuousOn_bmat hf hp₀ hx₀)

/-- `C¹` regularity of `t ↦ (bmat f D x₀ T p₀ t).det` on `[0, T]`. -/
theorem contDiffOn_det_bmat (hT : 0 < T) (hf : IsRegularField f D)
    (hdfdp : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ dfdpMatrix f z i j) D)
    (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) :
    ContDiffOn ℝ 1 (fun t ↦ (bmat f D x₀ T p₀ t).det) (Set.Icc 0 T) :=
  contDiffOn_det_of_entries (bmat_contDiffOn_of_contDiffOn hT hf hdfdp hp₀ hx₀)

/-- Finiteness of the zero set of `(bmat ... t).det` on `[0, T]` under `InClassH`. -/
theorem InClassH.finite_zeroSet (hH : InClassH f D x₀ T p₀) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) :
    ({τ ∈ Set.Icc 0 T | (bmat f D x₀ T p₀ τ).det = 0}).Finite := by
  rw [inClassH_iff] at hH
  exact finite_zeroSet_of_continuousOn_of_asymp (continuousOn_det_bmat hf hp₀ hx₀) fun τ hτ hdet ↦
    let ⟨h, hh, hasymp⟩ := hH τ hτ hdet
    ⟨2, h ^ 2, pow_ne_zero 2 hh.ne', hasymp⟩

/-- Finiteness of the interior zero set of `(bmat ... t).det` on `(0, T)` under `InClassH`. -/
theorem InClassH.finite_interiorZeros (hH : InClassH f D x₀ T p₀) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) :
    (interiorZeros (fun t ↦ (bmat f D x₀ T p₀ t).det) T).Finite := by
  rw [inClassH_iff] at hH
  exact finite_interiorZeros_of_continuousOn_of_asymp (continuousOn_det_bmat hf hp₀ hx₀)
    fun τ hτ hdet ↦
      let ⟨h, hh, hasymp⟩ := hH τ hτ hdet
      ⟨2, h ^ 2, pow_ne_zero 2 hh.ne', hasymp⟩

/-- Every point of `thetaH` lies in `[0, T]` when `0 ≤ T`. -/
theorem thetaH_subset_Icc (hT : 0 ≤ T) : thetaH f D x₀ T p₀ ⊆ Set.Icc 0 T := by
  rw [thetaH_def]
  rintro _ ⟨k, rfl⟩
  rw [tauH_apply]
  exact zeroPartition_mem_Icc hT _

/-- Every point `tauH ... k` lies in `[0, T]` when `0 ≤ T`. -/
theorem tauH_mem_Icc (hT : 0 ≤ T) (k : Fin (thetaHCount f D x₀ T p₀ + 2)) :
    tauH f D x₀ T p₀ k ∈ Set.Icc 0 T := by
  rw [tauH_apply]
  exact zeroPartition_mem_Icc hT _

/-- Strict monotonicity of `tauH` when `0 < T`. -/
theorem strictMono_tauH (hT : 0 < T) : StrictMono (tauH f D x₀ T p₀) := fun _ _ hij ↦ by
  rw [tauH_apply, tauH_apply]
  exact strictMono_zeroPartition hT hij

/-- Adjacent partition points satisfy `tauH ... k.castSucc < tauH ... k.succ` when `0 < T`. -/
theorem tauH_castSucc_lt_succ (hT : 0 < T) (k : Fin (thetaHCount f D x₀ T p₀ + 1)) :
    tauH f D x₀ T p₀ k.castSucc < tauH f D x₀ T p₀ k.succ :=
  strictMono_tauH hT Fin.castSucc_lt_succ

/-- Nonvanishing of `(bmat ... t).det` on each open partition subinterval `(τ_k, τ_{k+1})`. -/
theorem det_bmat_ne_zero_on_Ioo_tauH (hT : 0 < T) (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hH : InClassH f D x₀ T p₀) (k : Fin (thetaHCount f D x₀ T p₀ + 1)) {t : ℝ}
    (ht : t ∈ Set.Ioo (tauH f D x₀ T p₀ k.castSucc) (tauH f D x₀ T p₀ k.succ)) :
    (bmat f D x₀ T p₀ t).det ≠ 0 := by
  rw [tauH_apply, tauH_apply] at ht
  exact ne_zero_on_Ioo_zeroPartition (hH.finite_interiorZeros hf hp₀ hx₀) hT
    (k.cast (by rw [thetaHCount_def])) ht

/-- Vanishing of `(bmat ... (tauH ... k)).det` at every interior partition index. -/
theorem det_bmat_tauH_interior_eq_zero (hf : IsRegularField f D)
    (hp₀ : ContinuousOn p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x)
    (hH : InClassH f D x₀ T p₀) {k : Fin (thetaHCount f D x₀ T p₀ + 2)}
    (hk0 : k.val ≠ 0) (hklast : k.val ≠ thetaHCount f D x₀ T p₀ + 1) :
    (bmat f D x₀ T p₀ (tauH f D x₀ T p₀ k)).det = 0 := by
  rw [tauH_apply]
  have hmem := zeroPartition_mem_interiorZeros (hH.finite_interiorZeros hf hp₀ hx₀)
    (j := k.cast (by rw [thetaHCount_def])) hk0 (by simpa [thetaHCount_def] using hklast)
  exact (mem_interiorZeros_iff.mp hmem).2

variable (f D x₀ T p₀)

/-- Membership predicate for the interval parameter class $H(\tau, \theta)$ with constants
`α, β, γ, κ`. -/
@[nolint defsWithUnderscore]
def InHInterval (τ θ α β γ κ : ℝ) (p : ℝ → EuclideanSpace ℝ (Fin l)) : Prop :=
  ContDiffOn ℝ 1 p (Set.Icc 0 T) ∧ 0 < α ∧ 0 < β ∧
    α * supNormOn τ θ (fun t ↦ p t - p₀ t) ≤ l1NormOn τ θ (fun t ↦ p t - p₀ t) ∧
    β * l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)) ≤
      ‖psiOp f D x₀ T p₀ τ θ (fun t ↦ p t - p₀ t)‖ ∧
    (((bmat f D x₀ T p₀ τ).det = 0 ∧ (bmat f D x₀ T p₀ θ).det = 0 ∧ 0 < γ ∧ 0 < κ ∧
        (∀ t ∈ Set.Ico τ (τ + γ) ∩ Set.Icc τ θ,
          ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖ ≤
            κ * (t - τ) * supNormOn τ θ (fun s ↦ p s - p₀ s)) ∧
        (∀ t ∈ Set.Ioc (θ - γ) θ ∩ Set.Icc τ θ,
          ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖ ≤
            κ * (θ - t) * supNormOn τ θ (fun s ↦ p s - p₀ s))) ∨
     (τ = 0 ∧ (bmat f D x₀ T p₀ τ).det ≠ 0 ∧ (bmat f D x₀ T p₀ θ).det = 0 ∧ 0 < γ ∧ 0 < κ ∧
        ∀ t ∈ Set.Ioc (θ - γ) θ ∩ Set.Icc τ θ,
          ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖ ≤
            κ * (θ - t) * supNormOn τ θ (fun s ↦ p s - p₀ s)) ∨
     (θ = T ∧ (bmat f D x₀ T p₀ τ).det = 0 ∧ (bmat f D x₀ T p₀ θ).det ≠ 0 ∧ 0 < γ ∧ 0 < κ ∧
        ∀ t ∈ Set.Ico τ (τ + γ) ∩ Set.Icc τ θ,
          ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖ ≤
            κ * (t - τ) * supNormOn τ θ (fun s ↦ p s - p₀ s)) ∨
     (τ = 0 ∧ θ = T ∧ (bmat f D x₀ T p₀ τ).det ≠ 0 ∧ (bmat f D x₀ T p₀ θ).det ≠ 0))

/-- Definitional unfolding of `Papers.arxiv_2512_22053.InHInterval`. -/
theorem inHInterval_def (τ θ α β γ κ : ℝ) (p : ℝ → EuclideanSpace ℝ (Fin l)) :
    InHInterval f D x₀ T p₀ τ θ α β γ κ p =
      (ContDiffOn ℝ 1 p (Set.Icc 0 T) ∧ 0 < α ∧ 0 < β ∧
        α * supNormOn τ θ (fun t ↦ p t - p₀ t) ≤ l1NormOn τ θ (fun t ↦ p t - p₀ t) ∧
        β * l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)) ≤
          ‖psiOp f D x₀ T p₀ τ θ (fun t ↦ p t - p₀ t)‖ ∧
        (((bmat f D x₀ T p₀ τ).det = 0 ∧ (bmat f D x₀ T p₀ θ).det = 0 ∧ 0 < γ ∧ 0 < κ ∧
            (∀ t ∈ Set.Ico τ (τ + γ) ∩ Set.Icc τ θ,
              ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖ ≤
                κ * (t - τ) * supNormOn τ θ (fun s ↦ p s - p₀ s)) ∧
            (∀ t ∈ Set.Ioc (θ - γ) θ ∩ Set.Icc τ θ,
              ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖ ≤
                κ * (θ - t) * supNormOn τ θ (fun s ↦ p s - p₀ s))) ∨
         (τ = 0 ∧ (bmat f D x₀ T p₀ τ).det ≠ 0 ∧ (bmat f D x₀ T p₀ θ).det = 0 ∧
            0 < γ ∧ 0 < κ ∧
            ∀ t ∈ Set.Ioc (θ - γ) θ ∩ Set.Icc τ θ,
              ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖ ≤
                κ * (θ - t) * supNormOn τ θ (fun s ↦ p s - p₀ s)) ∨
         (θ = T ∧ (bmat f D x₀ T p₀ τ).det = 0 ∧ (bmat f D x₀ T p₀ θ).det ≠ 0 ∧
            0 < γ ∧ 0 < κ ∧
            ∀ t ∈ Set.Ico τ (τ + γ) ∩ Set.Icc τ θ,
              ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖ ≤
                κ * (t - τ) * supNormOn τ θ (fun s ↦ p s - p₀ s)) ∨
         (τ = 0 ∧ θ = T ∧ (bmat f D x₀ T p₀ τ).det ≠ 0 ∧
            (bmat f D x₀ T p₀ θ).det ≠ 0))) := by rfl

/-- Characterization of `Papers.arxiv_2512_22053.InHInterval`. -/
@[grind =]
theorem inHInterval_iff {τ θ α β γ κ : ℝ} {p : ℝ → EuclideanSpace ℝ (Fin l)} :
    InHInterval f D x₀ T p₀ τ θ α β γ κ p ↔
      ContDiffOn ℝ 1 p (Set.Icc 0 T) ∧ 0 < α ∧ 0 < β ∧
      α * supNormOn τ θ (fun t ↦ p t - p₀ t) ≤ l1NormOn τ θ (fun t ↦ p t - p₀ t) ∧
      β * l1NormOn τ θ (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)) ≤
        ‖psiOp f D x₀ T p₀ τ θ (fun t ↦ p t - p₀ t)‖ ∧
      (((bmat f D x₀ T p₀ τ).det = 0 ∧ (bmat f D x₀ T p₀ θ).det = 0 ∧ 0 < γ ∧ 0 < κ ∧
          (∀ t ∈ Set.Ico τ (τ + γ) ∩ Set.Icc τ θ,
            ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖ ≤
              κ * (t - τ) * supNormOn τ θ (fun s ↦ p s - p₀ s)) ∧
          (∀ t ∈ Set.Ioc (θ - γ) θ ∩ Set.Icc τ θ,
            ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖ ≤
              κ * (θ - t) * supNormOn τ θ (fun s ↦ p s - p₀ s))) ∨
       (τ = 0 ∧ (bmat f D x₀ T p₀ τ).det ≠ 0 ∧ (bmat f D x₀ T p₀ θ).det = 0 ∧
          0 < γ ∧ 0 < κ ∧
          ∀ t ∈ Set.Ioc (θ - γ) θ ∩ Set.Icc τ θ,
            ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖ ≤
              κ * (θ - t) * supNormOn τ θ (fun s ↦ p s - p₀ s)) ∨
       (θ = T ∧ (bmat f D x₀ T p₀ τ).det = 0 ∧ (bmat f D x₀ T p₀ θ).det ≠ 0 ∧
          0 < γ ∧ 0 < κ ∧
          ∀ t ∈ Set.Ico τ (τ + γ) ∩ Set.Icc τ θ,
            ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p t - p₀ t)‖ ≤
              κ * (t - τ) * supNormOn τ θ (fun s ↦ p s - p₀ s)) ∨
       (τ = 0 ∧ θ = T ∧ (bmat f D x₀ T p₀ τ).det ≠ 0 ∧
          (bmat f D x₀ T p₀ θ).det ≠ 0)) := by rfl

/-- Parameter class $\mathcal{P}_H$ given by the intersection of $H(\tau_k, \tau_{k+1})$ over
all partition subintervals together with existence of a Cauchy solution on `[0, T]`. -/
@[nolint defsWithUnderscore]
def classPH (α β γ κ : Fin (thetaHCount f D x₀ T p₀ + 1) → ℝ) :
    Set (ℝ → EuclideanSpace ℝ (Fin l)) :=
  {p | (∃ x, IsCauchySolOn f D x₀ T p x) ∧
    ∀ k : Fin (thetaHCount f D x₀ T p₀ + 1),
      InHInterval f D x₀ T p₀ (tauH f D x₀ T p₀ k.castSucc) (tauH f D x₀ T p₀ k.succ)
        (α k) (β k) (γ k) (κ k) p}

/-- Definitional unfolding of `Papers.arxiv_2512_22053.classPH`. -/
theorem classPH_def (α β γ κ : Fin (thetaHCount f D x₀ T p₀ + 1) → ℝ) :
    classPH f D x₀ T p₀ α β γ κ =
      {p | (∃ x, IsCauchySolOn f D x₀ T p x) ∧
        ∀ k : Fin (thetaHCount f D x₀ T p₀ + 1),
          InHInterval f D x₀ T p₀ (tauH f D x₀ T p₀ k.castSucc) (tauH f D x₀ T p₀ k.succ)
            (α k) (β k) (γ k) (κ k) p} := by rfl

/-- Membership characterization for `Papers.arxiv_2512_22053.classPH`. -/
@[grind =]
theorem mem_classPH_iff {α β γ κ : Fin (thetaHCount f D x₀ T p₀ + 1) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin l)} :
    p ∈ classPH f D x₀ T p₀ α β γ κ ↔
      (∃ x, IsCauchySolOn f D x₀ T p x) ∧
      ∀ k : Fin (thetaHCount f D x₀ T p₀ + 1),
        InHInterval f D x₀ T p₀ (tauH f D x₀ T p₀ k.castSucc) (tauH f D x₀ T p₀ k.succ)
          (α k) (β k) (γ k) (κ k) p := by rfl

variable {f D x₀ T p₀}

/-- Self-membership `p₀ ∈ classPH f D x₀ T p₀ α β γ κ` for any `C¹` reference parameter `p₀`
with a Cauchy solution, positive interval parameters, and `InClassH`. -/
theorem mem_classPH_self {α β γ κ : Fin (thetaHCount f D x₀ T p₀ + 1) → ℝ}
    (hf : IsRegularField f D) (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T))
    (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) (hH : InClassH f D x₀ T p₀)
    (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k) (hγ : ∀ k, 0 < γ k) (hκ : ∀ k, 0 < κ k) :
    p₀ ∈ classPH f D x₀ T p₀ α β γ κ := by
  rw [mem_classPH_iff]
  refine ⟨hx₀, fun k ↦ ?_⟩
  rw [inHInterval_iff]
  let τ := tauH f D x₀ T p₀ k.castSucc
  let θ := tauH f D x₀ T p₀ k.succ
  have hsub : (fun t ↦ p₀ t - p₀ t) = (0 : ℝ → EuclideanSpace ℝ (Fin l)) := by ext t; simp
  have hdsub : (fun t ↦ (dmat f D x₀ T p₀ t).toEuclideanLin (p₀ t - p₀ t)) =
      (0 : ℝ → EuclideanSpace ℝ (Fin n)) := by ext t; simp
  refine ⟨hp₀, hα k, hβ k, ?_, ?_, ?_⟩
  · simp only [hsub, supNormOn_zero, l1NormOn_zero, mul_zero, le_refl]
  · simp only [hsub, hdsub, l1NormOn_zero, psiOp_zero, norm_zero, mul_zero, le_refl]
  · have hend := zeroPartition_endpoint_cases (hH.finite_interiorZeros hf hp₀.continuousOn hx₀)
      (k.cast (by rw [thetaHCount_def]))
    have hleft : (bmat f D x₀ T p₀ τ).det = 0 ∨ τ = 0 := by
      have hc : k.castSucc.cast (by rw [thetaHCount_def]) =
          (k.cast (by rw [thetaHCount_def])).castSucc := rfl
      simpa only [τ, tauH_apply, hc] using hend.1
    have hright : (bmat f D x₀ T p₀ θ).det = 0 ∨ θ = T := by
      have hc : k.succ.cast (by rw [thetaHCount_def]) =
          (k.cast (by rw [thetaHCount_def])).succ := rfl
      simpa only [θ, tauH_apply, hc] using hend.2
    have hpt : ∀ (t : ℝ) (c : ℝ),
        ‖(dmat f D x₀ T p₀ t).toEuclideanLin (p₀ t - p₀ t)‖ ≤
          c * supNormOn τ θ (fun s ↦ p₀ s - p₀ s) := fun t c ↦ by
      rw [hsub, supNormOn_zero, mul_zero, sub_self, map_zero, norm_zero]
    by_cases hτdet : (bmat f D x₀ T p₀ τ).det = 0
    · by_cases hθdet : (bmat f D x₀ T p₀ θ).det = 0
      · exact Or.inl ⟨hτdet, hθdet, hγ k, hκ k, fun t _ ↦ hpt t _, fun t _ ↦ hpt t _⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hright.resolve_left hθdet, hτdet, hθdet, hγ k, hκ k,
          fun t _ ↦ hpt t _⟩))
    · have hτ0 : τ = 0 := hleft.resolve_left hτdet
      by_cases hθdet : (bmat f D x₀ T p₀ θ).det = 0
      · exact Or.inr (Or.inl ⟨hτ0, hτdet, hθdet, hγ k, hκ k, fun t _ ↦ hpt t _⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨hτ0, hright.resolve_left hθdet, hτdet, hθdet⟩))

end ClassHDefs

/-! ## 2. Square-Dimension Comparison (`l = n`) -/

section SquareComparison

/-- For general `n` and `l`, the Euclidean kernels of `bmat` and `dmat` coincide at every `t`. -/
theorem ker_bmat_eq_ker_dmat {n l : ℕ}
    (f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin n))
    (D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin l)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ) (p₀ : ℝ → EuclideanSpace ℝ (Fin l)) (t : ℝ) :
    LinearMap.ker (bmat f D x₀ T p₀ t).toEuclideanLin =
      LinearMap.ker (dmat f D x₀ T p₀ t).toEuclideanLin := by
  rw [bmat_def]
  exact ker_toEuclideanLin_transpose_mul_self (dmat f D x₀ T p₀ t)

variable {n : ℕ}
  (f : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  (D : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
  (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ) (p₀ : ℝ → EuclideanSpace ℝ (Fin n))

/-- In the square case `l = n`, `(bmat f D x₀ T p₀ t).det = (dmat f D x₀ T p₀ t).det ^ 2`. -/
theorem det_bmat_eq_det_dmat_sq (t : ℝ) :
    (bmat f D x₀ T p₀ t).det = (dmat f D x₀ T p₀ t).det ^ 2 := by
  rw [bmat_def]
  exact det_transpose_mul_self_sq (dmat f D x₀ T p₀ t)

/-- In the square case `l = n`, `thetaHCount` coincides with `thetaKCount`. -/
theorem thetaHCount_eq_thetaKCount :
    thetaHCount f D x₀ T p₀ = thetaKCount f D x₀ T p₀ := by
  have hint : interiorZeros (fun t ↦ (bmat f D x₀ T p₀ t).det) T =
      interiorZeros (fun t ↦ (dmat f D x₀ T p₀ t).det) T := by
    ext t
    simp [mem_interiorZeros_iff, det_bmat_eq_det_dmat_sq]
  rw [thetaHCount_def, thetaKCount_def, zeroPartitionCount_def, zeroPartitionCount_def, hint]

/-- In the square case `l = n`, the observation partition sets `thetaH` and `thetaK` coincide. -/
theorem thetaH_eq_thetaK : thetaH f D x₀ T p₀ = thetaK f D x₀ T p₀ := by
  have hint : interiorZeros (fun t ↦ (bmat f D x₀ T p₀ t).det) T =
      interiorZeros (fun t ↦ (dmat f D x₀ T p₀ t).det) T := by
    ext t
    simp [mem_interiorZeros_iff, det_bmat_eq_det_dmat_sq]
  have hrngH : thetaH f D x₀ T p₀ =
      Set.range (zeroPartition (fun t ↦ (bmat f D x₀ T p₀ t).det) T) := by
    rw [thetaH_def]
    ext x; simp only [Set.mem_range]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k.cast (by rw [thetaHCount_def]), tauH_apply f D x₀ T p₀ k⟩
    · rintro ⟨k, rfl⟩
      refine ⟨k.cast (by rw [thetaHCount_def]), ?_⟩
      rw [tauH_apply]; rfl
  have hrngK : thetaK f D x₀ T p₀ =
      Set.range (zeroPartition (fun t ↦ (dmat f D x₀ T p₀ t).det) T) := by
    rw [thetaK_def]
    ext x; simp only [Set.mem_range]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k.cast (by rw [thetaKCount_def]), (tauK_apply f D x₀ T p₀ k).symm⟩
    · rintro ⟨k, rfl⟩
      refine ⟨k.cast (by rw [thetaKCount_def]), ?_⟩
      rw [tauK_apply]
      congr 1
  rw [hrngH, hrngK]
  exact range_zeroPartition_eq_of_interiorZeros_eq hint

private lemma hasZeroAsympOrder_sq {g : ℝ → ℝ} {c h : ℝ} {S : Set ℝ}
    (hasymp : HasZeroAsympOrder g c 1 h S) :
    HasZeroAsympOrder (fun t ↦ g t ^ 2) c 2 (h ^ 2) S := by
  let F : Filter ℝ := 𝓝[{t : ℝ | c + t ∈ S}] 0
  have hr : (fun t : ℝ ↦ g (c + t) - h * t) =o[F] fun t ↦ t := by
    simpa [pow_one] using hasZeroAsympOrder_iff.mp hasymp
  have h1 : (fun t : ℝ ↦ (g (c + t) - h * t) * (g (c + t) - h * t)) =o[F] fun t ↦ t * t :=
    hr.mul hr
  have h2 : (fun t : ℝ ↦ 2 * h * t * (g (c + t) - h * t)) =o[F] fun t ↦ t * t :=
    ((Asymptotics.isBigO_refl (fun t : ℝ ↦ t) F).const_mul_left (2 * h)).mul_isLittleO hr
  have hsum := h1.add h2
  have heq : (fun t : ℝ ↦ g (c + t) ^ 2 - h ^ 2 * t ^ 2) =
      fun t ↦ (g (c + t) - h * t) * (g (c + t) - h * t) + 2 * h * t * (g (c + t) - h * t) := by
    ext t; ring
  have hsq : (fun t : ℝ ↦ t ^ 2) = fun t ↦ t * t := by ext t; ring
  rw [hasZeroAsympOrder_iff]
  change (fun t : ℝ ↦ g (c + t) ^ 2 - h ^ 2 * t ^ 2) =o[F] fun t ↦ t ^ 2
  rw [heq, hsq]
  exact hsum

private lemma hasZeroAsympOrder_one_of_hasDerivWithinAt {g : ℝ → ℝ} {c h : ℝ} {S : Set ℝ}
    (hgc : g c = 0) (hd : HasDerivWithinAt g h S c) :
    HasZeroAsympOrder g c 1 h S := by
  have hmap : Tendsto (fun t : ℝ ↦ c + t) (𝓝[{t : ℝ | c + t ∈ S}] 0) (𝓝[S] c) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, self_mem_nhdsWithin⟩
    have hcont : Tendsto (fun t : ℝ ↦ c + t) (𝓝 0) (𝓝 (c + 0)) :=
      tendsto_const_nhds.add tendsto_id
    rw [add_zero] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  have ho := (hasDerivWithinAt_iff_isLittleO.mp hd).comp_tendsto hmap
  rw [hasZeroAsympOrder_iff]
  simpa [Function.comp_def, hgc, smul_eq_mul, mul_comm, pow_one] using ho

private lemma hasZeroAsympOrder_coeff_unique {g : ℝ → ℝ} {c h₁ h₂ : ℝ} {ν : ℕ} {S : Set ℝ}
    (hc : c ∈ closure (S \ {c}))
    (hasymp₁ : HasZeroAsympOrder g c ν h₁ S)
    (hasymp₂ : HasZeroAsympOrder g c ν h₂ S) :
    h₁ = h₂ := by
  let T₀ : Set ℝ := {t : ℝ | c + t ∈ S ∧ t ≠ 0}
  have hne : (𝓝[T₀] (0 : ℝ)).NeBot := by
    rw [mem_closure_iff_nhdsWithin_neBot] at hc
    have hmap : Filter.map (fun x : ℝ ↦ x - c) (𝓝[S \ {c}] c) ≤ 𝓝[T₀] (0 : ℝ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Tendsto (fun x : ℝ ↦ x - c) (𝓝 c) (𝓝 (c - c)) :=
          tendsto_id.sub tendsto_const_nhds
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact ⟨by simpa using hx.1, sub_ne_zero.mpr hx.2⟩
    exact (hc.map (fun x : ℝ ↦ x - c)).mono hmap
  have hle : 𝓝[T₀] (0 : ℝ) ≤ 𝓝[{t : ℝ | c + t ∈ S}] (0 : ℝ) :=
    nhdsWithin_mono _ fun _ ht ↦ ht.1
  have hsub := ((hasZeroAsympOrder_iff.mp hasymp₂).mono hle).sub
    ((hasZeroAsympOrder_iff.mp hasymp₁).mono hle)
  have hterm : (fun t : ℝ ↦ (h₁ - h₂) * t ^ ν) =
      (fun t : ℝ ↦ g (c + t) - h₂ * t ^ ν - (g (c + t) - h₁ * t ^ ν)) := by
    ext t; ring
  have ho : (fun t : ℝ ↦ (h₁ - h₂) * t ^ ν) =o[𝓝[T₀] 0] fun t ↦ t ^ ν := by rwa [hterm]
  by_contra hne_diff
  have hne0 : h₁ - h₂ ≠ 0 := sub_ne_zero.mpr hne_diff
  have h1 := ho.bound (half_pos (abs_pos.mpr hne0))
  have h2 : ∀ᶠ t : ℝ in 𝓝[T₀] 0, t ∈ T₀ := eventually_mem_set.mpr self_mem_nhdsWithin
  obtain ⟨t, ht_bound, _, ht_ne⟩ := (h1.and h2).exists
  have hpow_pos : 0 < |t ^ ν| := abs_pos.mpr (pow_ne_zero ν ht_ne)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul] at ht_bound
  have : 0 < |h₁ - h₂| * |t ^ ν| := mul_pos (abs_pos.mpr hne0) hpow_pos
  linarith

variable {f D x₀ T p₀}

/-- In the square case `l = n` with `C¹` Jacobian `dmat`, `InClassH` is equivalent to every zero
of `(dmat ... t).det` on `[0, T]` being simple. -/
theorem inClassH_iff_simple_zero_dmat
    (hT : 0 < T) (hf : IsRegularField f D)
    (hdfdp : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ dfdpMatrix f z i j) D)
    (hp₀ : ContDiffOn ℝ 1 p₀ (Set.Icc 0 T)) (hx₀ : ∃ x, IsCauchySolOn f D x₀ T p₀ x) :
    InClassH f D x₀ T p₀ ↔
      ∀ τ ∈ Set.Icc 0 T, (dmat f D x₀ T p₀ τ).det = 0 →
        ∃ h ≠ 0, HasZeroAsympOrder (fun t ↦ (dmat f D x₀ T p₀ t).det) τ 1 h (Set.Icc 0 T) := by
  have hdet_c1 : ContDiffOn ℝ 1 (fun t ↦ (dmat f D x₀ T p₀ t).det) (Set.Icc 0 T) :=
    contDiffOn_det_dmat hT hf hdfdp hp₀ hx₀
  rw [inClassH_iff]
  constructor
  · intro hH τ hτ hdet
    have hbdet : (bmat f D x₀ T p₀ τ).det = 0 := by
      rw [det_bmat_eq_det_dmat_sq, hdet, zero_pow two_ne_zero]
    obtain ⟨h₀, hh₀, hasympB⟩ := hH τ hτ hbdet
    have hasymp_sq : HasZeroAsympOrder (fun t ↦ (dmat f D x₀ T p₀ t).det ^ 2)
        τ 2 (h₀ ^ 2) (Set.Icc 0 T) := by
      rw [hasZeroAsympOrder_iff]
      exact (hasZeroAsympOrder_iff.mp hasympB).congr (fun t ↦ by rw [det_bmat_eq_det_dmat_sq])
        fun _ ↦ rfl
    have hd : HasDerivWithinAt (fun t ↦ (dmat f D x₀ T p₀ t).det)
        (derivWithin (fun t ↦ (dmat f D x₀ T p₀ t).det) (Set.Icc 0 T) τ) (Set.Icc 0 T) τ :=
      (hdet_c1.differentiableOn one_ne_zero τ hτ).hasDerivWithinAt
    have hasymp_d : HasZeroAsympOrder (fun t ↦ (dmat f D x₀ T p₀ t).det)
        τ 1 (derivWithin (fun t ↦ (dmat f D x₀ T p₀ t).det) (Set.Icc 0 T) τ) (Set.Icc 0 T) :=
      hasZeroAsympOrder_one_of_hasDerivWithinAt hdet hd
    have hcoeff_sq : derivWithin (fun t ↦ (dmat f D x₀ T p₀ t).det) (Set.Icc 0 T) τ ^ 2 =
        h₀ ^ 2 :=
      hasZeroAsympOrder_coeff_unique (mem_closure_Icc_sdiff_singleton hT hτ)
        (hasZeroAsympOrder_sq hasymp_d) hasymp_sq
    have hh_ne : derivWithin (fun t ↦ (dmat f D x₀ T p₀ t).det) (Set.Icc 0 T) τ ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hcoeff_sq
      exact pow_ne_zero 2 hh₀.ne' hcoeff_sq.symm
    exact ⟨_, hh_ne, hasymp_d⟩
  · intro hD τ hτ hbdet
    have hdet : (dmat f D x₀ T p₀ τ).det = 0 := by
      rw [det_bmat_eq_det_dmat_sq] at hbdet
      exact sq_eq_zero_iff.mp hbdet
    obtain ⟨h, hh, hasymp⟩ := hD τ hτ hdet
    refine ⟨|h|, abs_pos.mpr hh, ?_⟩
    have hasymp_sq : HasZeroAsympOrder (fun t ↦ (dmat f D x₀ T p₀ t).det ^ 2)
        τ 2 (|h| ^ 2) (Set.Icc 0 T) := by
      simpa only [sq_abs] using hasZeroAsympOrder_sq hasymp
    rw [hasZeroAsympOrder_iff]
    exact (hasZeroAsympOrder_iff.mp hasymp_sq).congr (fun t ↦ by rw [det_bmat_eq_det_dmat_sq])
      fun _ ↦ rfl

end SquareComparison

end Papers.arxiv_2512_22053
