/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Faccio, Margherita Porcelli,
   Francesco Rinaldi, Martin Stoll, "Fast and Simple Multiclass Data Segmentation: An
   Eigendecomposition and Projection-Free Approach", arXiv:2508.09738,
   https://arxiv.org/abs/2508.09738, DOI: https://doi.org/10.1137/25m1787719. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import Papers.arxiv_2508_09738.FrankWolfeOracles

import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Order.Compact

/-!
# Greedy Frank–Wolfe Convergence Rate, Iteration Complexity, and Armijo Line Search

Convergence rate and worst-case iteration complexity of the Greedy Frank–Wolfe (GFW) method and
Armijo backtracking line search for penalty-based multiclass graph segmentation under standard Lean
axioms: reference conditional-gradient step sizes `ᾱ_k`, attained minimum duality gap `g_T^*` and
attained minimum penalized energy `E^* = \min_{U ∈ Σ} E(U)`, Bertsekas quadratic descent bound,
sublinear `O(T^{-1/2})` duality-gap convergence and `O(\mathrm{tol}^{-2})` iteration complexity
below `ε̃`, Armijo backtracking termination and sufficient decrease bridged to
`Optimization.SatisfiesArmijo`, nonstationary Armijo step-size lower bounds, and end-to-end Armijo
GFW convergence with the explicit smoothness constant `L̄`.

## Main declarations

* **Reference step size, minimum gap & attained minimum energy**: `fwRefStep`, `fwRefStep_mem_Icc`,
  `fwRefStep_mem_Ioc`, `gfwMinGap`, `gfwMinGap_le`, `le_gfwMinGap_iff`, `isLeast_gfwMinGap`,
  `penalizedEnergy_minVal`, `isLeast_penalizedEnergy_minVal`, `penalizedEnergy_minVal_le`,
  `penalizedEnergy_add_le_quad` (all in `Papers.arxiv_2508_09738`).
* **GFW sublinear convergence rate & `O(\mathrm{tol}^{-2})` complexity**: `gfw_minGap_le`,
  `IsGfwSequence.gfw_minGap_le`, `gfw_minGap_le_of_lt_threshold`, `gfw_minGap_lt_of_iter_bound`.
* **Armijo backtracking line search & end-to-end GFW rate**: `armijoRho`, `armijoRho_pos`,
  `armijoRho_lt_one`, `hasDerivAt_penalizedEnergy_line`, `IsArmijoStep`, `IsArmijoStep.unique`,
  `IsArmijoStep.mem_Ioc`, `IsArmijoStep.satisfiesArmijo`, `isArmijoStep_zero_right`,
  `exists_isArmijoStep_of_pos_gap`, `armijoStep_ge_and_descent`, `armijo_gfw_minGap_le`,
  `armijo_gfw_minGap_le_of_lt_threshold`.

## Source correspondence

* `main.tex` (`arXiv:2508.09738`),
  `\label{sec:projectionfreeapproaches}` (`\label{th:nonconvb}`, lines 464–481, 531) and
  Appendix D (`\label{c1}`, lines 964–1015): `fwRefStep`, `gfwMinGap`, `isLeast_gfwMinGap`,
  `penalizedEnergy_minVal`, `isLeast_penalizedEnergy_minVal`, `penalizedEnergy_minVal_le`,
  `penalizedEnergy_add_le_quad`, `gfw_minGap_le`, `IsGfwSequence.gfw_minGap_le`,
  `gfw_minGap_le_of_lt_threshold`, `gfw_minGap_lt_of_iter_bound`.
* `main.tex` (`arXiv:2508.09738`),
  `\label{sec:projectionfreeapproaches}` (`\label{eta}`, lines 485–509) and Appendix E
  (`\label{e11:std}`, lines 1017–1039): `armijoRho`, `armijoRho_pos`, `armijoRho_lt_one`,
  `hasDerivAt_penalizedEnergy_line`, `IsArmijoStep`, `IsArmijoStep.satisfiesArmijo`,
  `exists_isArmijoStep_of_pos_gap`, `armijoStep_ge_and_descent`, `armijo_gfw_minGap_le`,
  `armijo_gfw_minGap_le_of_lt_threshold`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_09738

open Finset Filter Matrix
open scoped Gradient InnerProductSpace Matrix.Norms.Frobenius Topology

/-! ### 1. Convergence Rate and Iteration Complexity of Greedy Frank–Wolfe -/

private lemma nonempty_class_of_mem_feasibleSet {V κ : Type*} [Fintype κ] [Nonempty V]
    {U : Matrix V κ ℝ} (hU : U ∈ feasibleSet V κ) : Nonempty κ := by
  let ⟨i₀⟩ := ‹Nonempty V›
  obtain ⟨j₀, _⟩ := rowSupport_nonempty_of_mem_stdSimplex (mem_feasibleSet.mp hU i₀)
  exact ⟨j₀⟩

section DefinitionsAndQuadBound
variable {V κ : Type*} [Fintype V] [Fintype κ]

private lemma mul_lt_one_of_lt_gfwPenaltyThreshold [DecidableEq V] [Nonempty V]
    {W : Matrix V V ℝ} {ω : V → ℝ} (hdenom : 0 < laplacianInfNorm W + omegaMax ω)
    {U0 : Matrix V κ ℝ} (hU0 : U0 ∈ feasibleSet V κ) {ε : ℝ}
    (hε_lt : ε < gfwPenaltyThreshold W κ ω) :
    ε * ((Fintype.card κ : ℝ) * (laplacianInfNorm W + omegaMax ω)) < 1 := by
  have _ : Nonempty κ := nonempty_class_of_mem_feasibleSet hU0
  have hK_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rwa [gfwPenaltyThreshold_def, lt_div_iff₀ (mul_pos hK_pos hdenom)] at hε_lt

/-- Reference conditional-gradient step size `ᾱ_k = \min(1, g / (L ‖D‖_F²))`. -/
noncomputable def fwRefStep (L g : ℝ) (D : Matrix V κ ℝ) : ℝ := min 1 (g / (L * ‖D‖ ^ 2))
/-- Definitional expansion of `fwRefStep`. -/
theorem fwRefStep_def (L g : ℝ) (D : Matrix V κ ℝ) :
    fwRefStep L g D = min 1 (g / (L * ‖D‖ ^ 2)) := by rfl
/-- For `0 < L`, `0 ≤ g`, and `D ≠ 0`, `fwRefStep L g D` lies in `[0, 1]`. -/
theorem fwRefStep_mem_Icc {L g : ℝ} {D : Matrix V κ ℝ} (hL : 0 < L) (hg : 0 ≤ g) (hD : D ≠ 0) :
    fwRefStep L g D ∈ Set.Icc 0 1 := by
  rw [fwRefStep_def]
  exact ⟨le_min zero_le_one (div_nonneg hg (mul_pos hL (sq_pos_of_pos (norm_pos_iff.mpr hD))).le),
    min_le_left _ _⟩
/-- For `0 < L`, `0 < g`, and `D ≠ 0`, `fwRefStep L g D` lies in `(0, 1]`. -/
theorem fwRefStep_mem_Ioc {L g : ℝ} {D : Matrix V κ ℝ} (hL : 0 < L) (hg : 0 < g) (hD : D ≠ 0) :
    fwRefStep L g D ∈ Set.Ioc 0 1 := by
  rw [fwRefStep_def]
  exact ⟨lt_min zero_lt_one (div_pos hg (mul_pos hL (sq_pos_of_pos (norm_pos_iff.mpr hD)))),
    min_le_left _ _⟩

/-- Minimum Frank–Wolfe duality gap `g_T^* = \min_{0 ≤ k < T} g_k` over the first `T`
iterations. -/
def gfwMinGap (g : ℕ → ℝ) (T : ℕ) (hT : 0 < T) : ℝ :=
  (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne') g
/-- Definitional expansion of `gfwMinGap`. -/
theorem gfwMinGap_def (g : ℕ → ℝ) (T : ℕ) (hT : 0 < T) :
    gfwMinGap g T hT = (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne') g := by rfl
/-- Every iterate `k < T` satisfies `gfwMinGap g T hT ≤ g k`. -/
theorem gfwMinGap_le (g : ℕ → ℝ) {T : ℕ} (hT : 0 < T) {k : ℕ} (hk : k < T) :
    gfwMinGap g T hT ≤ g k := by
  rw [gfwMinGap_def]; exact Finset.inf'_le g (Finset.mem_range.mpr hk)
/-- Greatest-lower-bound characterization of `gfwMinGap g T hT` over `0 ≤ k < T`. -/
@[simp, grind =] theorem le_gfwMinGap_iff {g : ℕ → ℝ} {T : ℕ} (hT : 0 < T) {c : ℝ} :
    c ≤ gfwMinGap g T hT ↔ ∀ k < T, c ≤ g k := by simp [gfwMinGap_def]
/-- `gfwMinGap g T hT` is the attained least element of `{g k | k < T}`. -/
theorem isLeast_gfwMinGap (g : ℕ → ℝ) {T : ℕ} (hT : 0 < T) :
    IsLeast (g '' {k : ℕ | k < T}) (gfwMinGap g T hT) := by
  refine ⟨?_, fun _ ⟨k, hk, hgk⟩ ↦ hgk ▸ gfwMinGap_le g hT hk⟩
  rw [gfwMinGap_def]
  obtain ⟨k, hk, hgk⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_range_iff.mpr hT.ne') g
  exact ⟨k, Finset.mem_range.mp hk, hgk.symm⟩

/-- Minimum value `E^* = \inf_{U ∈ Σ} E(U)` of `penalizedEnergy` over `feasibleSet V κ`. -/
noncomputable def penalizedEnergy_minVal [DecidableEq V] (W : Matrix V V ℝ) (ε : ℝ) (ω : V → ℝ)
    (UHat : Matrix V κ ℝ) : ℝ :=
  sInf (penalizedEnergy W ε ω UHat '' feasibleSet V κ)
/-- Definitional expansion of `penalizedEnergy_minVal`. -/
theorem penalizedEnergy_minVal_def [DecidableEq V] (W : Matrix V V ℝ) (ε : ℝ) (ω : V → ℝ)
    (UHat : Matrix V κ ℝ) :
    penalizedEnergy_minVal W ε ω UHat =
      sInf (penalizedEnergy W ε ω UHat '' feasibleSet V κ) := by rfl
/-- Over a nonempty class index type `κ` and symmetric weight matrix `W`, the minimum value
`E^* = \min_{U ∈ Σ} E(U)` is attained on the compact feasible set `feasibleSet V κ`. -/
theorem isLeast_penalizedEnergy_minVal [DecidableEq V] [Nonempty κ] {W : Matrix V V ℝ}
    (hW : W.IsSymm) (ε : ℝ) (ω : V → ℝ) (UHat : Matrix V κ ℝ) :
    IsLeast (penalizedEnergy W ε ω UHat '' feasibleSet V κ)
      (penalizedEnergy_minVal W ε ω UHat) := by
  rw [penalizedEnergy_minVal_def]
  exact (isCompact_feasibleSet.image (continuous_penalizedEnergy hW ε ω UHat)).isLeast_sInf
    (feasibleSet_nonempty.image _)
/-- Lower-bound property `E^* ≤ E(Z)` for every `Z ∈ feasibleSet V κ` when `W` is symmetric. -/
theorem penalizedEnergy_minVal_le [DecidableEq V] {W : Matrix V V ℝ} (hW : W.IsSymm) (ε : ℝ)
    (ω : V → ℝ) (UHat : Matrix V κ ℝ) {Z : Matrix V κ ℝ} (hZ : Z ∈ feasibleSet V κ) :
    penalizedEnergy_minVal W ε ω UHat ≤ penalizedEnergy W ε ω UHat Z := by
  rw [penalizedEnergy_minVal_def]
  exact csInf_le (isCompact_feasibleSet.image (continuous_penalizedEnergy hW ε ω UHat)).bddBelow
    ⟨Z, hZ, rfl⟩

/-- Quadratic Bertsekas descent bound `E(U + D) ≤ E(U) + ⟪∇ E(U), D⟫_F + (L / 2) ‖D‖_F²` under
`L`-Lipschitz continuity of `∇ E`. -/
theorem penalizedEnergy_add_le_quad [DecidableEq V] {W : Matrix V V ℝ} (hW : W.IsSymm)
    {ε L : ℝ} {ω : V → ℝ} {UHat : Matrix V κ ℝ}
    (hLip : ∀ U₁ U₂, ‖∇ (penalizedEnergy W ε ω UHat) U₁ - ∇ (penalizedEnergy W ε ω UHat) U₂‖ ≤
      L * ‖U₁ - U₂‖)
    (U D : Matrix V κ ℝ) :
    penalizedEnergy W ε ω UHat (U + D) ≤
      penalizedEnergy W ε ω UHat U + ⟪∇ (penalizedEnergy W ε ω UHat) U, D⟫_ℝ +
        (L / 2) * ‖D‖ ^ 2 := by
  have hpen : ε⁻¹ • (onesMatrix V κ - (2 : ℝ) • (U + D)) -
      ε⁻¹ • (onesMatrix V κ - (2 : ℝ) • U) = -((2 / ε) • D) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      onesMatrix_apply, smul_eq_mul, div_eq_mul_inv]; ring
  have hdiff : ∇ (penalizedEnergy W ε ω UHat) (U + D) - ∇ (penalizedEnergy W ε ω UHat) U =
      (symNormLaplacian W + fidelityMatrix ω - (2 / ε) • (1 : Matrix V V ℝ)) * D := by
    rw [gradient_penalizedEnergy hW, gradient_penalizedEnergy hW, Matrix.sub_mul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add, sub_add_eq_sub_sub, Matrix.mul_sub]
    calc _ = symNormLaplacian W * D + fidelityMatrix ω * D +
            (ε⁻¹ • (onesMatrix V κ - (2 : ℝ) • (U + D)) -
              ε⁻¹ • (onesMatrix V κ - (2 : ℝ) • U)) := by abel
      _ = _ := by rw [hpen]; abel
  have hquad : hessianQuadForm W ε ω D ≤ L * ‖D‖ ^ 2 := by
    rw [hessianQuadForm_def, ← hdiff, real_inner_comm]
    exact (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (hLip (U + D) U) (norm_nonneg D)).trans_eq
        (by rw [add_sub_cancel_left]; ring))
  linarith [penalizedEnergy_add_eq hW ε ω UHat U D]

private lemma lipschitz_const_pos_of_small_penalty [DecidableEq V] [Nonempty V] [Nonempty κ]
    {W : Matrix V V ℝ} (hW : W.IsSymm) (hW_nonneg : ∀ i j, 0 ≤ W i j)
    (hd : ∀ i, 0 < vertexDegree W i) {ω : V → ℝ} (hω : ∀ i, 0 ≤ ω i) {ε L : ℝ} (hε : 0 < ε)
    (hε_lt : ε * ((Fintype.card κ : ℝ) * (laplacianInfNorm W + omegaMax ω)) < 1)
    {UHat : Matrix V κ ℝ}
    (hLip : ∀ U₁ U₂, ‖∇ (penalizedEnergy W ε ω UHat) U₁ - ∇ (penalizedEnergy W ε ω UHat) U₂‖ ≤
      L * ‖U₁ - U₂‖) : 0 < L := by
  classical
  let ⟨i₀⟩ := ‹Nonempty V›
  let ⟨j₀⟩ := ‹Nonempty κ›
  let D : Matrix V κ ℝ := Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then 1 else 0
  have hD_ne : D ≠ 0 := fun h0 ↦ by simpa [D] using congrArg (fun M : Matrix V κ ℝ ↦ M i₀ j₀) h0
  have hK_ge1 : (1 : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨j₀⟩
  let hPSD := posSemidef_symNormLaplacian_add_fidelityMatrix hW hW_nonneg hd hω
  have hM_nn := add_nonneg (laplacianInfNorm_nonneg W) (omegaMax_nonneg hω)
  have hεBar : ε * hPSD.isHermitian.maxEigenvalue < 2 := by
    have h1 := mul_le_mul_of_nonneg_left
      (maxEigenvalue_symNormLaplacian_add_fidelityMatrix_le_infNorm hW hW_nonneg hd hω) hε.le
    nlinarith [mul_le_mul_of_nonneg_right hK_ge1 hM_nn]
  have hneg := hessianQuadForm_neg_of_ne_zero hW hW_nonneg hd hω hε le_rfl hεBar hD_ne
  have hdiff_ne : ∇ (penalizedEnergy W ε ω UHat) D - ∇ (penalizedEnergy W ε ω UHat) 0 ≠ 0 := by
    intro hzero
    have hexp₁ := penalizedEnergy_add_eq hW ε ω UHat 0 D
    have hexp₂ := penalizedEnergy_add_eq hW ε ω UHat D (-D)
    rw [zero_add] at hexp₁
    rw [add_neg_cancel, inner_neg_right, sub_eq_zero.mp hzero, hessianQuadForm_def,
      Matrix.mul_neg, inner_neg_left, inner_neg_right, neg_neg, ← hessianQuadForm_def] at hexp₂
    linarith
  have hle := hLip D 0; rw [sub_zero] at hle
  nlinarith [(norm_pos_iff.mpr hdiff_ne).trans_le hle, norm_pos_iff.mpr hD_ne]

private lemma gfw_iter_descent_step [DecidableEq V] {W : Matrix V V ℝ} (hW : W.IsSymm)
    {ω : V → ℝ} {UHat : Matrix V κ ℝ} {ε L ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (hLip : ∀ U₁ U₂, ‖∇ (penalizedEnergy W ε ω UHat) U₁ - ∇ (penalizedEnergy W ε ω UHat) U₂‖ ≤
      L * ‖U₁ - U₂‖)
    {Uk Sk : Matrix V κ ℝ} (hUk : Uk ∈ feasibleSet V κ) (hSk : Sk ∈ binaryFeasibleSet V κ)
    (hne : Sk ≠ Uk) {αk : ℝ} (hαk : αk ∈ Set.Ioc 0 1)
    (hstep : fwRefStep L (fwGap (∇ (penalizedEnergy W ε ω UHat) Uk) Uk Sk) (Sk - Uk) ≤ αk)
    (hdesc : ρ * fwRefStep L (fwGap (∇ (penalizedEnergy W ε ω UHat) Uk) Uk Sk) (Sk - Uk) *
        fwGap (∇ (penalizedEnergy W ε ω UHat) Uk) Uk Sk ≤
      penalizedEnergy W ε ω UHat Uk - penalizedEnergy W ε ω UHat (Uk + αk • (Sk - Uk))) :
    let g := fwGap (∇ (penalizedEnergy W ε ω UHat) Uk) Uk Sk
    min (ρ * g ^ 2 / (L * (2 * (Fintype.card V : ℝ)))) (g / 2) ≤
      penalizedEnergy W ε ω UHat Uk - penalizedEnergy W ε ω UHat (Uk + αk • (Sk - Uk)) := by
  let E := penalizedEnergy W ε ω UHat
  let D := Sk - Uk
  let g := fwGap (∇ E Uk) Uk Sk
  have hLD_pos : 0 < L * ‖D‖ ^ 2 :=
    mul_pos hL (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  by_cases hbar : fwRefStep L g D < 1
  · have hlt : g / (L * ‖D‖ ^ 2) < 1 := by
      by_contra! hge
      linarith [show fwRefStep L g D = 1 by rw [fwRefStep_def]; exact min_eq_left hge]
    have href_eq : fwRefStep L g D = g / (L * ‖D‖ ^ 2) := by
      rw [fwRefStep_def]; exact min_eq_right hlt.le
    have hdenom_le : L * ‖D‖ ^ 2 ≤ L * (2 * (Fintype.card V : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (frobenius_norm_sub_sq_le_two_card (binaryFeasibleSet_subset_feasibleSet hSk) hUk) hL.le
    have hfrac_ge : ρ * g ^ 2 / (L * (2 * (Fintype.card V : ℝ))) ≤
        ρ * (g / (L * ‖D‖ ^ 2)) * g := by
      rw [show ρ * (g / (L * ‖D‖ ^ 2)) * g = (ρ * g ^ 2) / (L * ‖D‖ ^ 2) by ring]
      exact div_le_div_of_nonneg_left (mul_nonneg hρ.le (sq_nonneg _)) hLD_pos hdenom_le
    exact (min_le_left _ _).trans (hfrac_ge.trans (href_eq ▸ hdesc))
  · push Not at hbar
    have href_one : fwRefStep L g D = 1 :=
      le_antisymm (by rw [fwRefStep_def]; exact min_le_left _ _) hbar
    have hα_one : αk = 1 := le_antisymm hαk.2 (href_one ▸ hstep)
    have h1_le_div : 1 ≤ g / (L * ‖D‖ ^ 2) :=
      hbar.trans (by rw [fwRefStep_def]; exact min_le_right _ _)
    have hLD_le_g : L * ‖D‖ ^ 2 ≤ g := by linarith [(le_div_iff₀ hLD_pos).mp h1_le_div]
    have hquad := penalizedEnergy_add_le_quad hW hLip Uk D
    have hinner : ⟪∇ E Uk, D⟫_ℝ = -g := by
      rw [show g = fwGap (∇ E Uk) Uk Sk from rfl, fwGap_def, neg_neg]
    have hcase2 : g / 2 ≤ E Uk - E (Uk + αk • (Sk - Uk)) := by
      change g / 2 ≤ E Uk - E (Uk + αk • D); rw [hα_one, one_smul]; linarith
    exact (min_le_right _ _).trans hcase2
end DefinitionsAndQuadBound

section GfwConvergenceRate
variable {V κ : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype κ] [DecidableEq κ]
  {W : Matrix V V ℝ} (hW : W.IsSymm) (hW_nonneg : ∀ i j, 0 ≤ W i j)
  (hd : ∀ i, 0 < vertexDegree W i) {ω : V → ℝ} (hω : ∀ i, 0 ≤ ω i)
  {UHat : Matrix V κ ℝ} (hUHat : UHat ∈ feasibleSet V κ)
include hW hW_nonneg hd hω hUHat

/-- Sublinear `O(T^{-1/2})` duality-gap convergence rate of Greedy Frank–Wolfe on `penalizedEnergy`
below the penalty threshold `ε |κ| (ρ^{\max} + d_ω^{\max}) < 1`, requiring the step-size and
descent conditions only on nonstationary iterations `S k ≠ U k`. -/
theorem gfw_minGap_le {ε L ρ : ℝ} (hε : 0 < ε)
    (hε_lt : ε * ((Fintype.card κ : ℝ) * (laplacianInfNorm W + omegaMax ω)) < 1)
    (hLip : ∀ U₁ U₂, ‖∇ (penalizedEnergy W ε ω UHat) U₁ - ∇ (penalizedEnergy W ε ω UHat) U₂‖ ≤
      L * ‖U₁ - U₂‖)
    (hρ : 0 < ρ) {U S : ℕ → Matrix V κ ℝ} {α : ℕ → ℝ} (hU0 : U 0 ∈ feasibleSet V κ)
    (hS : ∀ k, S k ∈ glmoSet (U k) (∇ (penalizedEnergy W ε ω UHat) (U k)))
    (hα : ∀ k, α k ∈ Set.Ioc 0 1) (hupd : ∀ k, U (k + 1) = U k + α k • (S k - U k))
    {T : ℕ} (hT : 0 < T)
    (hstep : ∀ k < T, S k ≠ U k →
      fwRefStep L (fwGap (∇ (penalizedEnergy W ε ω UHat) (U k)) (U k) (S k)) (S k - U k) ≤ α k)
    (hdesc : ∀ k < T, S k ≠ U k →
      ρ * fwRefStep L (fwGap (∇ (penalizedEnergy W ε ω UHat) (U k)) (U k) (S k)) (S k - U k) *
          fwGap (∇ (penalizedEnergy W ε ω UHat) (U k)) (U k) (S k) ≤
        penalizedEnergy W ε ω UHat (U k) -
          penalizedEnergy W ε ω UHat (U k + α k • (S k - U k))) :
    gfwMinGap (fun k ↦ fwGap (∇ (penalizedEnergy W ε ω UHat) (U k)) (U k) (S k)) T hT ≤
      max (Real.sqrt (L * (2 * (Fintype.card V : ℝ)) *
            (penalizedEnergy W ε ω UHat (U 0) - penalizedEnergy_minVal W ε ω UHat) /
              (ρ * (T : ℝ))))
        (2 * (penalizedEnergy W ε ω UHat (U 0) - penalizedEnergy_minVal W ε ω UHat) / (T : ℝ)) := by
  let E := penalizedEnergy W ε ω UHat
  let g : ℕ → ℝ := fun k ↦ fwGap (∇ E (U k)) (U k) (S k)
  have _ : Nonempty κ := nonempty_class_of_mem_feasibleSet hU0
  have hL_pos : 0 < L := lipschitz_const_pos_of_small_penalty hW hW_nonneg hd hω hε hε_lt hLip
  by_cases hex : ∃ k < T, S k = U k
  · obtain ⟨k, hkT, hk_eq⟩ := hex
    have hgk_zero : g k = 0 := by
      dsimp only [g]; rw [fwGap_def, hk_eq, sub_self, inner_zero_right, neg_zero]
    exact (gfwMinGap_le g hT hkT).trans
      (hgk_zero.trans_le ((Real.sqrt_nonneg _).trans (le_max_left _ _)))
  · push Not at hex
    have hfeas (k : ℕ) : U k ∈ feasibleSet V κ ∧ S k ∈ binaryFeasibleSet V κ :=
      gfwSequence_mem_feasibleSet_and_binary hU0 hS (fun n ↦ ⟨(hα n).1.le, (hα n).2⟩) hupd k
    have hg_nonneg (k : ℕ) : 0 ≤ g k :=
      fwGap_nonneg_of_mem_lmoSet (hfeas k).1
        ((glmoSet_eq_lmoSet hW hω hUHat (hfeas k).1 hε hε_lt) ▸ hS k)
    let gStar : ℝ := gfwMinGap g T hT
    have hgStar_nonneg : 0 ≤ gStar := (le_gfwMinGap_iff hT).mpr fun k _ ↦ hg_nonneg k
    have hiter_bound (k : ℕ) (hk : k < T) :
        min (ρ * g k ^ 2 / (L * (2 * (Fintype.card V : ℝ)))) (g k / 2) ≤
          E (U k) - E (U (k + 1)) := by
      rw [hupd k]
      exact gfw_iter_descent_step hW hL_pos hρ hLip (hfeas k).1 (hfeas k).2 (hex k hk) (hα k)
        (hstep k hk (hex k hk)) (hdesc k hk (hex k hk))
    have hmin_mono (k : ℕ) (hk : k < T) :
        min (ρ * gStar ^ 2 / (L * (2 * (Fintype.card V : ℝ)))) (gStar / 2) ≤
          min (ρ * g k ^ 2 / (L * (2 * (Fintype.card V : ℝ)))) (g k / 2) :=
      min_le_min
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hgStar_nonneg (gfwMinGap_le g hT hk) 2) hρ.le) (by positivity))
        (by linarith [gfwMinGap_le g hT hk])
    have htel : ∑ k ∈ Finset.range T, (E (U k) - E (U (k + 1))) = E (U 0) - E (U T) := by
      simpa using Finset.sum_range_sub' (fun k ↦ E (U k)) T
    have hsum_bound : (T : ℝ) *
        min (ρ * gStar ^ 2 / (L * (2 * (Fintype.card V : ℝ)))) (gStar / 2) ≤
          E (U 0) - penalizedEnergy_minVal W ε ω UHat := by
      calc (T : ℝ) * min (ρ * gStar ^ 2 / (L * (2 * (Fintype.card V : ℝ)))) (gStar / 2)
          = ∑ _ ∈ Finset.range T,
              min (ρ * gStar ^ 2 / (L * (2 * (Fintype.card V : ℝ)))) (gStar / 2) := by simp
        _ ≤ ∑ k ∈ Finset.range T, (E (U k) - E (U (k + 1))) :=
            Finset.sum_le_sum fun k hk ↦
              (hmin_mono k (Finset.mem_range.mp hk)).trans (hiter_bound k (Finset.mem_range.mp hk))
        _ = E (U 0) - E (U T) := htel
        _ ≤ E (U 0) - penalizedEnergy_minVal W ε ω UHat := by
            linarith [penalizedEnergy_minVal_le hW ε ω UHat (hfeas T).1]
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hV_pos : (0 : ℝ) < 2 * (Fintype.card V : ℝ) := by
      have : 0 < Fintype.card V := Fintype.card_pos; positivity
    rcases min_cases (ρ * gStar ^ 2 / (L * (2 * (Fintype.card V : ℝ)))) (gStar / 2) with
      ⟨hmin_eq, _⟩ | ⟨hmin_eq, _⟩
    · rw [hmin_eq] at hsum_bound
      refine (Real.le_sqrt_of_sq_le ?_).trans (le_max_left _ _)
      rw [le_div_iff₀ (mul_pos hρ hT_pos)]
      have hmul := mul_le_mul_of_nonneg_right hsum_bound (mul_pos hL_pos hV_pos).le
      have hcancel : (T : ℝ) * (ρ * gStar ^ 2 / (L * (2 * (Fintype.card V : ℝ)))) *
          (L * (2 * (Fintype.card V : ℝ))) = (T : ℝ) * (ρ * gStar ^ 2) := by
        field_simp [(mul_pos hL_pos hV_pos).ne']
      linarith
    · rw [hmin_eq] at hsum_bound
      exact ((le_div_iff₀ hT_pos).mpr (by linarith)).trans (le_max_right _ _)

/-- Bundled `IsGfwSequence` form of `gfw_minGap_le`. -/
theorem IsGfwSequence.gfw_minGap_le {ε L ρ : ℝ} (hε : 0 < ε)
    (hε_lt : ε * ((Fintype.card κ : ℝ) * (laplacianInfNorm W + omegaMax ω)) < 1)
    (hLip : ∀ U₁ U₂, ‖∇ (penalizedEnergy W ε ω UHat) U₁ - ∇ (penalizedEnergy W ε ω UHat) U₂‖ ≤
      L * ‖U₁ - U₂‖)
    (hρ : 0 < ρ) {U S : ℕ → Matrix V κ ℝ} {α : ℕ → ℝ}
    (hseq : IsGfwSequence (fun k ↦ ∇ (penalizedEnergy W ε ω UHat) (U k)) U S α)
    {T : ℕ} (hT : 0 < T)
    (hstep : ∀ k < T, S k ≠ U k →
      fwRefStep L (fwGap (∇ (penalizedEnergy W ε ω UHat) (U k)) (U k) (S k)) (S k - U k) ≤ α k)
    (hdesc : ∀ k < T, S k ≠ U k →
      ρ * fwRefStep L (fwGap (∇ (penalizedEnergy W ε ω UHat) (U k)) (U k) (S k)) (S k - U k) *
          fwGap (∇ (penalizedEnergy W ε ω UHat) (U k)) (U k) (S k) ≤
        penalizedEnergy W ε ω UHat (U k) -
          penalizedEnergy W ε ω UHat (U k + α k • (S k - U k))) :
    gfwMinGap (fun k ↦ fwGap (∇ (penalizedEnergy W ε ω UHat) (U k)) (U k) (S k)) T hT ≤
      max (Real.sqrt (L * (2 * (Fintype.card V : ℝ)) *
            (penalizedEnergy W ε ω UHat (U 0) - penalizedEnergy_minVal W ε ω UHat) /
              (ρ * (T : ℝ))))
        (2 * (penalizedEnergy W ε ω UHat (U 0) - penalizedEnergy_minVal W ε ω UHat) / (T : ℝ)) := by
  obtain ⟨hU0, hS, hα, hupd⟩ := isGfwSequence_iff.mp hseq
  exact Papers.arxiv_2508_09738.gfw_minGap_le hW hW_nonneg hd hω hUHat hε hε_lt hLip hρ hU0 hS
    hα hupd hT hstep hdesc

/-- Literal penalty-threshold form of `gfw_minGap_le` under `0 < laplacianInfNorm W + omegaMax ω`
and `0 < ε < gfwPenaltyThreshold W κ ω`. -/
theorem gfw_minGap_le_of_lt_threshold (hdenom : 0 < laplacianInfNorm W + omegaMax ω)
    {ε L ρ : ℝ} (hε : 0 < ε) (hε_lt : ε < gfwPenaltyThreshold W κ ω)
    (hLip : ∀ U₁ U₂, ‖∇ (penalizedEnergy W ε ω UHat) U₁ - ∇ (penalizedEnergy W ε ω UHat) U₂‖ ≤
      L * ‖U₁ - U₂‖)
    (hρ : 0 < ρ) {U S : ℕ → Matrix V κ ℝ} {α : ℕ → ℝ} (hU0 : U 0 ∈ feasibleSet V κ)
    (hS : ∀ k, S k ∈ glmoSet (U k) (∇ (penalizedEnergy W ε ω UHat) (U k)))
    (hα : ∀ k, α k ∈ Set.Ioc 0 1) (hupd : ∀ k, U (k + 1) = U k + α k • (S k - U k))
    {T : ℕ} (hT : 0 < T)
    (hstep : ∀ k < T, S k ≠ U k →
      fwRefStep L (fwGap (∇ (penalizedEnergy W ε ω UHat) (U k)) (U k) (S k)) (S k - U k) ≤ α k)
    (hdesc : ∀ k < T, S k ≠ U k →
      ρ * fwRefStep L (fwGap (∇ (penalizedEnergy W ε ω UHat) (U k)) (U k) (S k)) (S k - U k) *
          fwGap (∇ (penalizedEnergy W ε ω UHat) (U k)) (U k) (S k) ≤
        penalizedEnergy W ε ω UHat (U k) -
          penalizedEnergy W ε ω UHat (U k + α k • (S k - U k))) :
    gfwMinGap (fun k ↦ fwGap (∇ (penalizedEnergy W ε ω UHat) (U k)) (U k) (S k)) T hT ≤
      max (Real.sqrt (L * (2 * (Fintype.card V : ℝ)) *
            (penalizedEnergy W ε ω UHat (U 0) - penalizedEnergy_minVal W ε ω UHat) /
              (ρ * (T : ℝ))))
        (2 * (penalizedEnergy W ε ω UHat (U 0) - penalizedEnergy_minVal W ε ω UHat) / (T : ℝ)) :=
  gfw_minGap_le hW hW_nonneg hd hω hUHat hε
    (mul_lt_one_of_lt_gfwPenaltyThreshold hdenom hU0 hε_lt) hLip hρ hU0 hS hα hupd hT hstep hdesc

/-- Iteration-complexity bound `O(\mathrm{tol}^{-2})` for Greedy Frank–Wolfe: whenever `T` exceeds
`\max(L · 2 |V| (E(U_0) - E^*) / (ρ · \mathrm{tol}^2), 2 (E(U_0) - E^*) / \mathrm{tol})`, the
minimum duality gap satisfies `g_T^* < \mathrm{tol}`. -/
theorem gfw_minGap_lt_of_iter_bound {ε L ρ tol : ℝ} (hε : 0 < ε)
    (hε_lt : ε * ((Fintype.card κ : ℝ) * (laplacianInfNorm W + omegaMax ω)) < 1)
    (hLip : ∀ U₁ U₂, ‖∇ (penalizedEnergy W ε ω UHat) U₁ - ∇ (penalizedEnergy W ε ω UHat) U₂‖ ≤
      L * ‖U₁ - U₂‖)
    (hρ : 0 < ρ) (htol : 0 < tol) {U S : ℕ → Matrix V κ ℝ} {α : ℕ → ℝ}
    (hU0 : U 0 ∈ feasibleSet V κ)
    (hS : ∀ k, S k ∈ glmoSet (U k) (∇ (penalizedEnergy W ε ω UHat) (U k)))
    (hα : ∀ k, α k ∈ Set.Ioc 0 1) (hupd : ∀ k, U (k + 1) = U k + α k • (S k - U k))
    {T : ℕ} (hT : 0 < T)
    (hstep : ∀ k < T, S k ≠ U k →
      fwRefStep L (fwGap (∇ (penalizedEnergy W ε ω UHat) (U k)) (U k) (S k)) (S k - U k) ≤ α k)
    (hdesc : ∀ k < T, S k ≠ U k →
      ρ * fwRefStep L (fwGap (∇ (penalizedEnergy W ε ω UHat) (U k)) (U k) (S k)) (S k - U k) *
          fwGap (∇ (penalizedEnergy W ε ω UHat) (U k)) (U k) (S k) ≤
        penalizedEnergy W ε ω UHat (U k) -
          penalizedEnergy W ε ω UHat (U k + α k • (S k - U k)))
    (hiter : max (L * (2 * (Fintype.card V : ℝ)) *
          (penalizedEnergy W ε ω UHat (U 0) - penalizedEnergy_minVal W ε ω UHat) / (ρ * tol ^ 2))
        (2 * (penalizedEnergy W ε ω UHat (U 0) - penalizedEnergy_minVal W ε ω UHat) / tol) <
      (T : ℝ)) :
    gfwMinGap (fun k ↦ fwGap (∇ (penalizedEnergy W ε ω UHat) (U k)) (U k) (S k)) T hT < tol := by
  have hrate := gfw_minGap_le hW hW_nonneg hd hω hUHat hε hε_lt hLip hρ hU0 hS hα hupd hT hstep
    hdesc
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hiter₁ := (le_max_left _ _).trans_lt hiter
  have hiter₂ := (le_max_right _ _).trans_lt hiter
  have h1_lt : L * (2 * (Fintype.card V : ℝ)) *
      (penalizedEnergy W ε ω UHat (U 0) - penalizedEnergy_minVal W ε ω UHat) / (ρ * (T : ℝ)) <
        tol ^ 2 := by
    rw [div_lt_iff₀ (mul_pos hρ hT_pos)]
    rw [div_lt_iff₀ (mul_pos hρ (sq_pos_of_pos htol))] at hiter₁; linarith
  have hsqrt_lt : Real.sqrt (L * (2 * (Fintype.card V : ℝ)) *
      (penalizedEnergy W ε ω UHat (U 0) - penalizedEnergy_minVal W ε ω UHat) / (ρ * (T : ℝ))) <
        tol := by
    have _ : Nonempty κ := nonempty_class_of_mem_feasibleSet hU0
    have hL_pos := lipschitz_const_pos_of_small_penalty hW hW_nonneg hd hω hε hε_lt hLip
    have hdiff_nn := sub_nonneg.mpr (penalizedEnergy_minVal_le hW ε ω UHat hU0)
    exact (Real.sqrt_lt_sqrt (by positivity) h1_lt).trans_eq (Real.sqrt_sq htol.le)
  have hlin_lt : 2 * (penalizedEnergy W ε ω UHat (U 0) - penalizedEnergy_minVal W ε ω UHat) /
      (T : ℝ) < tol := by
    rw [div_lt_iff₀ hT_pos]; rw [div_lt_iff₀ htol] at hiter₂; linarith
  exact hrate.trans_lt (max_lt hsqrt_lt hlin_lt)
end GfwConvergenceRate

/-! ### 2. Armijo Backtracking Line Search and End-to-End GFW Rate -/

section ArmijoRho
/-- Armijo sufficient-decrease factor `ρ(γ, δ) = γ \min(1, 2 δ (1 - γ))`. -/
def armijoRho (γ δ : ℝ) : ℝ := γ * min 1 (2 * δ * (1 - γ))
/-- Definitional expansion of `armijoRho`. -/
theorem armijoRho_def (γ δ : ℝ) : armijoRho γ δ = γ * min 1 (2 * δ * (1 - γ)) := by rfl
/-- Positivity `0 < armijoRho γ δ` for `γ ∈ Set.Ioo 0 1` and `δ ∈ Set.Ioo 0 1`. -/
theorem armijoRho_pos {γ δ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioo 0 1) :
    0 < armijoRho γ δ := by
  rw [armijoRho_def]
  exact mul_pos hγ.1 (lt_min zero_lt_one (mul_pos (mul_pos two_pos hδ.1) (sub_pos.mpr hγ.2)))
/-- Strict upper bound `armijoRho γ δ < 1` for `γ ∈ Set.Ioo 0 1`. -/
theorem armijoRho_lt_one {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (δ : ℝ) : armijoRho γ δ < 1 := by
  rw [armijoRho_def]
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hγ.1.le).trans_lt (by linarith [hγ.2])
end ArmijoRho

section ArmijoBacktracking
variable {V κ : Type*} [Fintype V] [Fintype κ]

private lemma frobenius_inner_smul_left_real (t : ℝ) (A B : Matrix V κ ℝ) :
    ⟪t • A, B⟫_ℝ = t * ⟪A, B⟫_ℝ := by simpa using Matrix.frobenius_inner_smul_left t A B
private lemma frobenius_inner_smul_right_real (t : ℝ) (A B : Matrix V κ ℝ) :
    ⟪A, t • B⟫_ℝ = t * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_smul_left_real, real_inner_comm]
private lemma hessianQuadForm_smul_eq' [DecidableEq V] (W : Matrix V V ℝ) (ε : ℝ) (ω : V → ℝ)
    (t : ℝ) (D : Matrix V κ ℝ) :
    hessianQuadForm W ε ω (t • D) = t ^ 2 * hessianQuadForm W ε ω D := by
  rw [hessianQuadForm_def, hessianQuadForm_def, Matrix.mul_smul, frobenius_inner_smul_left_real,
    frobenius_inner_smul_right_real]; ring

/-- Exact one-dimensional derivative of `t ↦ penalizedEnergy W ε ω UHat (U + t • D)` at `t`. -/
theorem hasDerivAt_penalizedEnergy_line [DecidableEq V] {W : Matrix V V ℝ} (hW : W.IsSymm)
    (ε : ℝ) (ω : V → ℝ) (UHat U D : Matrix V κ ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ penalizedEnergy W ε ω UHat (U + s • D))
      ⟪∇ (penalizedEnergy W ε ω UHat) (U + t • D), D⟫_ℝ t := by
  let E := penalizedEnergy W ε ω UHat
  let q := hessianQuadForm W ε ω D
  let C : ℝ := |(1 / 2 : ℝ) * q| + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine hasDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hc hC)] with h hh
  have hh_lt : |h| < c / C := by simpa [Real.norm_eq_abs] using Metric.mem_ball.mp hh
  have hCh : C * |h| ≤ c := by linarith [(lt_div_iff₀ hC).mp hh_lt]
  have hshift : U + (t + h) • D = (U + t • D) + h • D := by rw [add_smul, add_assoc]
  have hexp := penalizedEnergy_add_eq hW ε ω UHat (U + t • D) (h • D)
  rw [frobenius_inner_smul_right_real, hessianQuadForm_smul_eq'] at hexp
  have hrem : E (U + (t + h) • D) - E (U + t • D) - h • ⟪∇ E (U + t • D), D⟫_ℝ =
      ((1 / 2 : ℝ) * q) * h ^ 2 := by
    rw [hshift]; dsimp only [E, q] at *; simp only [smul_eq_mul]; linarith
  change ‖E (U + (t + h) • D) - E (U + t • D) - h • ⟪∇ E (U + t • D), D⟫_ℝ‖ ≤ c * ‖h‖
  rw [hrem, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow]
  calc |(1 / 2 : ℝ) * q| * |h| ^ 2 ≤ (C * |h|) * |h| := by dsimp only [C]; nlinarith [abs_nonneg h]
    _ ≤ c * |h| := mul_le_mul_of_nonneg_right hCh (abs_nonneg h)

/-- Armijo backtracking step-size predicate: `α = δ^j` for the smallest nonnegative integer `j`
satisfying `f U - f (U + δ^j • D) ≥ -γ δ^j ⟪∇ f U, D⟫_F`. -/
def IsArmijoStep (f : Matrix V κ ℝ → ℝ) (U D : Matrix V κ ℝ) (γ δ α : ℝ) : Prop :=
  ∃ j : ℕ, α = δ ^ j ∧ f U - f (U + (δ ^ j) • D) ≥ -γ * (δ ^ j) * ⟪∇ f U, D⟫_ℝ ∧
    ∀ i < j, f U - f (U + (δ ^ i) • D) < -γ * (δ ^ i) * ⟪∇ f U, D⟫_ℝ
/-- Definitional expansion of `IsArmijoStep`. -/
theorem isArmijoStep_def (f : Matrix V κ ℝ → ℝ) (U D : Matrix V κ ℝ) (γ δ α : ℝ) :
    IsArmijoStep f U D γ δ α =
      (∃ j : ℕ, α = δ ^ j ∧ f U - f (U + (δ ^ j) • D) ≥ -γ * (δ ^ j) * ⟪∇ f U, D⟫_ℝ ∧
        ∀ i < j, f U - f (U + (δ ^ i) • D) < -γ * (δ ^ i) * ⟪∇ f U, D⟫_ℝ) := by rfl
/-- Logical equivalence characterization of `IsArmijoStep`. -/
@[simp, grind =] theorem isArmijoStep_iff {f : Matrix V κ ℝ → ℝ} {U D : Matrix V κ ℝ}
    {γ δ α : ℝ} :
    IsArmijoStep f U D γ δ α ↔
      ∃ j : ℕ, α = δ ^ j ∧ f U - f (U + (δ ^ j) • D) ≥ -γ * (δ ^ j) * ⟪∇ f U, D⟫_ℝ ∧
        ∀ i < j, f U - f (U + (δ ^ i) • D) < -γ * (δ ^ i) * ⟪∇ f U, D⟫_ℝ := by rfl
/-- Uniqueness of the Armijo backtracking step size. -/
theorem IsArmijoStep.unique {f : Matrix V κ ℝ → ℝ} {U D : Matrix V κ ℝ} {γ δ α₁ α₂ : ℝ}
    (h₁ : IsArmijoStep f U D γ δ α₁) (h₂ : IsArmijoStep f U D γ δ α₂) : α₁ = α₂ := by
  rcases h₁ with ⟨j₁, rfl, hge₁, hlt₁⟩; rcases h₂ with ⟨j₂, rfl, hge₂, hlt₂⟩
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · linarith [hge₁, hlt₂ j₁ hlt]
  · rfl
  · linarith [hge₂, hlt₁ j₂ hgt]
/-- For `δ ∈ Set.Ioo 0 1`, any Armijo step size `α` lies in `Set.Ioc 0 1`. -/
theorem IsArmijoStep.mem_Ioc {f : Matrix V κ ℝ → ℝ} {U D : Matrix V κ ℝ} {γ δ α : ℝ}
    (hδ : δ ∈ Set.Ioo 0 1) (h : IsArmijoStep f U D γ δ α) : α ∈ Set.Ioc 0 1 := by
  rcases h with ⟨j, rfl, _, _⟩; exact ⟨pow_pos hδ.1 j, pow_le_one₀ hδ.1.le hδ.2.le⟩
/-- At zero search direction `D = 0`, Armijo backtracking accepts `j = 0` (`α = 1`). -/
theorem isArmijoStep_zero_right (f : Matrix V κ ℝ → ℝ) (U : Matrix V κ ℝ) (γ δ : ℝ) :
    IsArmijoStep f U 0 γ δ 1 := by
  exact ⟨0, (pow_zero δ).symm, by simp, fun i hi ↦ False.elim (Nat.not_lt_zero i hi)⟩

/-- Every Armijo backtracking step size on `penalizedEnergy` satisfies the canonical scalar
line-search Armijo condition `Optimization.SatisfiesArmijo` along `t ↦ E(U + t • D)`. -/
theorem IsArmijoStep.satisfiesArmijo [DecidableEq V] {W : Matrix V V ℝ} (hW : W.IsSymm)
    {ε : ℝ} {ω : V → ℝ} {UHat U D : Matrix V κ ℝ} {γ δ α : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (h : IsArmijoStep (penalizedEnergy W ε ω UHat) U D γ δ α) :
    Optimization.SatisfiesArmijo
      (fun t : ℝ ↦ penalizedEnergy W ε ω UHat (U + t • D)) γ α := by
  have hderiv0 : HasDerivAt (fun t : ℝ ↦ penalizedEnergy W ε ω UHat (U + t • D))
      ⟪∇ (penalizedEnergy W ε ω UHat) U, D⟫_ℝ 0 := by
    simpa using hasDerivAt_penalizedEnergy_line hW ε ω UHat U D 0
  rw [Optimization.satisfiesArmijo_iff_of_hasDerivAt hderiv0]
  rcases h with ⟨j, rfl, hge, _⟩
  refine ⟨pow_pos hδ.1 j, ?_⟩; simp only [zero_smul, add_zero]; linarith

/-- Finite termination of Armijo backtracking on `penalizedEnergy` whenever `-⟪∇ E(U), D⟫_F > 0`,
`γ ∈ Set.Ioo 0 1`, and `δ ∈ Set.Ioo 0 1`. -/
theorem exists_isArmijoStep_of_pos_gap [DecidableEq V] {W : Matrix V V ℝ} (hW : W.IsSymm)
    (ε : ℝ) (ω : V → ℝ) (UHat U D : Matrix V κ ℝ) {γ δ : ℝ} (hγ : γ ∈ Set.Ioo 0 1)
    (hδ : δ ∈ Set.Ioo 0 1) (hgap : 0 < -⟪∇ (penalizedEnergy W ε ω UHat) U, D⟫_ℝ) :
    ∃ α : ℝ, IsArmijoStep (penalizedEnergy W ε ω UHat) U D γ δ α := by
  classical
  let E := penalizedEnergy W ε ω UHat
  let g : ℝ := -⟪∇ E U, D⟫_ℝ
  let q : ℝ := hessianQuadForm W ε ω D
  have hexp (t : ℝ) : E U - E (U + t • D) = t * g - (1 / 2) * t ^ 2 * q := by
    have h1 := penalizedEnergy_add_eq hW ε ω UHat U (t • D)
    rw [frobenius_inner_smul_right_real, hessianQuadForm_smul_eq'] at h1
    dsimp only [E, g, q] at *; linarith
  have hex : ∃ j : ℕ, E U - E (U + (δ ^ j) • D) ≥ -γ * (δ ^ j) * ⟪∇ E U, D⟫_ℝ := by
    by_cases hq : q ≤ 0
    · refine ⟨0, ?_⟩; simp only [pow_zero]; have h0 := hexp 1
      rw [show -γ * 1 * ⟪∇ E U, D⟫_ℝ = γ * g by dsimp only [g]; ring]
      nlinarith [sub_pos.mpr hγ.2]
    · push Not at hq
      have hpos_r : 0 < 2 * (1 - γ) * g / q :=
        div_pos (mul_pos (mul_pos two_pos (sub_pos.mpr hγ.2)) hgap) hq
      obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hpos_r hδ.2
      refine ⟨j, ?_⟩
      have hqj : (δ ^ j) * q < 2 * (1 - γ) * g := (lt_div_iff₀ hq).mp hj
      have hj_exp := hexp (δ ^ j)
      rw [show -γ * (δ ^ j) * ⟪∇ E U, D⟫_ℝ = γ * (δ ^ j) * g by dsimp only [g]; ring]
      nlinarith [mul_lt_mul_of_pos_left hqj (pow_pos hδ.1 j)]
  let j₀ := Nat.find hex
  exact ⟨δ ^ j₀, j₀, rfl, Nat.find_spec hex, fun i hi ↦ not_le.mp (Nat.find_min hex hi)⟩

/-- Armijo step-size lower bounds and sufficient-decrease guarantee for `penalizedEnergy` along any
nonzero search direction `D ≠ 0`. -/
theorem armijoStep_ge_and_descent [DecidableEq V] {W : Matrix V V ℝ} (hW : W.IsSymm)
    {ε L : ℝ} {ω : V → ℝ} {UHat U D : Matrix V κ ℝ} (hL : 0 < L)
    (hLip : ∀ U₁ U₂, ‖∇ (penalizedEnergy W ε ω UHat) U₁ - ∇ (penalizedEnergy W ε ω UHat) U₂‖ ≤
      L * ‖U₁ - U₂‖)
    {γ δ α : ℝ} (hγ : γ ∈ Set.Ioo 0 (1 / 2)) (hδ : δ ∈ Set.Ioo 0 1) (hD : D ≠ 0)
    (hg : 0 ≤ -⟪∇ (penalizedEnergy W ε ω UHat) U, D⟫_ℝ)
    (harm : IsArmijoStep (penalizedEnergy W ε ω UHat) U D γ δ α) :
    let g := -⟪∇ (penalizedEnergy W ε ω UHat) U, D⟫_ℝ
    min 1 (2 * δ * (1 - γ) * (g / (L * ‖D‖ ^ 2))) ≤ α ∧
      min 1 (2 * δ * (1 - γ)) * fwRefStep L g D ≤
        min 1 (2 * δ * (1 - γ) * (g / (L * ‖D‖ ^ 2))) ∧
      armijoRho γ δ * fwRefStep L g D * g ≤
        penalizedEnergy W ε ω UHat U - penalizedEnergy W ε ω UHat (U + α • D) ∧
      armijoRho γ δ < 1 := by
  let E := penalizedEnergy W ε ω UHat
  let g : ℝ := -⟪∇ E U, D⟫_ℝ
  have hγ1 : γ ∈ Set.Ioo 0 1 := ⟨hγ.1, by linarith [hγ.2]⟩
  have hc_pos : 0 < 2 * δ * (1 - γ) := mul_pos (mul_pos two_pos hδ.1) (by linarith [hγ.2])
  have hLD_pos : 0 < L * ‖D‖ ^ 2 := mul_pos hL (sq_pos_of_pos (norm_pos_iff.mpr hD))
  rcases harm with ⟨j, rfl, hge, hlt⟩
  have h1 : min 1 (2 * δ * (1 - γ) * (g / (L * ‖D‖ ^ 2))) ≤ δ ^ j := by
    cases j with
    | zero => rw [pow_zero]; exact min_le_left _ _
    | succ m =>
      have hfail := hlt m (Nat.lt_succ_self m)
      have hdm_pos : 0 < δ ^ m := pow_pos hδ.1 m
      have hquad := penalizedEnergy_add_le_quad hW hLip U ((δ ^ m) • D)
      rw [show ⟪∇ E U, (δ ^ m) • D⟫_ℝ = -(δ ^ m) * g by
            rw [frobenius_inner_smul_right_real]; dsimp only [g]; ring,
          show ‖(δ ^ m) • D‖ ^ 2 = (δ ^ m) ^ 2 * ‖D‖ ^ 2 by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hdm_pos, mul_pow]] at hquad
      have hfail' : E U - E (U + (δ ^ m) • D) < γ * (δ ^ m) * g := by
        have : -γ * (δ ^ m) * ⟪∇ E U, D⟫_ℝ = γ * (δ ^ m) * g := by dsimp only [g]; ring
        linarith
      have hdiv_lt : 2 * (1 - γ) * (g / (L * ‖D‖ ^ 2)) < δ ^ m := by
        rw [← mul_div_assoc]; exact (div_lt_iff₀ hLD_pos).mpr (by nlinarith [hdm_pos])
      have hmul_lt : 2 * δ * (1 - γ) * (g / (L * ‖D‖ ^ 2)) < δ ^ (m + 1) := by
        rw [pow_succ' δ m]; linarith [mul_lt_mul_of_pos_left hdiv_lt hδ.1]
      exact (min_le_right _ _).trans hmul_lt.le
  have h2 : min 1 (2 * δ * (1 - γ)) * fwRefStep L g D ≤
      min 1 (2 * δ * (1 - γ) * (g / (L * ‖D‖ ^ 2))) := by
    rw [fwRefStep_def]
    have href_nn : 0 ≤ min 1 (g / (L * ‖D‖ ^ 2)) := le_min zero_le_one (div_nonneg hg hLD_pos.le)
    exact le_min ((mul_le_mul (min_le_left _ _) (min_le_left _ _) href_nn zero_le_one).trans_eq
      (mul_one 1)) (mul_le_mul (min_le_right _ _) (min_le_right _ _) href_nn hc_pos.le)
  have h3 : armijoRho γ δ * fwRefStep L g D * g ≤ E U - E (U + (δ ^ j) • D) := by
    have hge' : γ * (δ ^ j) * g ≤ E U - E (U + (δ ^ j) • D) := by
      have : -γ * (δ ^ j) * ⟪∇ E U, D⟫_ℝ = γ * (δ ^ j) * g := by dsimp only [g]; ring
      linarith
    calc armijoRho γ δ * fwRefStep L g D * g
        = γ * (min 1 (2 * δ * (1 - γ)) * fwRefStep L g D) * g := by rw [armijoRho_def]; ring
      _ ≤ γ * (δ ^ j) * g :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h2.trans h1) hγ.1.le) hg
      _ ≤ E U - E (U + (δ ^ j) • D) := hge'
  exact ⟨h1, h2, h3, armijoRho_lt_one hγ1 δ⟩
end ArmijoBacktracking

section ArmijoGfwRate
variable {V κ : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype κ] [DecidableEq κ]
  {W : Matrix V V ℝ} (hW : W.IsSymm) (hW_nonneg : ∀ i j, 0 ≤ W i j)
  (hd : ∀ i, 0 < vertexDegree W i) {ω : V → ℝ} (hω : ∀ i, 0 ≤ ω i)
  {UHat : Matrix V κ ℝ} (hUHat : UHat ∈ feasibleSet V κ)
include hW hW_nonneg hd hω hUHat

/-- End-to-end sublinear convergence rate for Greedy Frank–Wolfe equipped with Armijo backtracking
line search, using the explicit smoothness constant `gradLipschitzBound hW ε ω` and rescaled
Lipschitz constant `L̃ = gradLipschitzBound hW ε ω / \min(1, 2 δ (1 - γ))`. -/
theorem armijo_gfw_minGap_le {ε γ δ : ℝ} (hε : 0 < ε)
    (hε_lt : ε * ((Fintype.card κ : ℝ) * (laplacianInfNorm W + omegaMax ω)) < 1)
    (hγ : γ ∈ Set.Ioo 0 (1 / 2)) (hδ : δ ∈ Set.Ioo 0 1)
    {U S : ℕ → Matrix V κ ℝ} {α : ℕ → ℝ} (hU0 : U 0 ∈ feasibleSet V κ)
    (hS : ∀ k, S k ∈ glmoSet (U k) (∇ (penalizedEnergy W ε ω UHat) (U k)))
    (harm : ∀ k, IsArmijoStep (penalizedEnergy W ε ω UHat) (U k) (S k - U k) γ δ (α k))
    (hupd : ∀ k, U (k + 1) = U k + α k • (S k - U k)) {T : ℕ} (hT : 0 < T) :
    let c := min 1 (2 * δ * (1 - γ))
    let LTilde := gradLipschitzBound hW ε ω / c
    gfwMinGap (fun k ↦ fwGap (∇ (penalizedEnergy W ε ω UHat) (U k)) (U k) (S k)) T hT ≤
      max (Real.sqrt (LTilde * (2 * (Fintype.card V : ℝ)) *
            (penalizedEnergy W ε ω UHat (U 0) - penalizedEnergy_minVal W ε ω UHat) /
              (armijoRho γ δ * (T : ℝ))))
        (2 * (penalizedEnergy W ε ω UHat (U 0) - penalizedEnergy_minVal W ε ω UHat) / (T : ℝ)) := by
  let E := penalizedEnergy W ε ω UHat
  let LBar := gradLipschitzBound hW ε ω
  let c := min 1 (2 * δ * (1 - γ))
  let LTilde := LBar / c
  have hc_pos : 0 < c := lt_min zero_lt_one (mul_pos (mul_pos two_pos hδ.1) (by linarith [hγ.2]))
  have hLBar_pos : 0 < LBar := gradLipschitzBound_pos hW hW_nonneg hd hε hω
  have hLBar_le_LTilde : LBar ≤ LTilde := le_div_self hLBar_pos.le hc_pos (min_le_left _ _)
  have hLip_LBar : ∀ U₁ U₂ : Matrix V κ ℝ, ‖∇ E U₁ - ∇ E U₂‖ ≤ LBar * ‖U₁ - U₂‖ :=
    norm_gradient_penalizedEnergy_sub_le hW hW_nonneg hd hε hω UHat
  have hLip_LTilde : ∀ U₁ U₂ : Matrix V κ ℝ, ‖∇ E U₁ - ∇ E U₂‖ ≤ LTilde * ‖U₁ - U₂‖ :=
    fun U₁ U₂ ↦ (hLip_LBar U₁ U₂).trans
      (mul_le_mul_of_nonneg_right hLBar_le_LTilde (norm_nonneg _))
  have hα_Ioc (k : ℕ) : α k ∈ Set.Ioc 0 1 := (harm k).mem_Ioc hδ
  have hfeas (k : ℕ) : U k ∈ feasibleSet V κ ∧ S k ∈ binaryFeasibleSet V κ :=
    gfwSequence_mem_feasibleSet_and_binary hU0 hS (fun n ↦ ⟨(hα_Ioc n).1.le, (hα_Ioc n).2⟩) hupd k
  have hg_nonneg (k : ℕ) : 0 ≤ fwGap (∇ E (U k)) (U k) (S k) :=
    fwGap_nonneg_of_mem_lmoSet (hfeas k).1
      ((glmoSet_eq_lmoSet hW hω hUHat (hfeas k).1 hε hε_lt) ▸ hS k)
  have hρ_pos : 0 < armijoRho γ δ := armijoRho_pos ⟨hγ.1, by linarith [hγ.2]⟩ hδ
  have hstep_and_desc (k : ℕ) (_ : k < T) (hne : S k ≠ U k) :
      fwRefStep LTilde (fwGap (∇ E (U k)) (U k) (S k)) (S k - U k) ≤ α k ∧
      armijoRho γ δ * fwRefStep LTilde (fwGap (∇ E (U k)) (U k) (S k)) (S k - U k) *
          fwGap (∇ E (U k)) (U k) (S k) ≤
        E (U k) - E (U k + α k • (S k - U k)) := by
    have hD : S k - U k ≠ 0 := sub_ne_zero.mpr hne
    have hD_sq : 0 < ‖S k - U k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hD)
    have hgap_eq : -⟪∇ E (U k), S k - U k⟫_ℝ = fwGap (∇ E (U k)) (U k) (S k) := by rw [fwGap_def]
    have harm_k := armijoStep_ge_and_descent hW hLBar_pos hLip_LBar hγ hδ hD
      (hgap_eq.symm ▸ hg_nonneg k) (harm k)
    have href_le : fwRefStep LTilde (fwGap (∇ E (U k)) (U k) (S k)) (S k - U k) ≤
        min 1 (2 * δ * (1 - γ) * (fwGap (∇ E (U k)) (U k) (S k) / (LBar * ‖S k - U k‖ ^ 2))) := by
      rw [fwRefStep_def]; refine min_le_min le_rfl ?_
      rw [show fwGap (∇ E (U k)) (U k) (S k) / (LTilde * ‖S k - U k‖ ^ 2) =
            c * (fwGap (∇ E (U k)) (U k) (S k) / (LBar * ‖S k - U k‖ ^ 2)) by
          dsimp only [LTilde]; field_simp [hc_pos.ne']]
      exact mul_le_mul_of_nonneg_right (min_le_right 1 (2 * δ * (1 - γ)))
        (div_nonneg (hg_nonneg k) (mul_pos hLBar_pos hD_sq).le)
    have href_mono : fwRefStep LTilde (fwGap (∇ E (U k)) (U k) (S k)) (S k - U k) ≤
        fwRefStep LBar (fwGap (∇ E (U k)) (U k) (S k)) (S k - U k) := by
      rw [fwRefStep_def, fwRefStep_def]
      exact min_le_min le_rfl (div_le_div_of_nonneg_left (hg_nonneg k) (mul_pos hLBar_pos hD_sq)
        (mul_le_mul_of_nonneg_right hLBar_le_LTilde hD_sq.le))
    refine ⟨href_le.trans (hgap_eq ▸ harm_k.1), ?_⟩
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left href_mono hρ_pos.le)
      (hg_nonneg k)).trans (hgap_eq ▸ harm_k.2.2.1)
  exact gfw_minGap_le hW hW_nonneg hd hω hUHat hε hε_lt hLip_LTilde hρ_pos hU0 hS hα_Ioc hupd hT
    (fun k hk hne ↦ (hstep_and_desc k hk hne).1) (fun k hk hne ↦ (hstep_and_desc k hk hne).2)

/-- Literal penalty-threshold form of `armijo_gfw_minGap_le` under
`0 < laplacianInfNorm W + omegaMax ω` and `0 < ε < gfwPenaltyThreshold W κ ω`. -/
theorem armijo_gfw_minGap_le_of_lt_threshold (hdenom : 0 < laplacianInfNorm W + omegaMax ω)
    {ε γ δ : ℝ} (hε : 0 < ε) (hε_lt : ε < gfwPenaltyThreshold W κ ω)
    (hγ : γ ∈ Set.Ioo 0 (1 / 2)) (hδ : δ ∈ Set.Ioo 0 1)
    {U S : ℕ → Matrix V κ ℝ} {α : ℕ → ℝ} (hU0 : U 0 ∈ feasibleSet V κ)
    (hS : ∀ k, S k ∈ glmoSet (U k) (∇ (penalizedEnergy W ε ω UHat) (U k)))
    (harm : ∀ k, IsArmijoStep (penalizedEnergy W ε ω UHat) (U k) (S k - U k) γ δ (α k))
    (hupd : ∀ k, U (k + 1) = U k + α k • (S k - U k)) {T : ℕ} (hT : 0 < T) :
    let c := min 1 (2 * δ * (1 - γ))
    let LTilde := gradLipschitzBound hW ε ω / c
    gfwMinGap (fun k ↦ fwGap (∇ (penalizedEnergy W ε ω UHat) (U k)) (U k) (S k)) T hT ≤
      max (Real.sqrt (LTilde * (2 * (Fintype.card V : ℝ)) *
            (penalizedEnergy W ε ω UHat (U 0) - penalizedEnergy_minVal W ε ω UHat) /
              (armijoRho γ δ * (T : ℝ))))
        (2 * (penalizedEnergy W ε ω UHat (U 0) - penalizedEnergy_minVal W ε ω UHat) / (T : ℝ)) :=
  armijo_gfw_minGap_le hW hW_nonneg hd hω hUHat hε
    (mul_lt_one_of_lt_gfwPenaltyThreshold hdenom hU0 hε_lt) hγ hδ hU0 hS harm hupd hT
end ArmijoGfwRate

end Papers.arxiv_2508_09738
