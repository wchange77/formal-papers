module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athena Helena Xiourouppa, Dmitry Mikhin,
   Melissa Humphries, John Maclean, "An insightful approach to bearings-only tracking in
   log-polar coordinates", arXiv:2406.19599 (v1), https://arxiv.org/abs/2406.19599v1, DOI:
   https://doi.org/10.1109/TAES.2025.3547317. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19599.PostManoeuvreLaw
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Conditional Gaussian Post-Manoeuvre Laws in MPC and LPC

This module formalizes the conditional Gaussianity of the post-manoeuvre target state distribution
given the bearing in Modified Polar Coordinates (MPC) and given the bearing and log-range in
Log-Polar Coordinates (LPC), both on the Gaussian prior and directly on the post-manoeuvre
pushforward laws, together with positive-definite Gaussian prior counterexamples to the simplified
conditional formulas printed in the source preprint.

## Main declarations

* `mpcCondMatrix`, `det_mpcCondMatrix`, `mpcCondMatrix_toEuclideanLin_apply`, `mpcSplitEquiv`,
  `mpcSplitMean`, `mpcSplitCov`, `mpcSubCov`: linear transformation and block-reindexing matrices
  for conditioning `(β̇⁺, ρ̇⁺, s⁺)` on `β⁺` in MPC.
* `condDistrib_postManoeuvre_mpc`, `condDistrib_postManoeuvre_mpc_of_uncorrelated`,
  `condDistrib_postManoeuvre_map_mpc`, `condDistrib_postManoeuvre_map_mpc_of_uncorrelated`:
  regular conditional Gaussian distributions in MPC on the Gaussian prior and on the
  post-manoeuvre pushforward law.
* `lpcRatesIdx`, `lpcObsIdx`, `lpcSplitEquiv`, `lpcSplitMean`, `lpcSplitCov`, `lpcSubCov`:
  coordinate-splitting indices and block matrices for conditioning `(β̇⁺, ρ̇⁺)` on `(β⁺, ρ⁺)` in
  LPC.
* `condDistrib_postManoeuvre_lpc`, `condDistrib_postManoeuvre_lpc_of_uncorrelated`,
  `condDistrib_postManoeuvre_map_lpc`, `condDistrib_postManoeuvre_map_lpc_of_uncorrelated`:
  regular conditional Gaussian distributions in LPC on the Gaussian prior and on the
  post-manoeuvre pushforward law.
* `condDistrib_postManoeuvre_lpc_printed_sign_ne`,
  `condDistrib_postManoeuvre_lpc_subcov_ne_of_correlated`,
  `condDistrib_postManoeuvre_mpc_subcov_ne_of_correlated`: positive-definite Gaussian prior
  counterexamples witnessing the sign and Schur-complement cross-covariance discrepancies.

## Source correspondence

Formalizes Section 3.1 Proposition 2(1)(ii) and (2)(ii) and Appendix A.1
(`\label{app:vis_man}`-1) of
Xiourouppa, Mikhin, Humphries, and Maclean, *An insightful approach to bearings-only tracking in
log-polar coordinates* (`arXiv:2406.19599v1`).

## Formalization Notes

In Proposition 2 and Appendix A.1 (`\label{app:vis_man}`-1) of
`arXiv:2406.19599v1`:
1. In Proposition 2(2)(ii), the conditional mean of `(β̇⁺, ρ̇⁺)` given `(β, ρ)` in LPC is printed
   with `+ f₁(β, ρ)` and `+ f₂(β, ρ)` instead of `- f₁(β, ρ)` and `- f₂(β, ρ)` dictated by the
   forward transition `\label{eq:MPCTransitionExpanded}` (`β̇⁺ = β̇ - f₁(β, ρ)`,
   `ρ̇⁺ = ρ̇ - f₂(β, ρ)`); see `condDistrib_postManoeuvre_lpc_printed_sign_ne`.
2. In Proposition 2(1)(ii) and Proposition 2(2)(ii), when the positive-definite
   prior covariance `Σ` has nonzero cross-covariances between the conditioned coordinates and the
   remaining state coordinates, the conditional mean and covariance require the Schur-complement
   Gaussian conditioning formulas rather than the unconditioned principal submatrices `Σ_{-β}` and
   `Σ_{-βρ}` (which apply when those cross-covariances vanish, as in the diagonal priors of
   Appendix A.2); see `condDistrib_postManoeuvre_mpc_subcov_ne_of_correlated` and
   `condDistrib_postManoeuvre_lpc_subcov_ne_of_correlated`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2406_19599

/-! ### Conditional Distribution Transport Helpers -/

private lemma condDistrib_prod_comp_ae_eq {α β Ω Ω' : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω'] [StandardBorelSpace Ω'] [Nonempty Ω']
    {μ : Measure α} [IsFiniteMeasure μ]
    {X : α → β} {Y : α → Ω} (hX : Measurable X) (hY : Measurable Y)
    {κ : Kernel β Ω} [IsFiniteKernel κ]
    (hκ : condDistrib Y X μ =ᵐ[μ.map X] κ)
    {φ : β × Ω → Ω'} (hφ : Measurable φ)
    (κ' : Kernel β Ω') (hκ'_prob : ∀ b, IsProbabilityMeasure (κ' b))
    (hκ' : ∀ b, (κ b).map (fun y => φ (b, y)) = κ' b) :
    condDistrib (fun a => φ (X a, Y a)) X μ =ᵐ[μ.map X] κ' := by
  have : IsMarkovKernel κ' := ⟨hκ'_prob⟩
  refine condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable
    (hφ.comp (hX.prodMk hY)).aemeasurable ?_
  have hjoint : μ.map (fun x => (X x, (φ ∘ fun a => (X a, Y a)) x)) =
      (μ.map (fun a => (X a, Y a))).map (fun p : β × Ω => (p.1, φ p)) := by
    rw [Measure.map_map (measurable_fst.prodMk hφ) (hX.prodMk hY)]
    rfl
  rw [hjoint, (condDistrib_ae_eq_iff_measure_eq_compProd hX.aemeasurable hY.aemeasurable κ).mp hκ]
  ext s hs
  rw [Measure.map_apply (measurable_fst.prodMk hφ) hs,
    Measure.compProd_apply (hs.preimage (measurable_fst.prodMk hφ)), Measure.compProd_apply hs]
  refine lintegral_congr fun b => ?_
  have hsec : (κ b).map (fun y => φ (b, y)) (Prod.mk b ⁻¹' s) =
      (κ b) (Prod.mk b ⁻¹' ((fun p : β × Ω => (p.1, φ p)) ⁻¹' s)) := by
    have hm : Measurable (fun y => φ (b, y)) := hφ.comp measurable_prodMk_left
    rw [Measure.map_apply hm (measurable_prodMk_left hs)]
    rfl
  rw [← hκ' b, hsec]

private lemma condDistrib_map_measurableEquiv {α α' β Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace α'] [MeasurableSpace β]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {ν : Measure α} [IsFiniteMeasure ν] (e : α ≃ᵐ α')
    {X : α' → β} {Y : α' → Ω} (hX : Measurable X) (hY : Measurable Y) :
    condDistrib Y X (ν.map e) =ᵐ[(ν.map e).map X] condDistrib (Y ∘ e) (X ∘ e) ν := by
  refine condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable hY.aemeasurable ?_
  rw [Measure.map_map (hX.prodMk hY) e.measurable, Measure.map_map hX e.measurable,
    compProd_map_condDistrib (hX.comp e.measurable).aemeasurable
      (hY.comp e.measurable).aemeasurable]
  rfl

private lemma zero_toEuclideanLin_apply {m n : Type*} [Fintype n]
    [DecidableEq n] (v : EuclideanSpace ℝ n) :
    (0 : Matrix m n ℝ).toEuclideanLin v = 0 := by
  ext i
  simp

/-! ### Conditional Gaussianity in Modified Polar Coordinates (MPC) -/

/-- Conditional linear transformation matrix `P` in Modified Polar Coordinates (MPC):
`P = Matrix.of ![![1, 0, -c₁], ![0, 1, -c₂], ![0, 0, 1]]`. -/
def mpcCondMatrix (c₁ c₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, -c₁],
              ![0, 1, -c₂],
              ![0, 0, 1]]

/-- Definitional unfolding of `mpcCondMatrix`. -/
theorem mpcCondMatrix_def (c₁ c₂ : ℝ) :
    mpcCondMatrix c₁ c₂ = Matrix.of ![![1, 0, -c₁], ![0, 1, -c₂], ![0, 0, 1]] := by
  rfl

/-- The upper-unitriangular matrix `mpcCondMatrix c₁ c₂` has unit determinant. -/
@[simp]
theorem det_mpcCondMatrix (c₁ c₂ : ℝ) : (mpcCondMatrix c₁ c₂).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [mpcCondMatrix]

/-- Explicit action of `mpcCondMatrix c₁ c₂` as a linear map on `ℝ³`. -/
@[simp]
theorem mpcCondMatrix_toEuclideanLin_apply (c₁ c₂ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    (mpcCondMatrix c₁ c₂).toEuclideanLin w =
      WithLp.toLp 2 ![w 0 - c₁ * w 2, w 1 - c₂ * w 2, w 2] := by
  ext i
  have happly : ((mpcCondMatrix c₁ c₂).toEuclideanLin w).ofLp i =
      ((mpcCondMatrix c₁ c₂).mulVec w.ofLp) i := by
    simpa only [Matrix.toLin'_apply] using
      congrFun (Matrix.ofLp_toLpLin (p := 2) (q := 2) (mpcCondMatrix c₁ c₂) w) i
  change ((mpcCondMatrix c₁ c₂).toEuclideanLin w).ofLp i = _
  rw [happly]
  fin_cases i <;>
    simp [mpcCondMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- Index equivalence splitting `Fin 4` into `[β̇, ρ̇, s]` (`Fin 3`) and `[β]` (`Fin 1`) for MPC
conditioning. -/
def mpcSplitEquiv : Fin 3 ⊕ Fin 1 ≃ Fin 4 where
  toFun := Sum.elim Fin.succ (fun _ => 0)
  invFun := Fin.cases (Sum.inr 0) Sum.inl
  left_inv := by
    rintro (i | j)
    · simp
    · fin_cases j
      simp
  right_inv := Fin.cases (by simp) (fun i => by simp)

/-- Left-summand evaluation of `mpcSplitEquiv`, mapping `i : Fin 3` to `i.succ`. -/
@[simp]
theorem mpcSplitEquiv_inl (i : Fin 3) : mpcSplitEquiv (Sum.inl i) = i.succ := by
  rfl

/-- Right-summand evaluation of `mpcSplitEquiv`, mapping the bearing index to `0`. -/
@[simp]
theorem mpcSplitEquiv_inr (j : Fin 1) : mpcSplitEquiv (Sum.inr j) = 0 := by
  rfl

/-- Inverse evaluation of `mpcSplitEquiv` on the bearing index `0`. -/
@[simp]
theorem mpcSplitEquiv_symm_zero : mpcSplitEquiv.symm 0 = Sum.inr 0 := by
  rfl

/-- Inverse evaluation of `mpcSplitEquiv` on any non-bearing index `i.succ`. -/
@[simp]
theorem mpcSplitEquiv_symm_succ (i : Fin 3) : mpcSplitEquiv.symm i.succ = Sum.inl i := by
  rfl

/-- Prior mean reindexed into `Fin 3 ⊕ Fin 1` (`[β̇, ρ̇, s] ⊕ [β]`) for MPC conditioning. -/
def mpcSplitMean (μ : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3 ⊕ Fin 1) :=
  WithLp.toLp 2 (fun k => μ (mpcSplitEquiv k))

/-- Definitional unfolding of `mpcSplitMean`. -/
theorem mpcSplitMean_def (μ : EuclideanSpace ℝ (Fin 4)) :
    mpcSplitMean μ = WithLp.toLp 2 (fun k => μ (mpcSplitEquiv k)) := by
  rfl

/-- Coordinatewise evaluation of `mpcSplitMean`. -/
@[simp]
theorem mpcSplitMean_apply (μ : EuclideanSpace ℝ (Fin 4)) (k : Fin 3 ⊕ Fin 1) :
    mpcSplitMean μ k = μ (mpcSplitEquiv k) := by
  rfl

/-- Prior covariance reindexed into `(Fin 3 ⊕ Fin 1) × (Fin 3 ⊕ Fin 1)` for MPC conditioning. -/
def mpcSplitCov (S : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ :=
  S.submatrix mpcSplitEquiv mpcSplitEquiv

/-- Definitional unfolding of `mpcSplitCov`. -/
theorem mpcSplitCov_def (S : Matrix (Fin 4) (Fin 4) ℝ) :
    mpcSplitCov S = S.submatrix mpcSplitEquiv mpcSplitEquiv := by
  rfl

/-- Entrywise evaluation of `mpcSplitCov`. -/
@[simp]
theorem mpcSplitCov_apply (S : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 3 ⊕ Fin 1) :
    mpcSplitCov S i j = S (mpcSplitEquiv i) (mpcSplitEquiv j) := by
  rfl

/-- The `3 × 3` principal submatrix `S_{-β}` of `S` obtained by omitting the first row and
column. -/
def mpcSubCov (S : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  S.submatrix Fin.succ Fin.succ

/-- Definitional unfolding of `mpcSubCov`. -/
theorem mpcSubCov_def (S : Matrix (Fin 4) (Fin 4) ℝ) :
    mpcSubCov S = S.submatrix Fin.succ Fin.succ := by
  rfl

/-- Entrywise evaluation of `mpcSubCov`. -/
@[simp]
theorem mpcSubCov_apply (S : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 3) :
    mpcSubCov S i j = S i.succ j.succ := by
  rfl

/-- Top-left `(Fin 3) × (Fin 3)` block of `mpcSplitCov S` equals `mpcSubCov S`. -/
@[simp]
theorem mpcSplitCov_submatrix_inl_inl (S : Matrix (Fin 4) (Fin 4) ℝ) :
    (mpcSplitCov S).submatrix Sum.inl Sum.inl = mpcSubCov S := by
  rfl

/-- Conditional distribution of `(β̇⁺, ρ̇⁺, s⁺)` given `β⁺` in MPC for an arbitrary
positive-semidefinite Gaussian prior `N(μ, S)`. -/
theorem condDistrib_postManoeuvre_mpc (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) :
    condDistrib
        (fun x => WithLp.toLp 2
          ![mpcTurnMap Δvx Δvy x 1, mpcTurnMap Δvx Δvy x 2, mpcTurnMap Δvx Δvy x 3])
        (fun x => WithLp.toLp 2 ![x 0]) (multivariateGaussian μ S) =ᵐ[
      (multivariateGaussian μ S).map (fun x => WithLp.toLp 2 ![x 0])]
      fun b =>
        let c₁ := Δvx * Real.cos (b 0) - Δvy * Real.sin (b 0)
        let c₂ := Δvx * Real.sin (b 0) + Δvy * Real.cos (b 0)
        let P := mpcCondMatrix c₁ c₂
        multivariateGaussian
          (P.toEuclideanLin ((mpcSplitMean μ).gaussianCondMean (mpcSplitCov S) b))
          (P * (mpcSplitCov S).gaussianCondCov * Pᵀ) := by
  let X : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3 ⊕ Fin 1) :=
    fun x => WithLp.toLp 2 (fun k => x (mpcSplitEquiv k))
  have hX : HasLaw X (multivariateGaussian (mpcSplitMean μ) (mpcSplitCov S))
      (multivariateGaussian μ S) :=
    ⟨by fun_prop, TauCeti.Probability.map_comp_multivariateGaussian μ hS mpcSplitEquiv⟩
  have hSsplit : (mpcSplitCov S).PosSemidef := hS.submatrix mpcSplitEquiv
  have hcond := TauCeti.Probability.condDistrib_multivariateGaussian
    X (mpcSplitMean μ) hX hSsplit
  have hfst : (fun x => (EuclideanSpace.sumEquivProd (X x)).1) =
      fun x => WithLp.toLp 2 ![x 1, x 2, x 3] := by
    ext x i
    fin_cases i <;> rfl
  have hsnd : (fun x => (EuclideanSpace.sumEquivProd (X x)).2) =
      fun x => WithLp.toLp 2 ![x 0] := by
    ext x i
    fin_cases i
    rfl
  rw [hfst, hsnd] at hcond
  let c₁Fn : EuclideanSpace ℝ (Fin 1) → ℝ := fun b => Δvx * Real.cos (b 0) - Δvy * Real.sin (b 0)
  let c₂Fn : EuclideanSpace ℝ (Fin 1) → ℝ := fun b => Δvx * Real.sin (b 0) + Δvy * Real.cos (b 0)
  let φ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun p => (mpcCondMatrix (c₁Fn p.1) (c₂Fn p.1)).toEuclideanLin p.2
  have hφ_meas : Measurable φ := by
    have hφ_eq : φ = fun p => WithLp.toLp 2
        ![p.2 0 - c₁Fn p.1 * p.2 2, p.2 1 - c₂Fn p.1 * p.2 2, p.2 2] := by
      ext p i
      simp [φ]
    rw [hφ_eq]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp (measurable_pi_iff.mpr ?_)
    intro i
    fin_cases i <;> dsimp [c₁Fn, c₂Fn] <;> fun_prop
  let κ' : Kernel (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3)) :=
    { toFun := fun b =>
        let P := mpcCondMatrix (c₁Fn b) (c₂Fn b)
        multivariateGaussian
          (P.toEuclideanLin ((mpcSplitMean μ).gaussianCondMean (mpcSplitCov S) b))
          (P * (mpcSplitCov S).gaussianCondCov * Pᵀ)
      measurable' := by
        have hP : Measurable fun b : EuclideanSpace ℝ (Fin 1) =>
            mpcCondMatrix (c₁Fn b) (c₂Fn b) := by
          refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
          fin_cases i <;> fin_cases j <;> dsimp [mpcCondMatrix, c₁Fn, c₂Fn] <;> fun_prop
        have hmean : Measurable fun b : EuclideanSpace ℝ (Fin 1) =>
            (mpcCondMatrix (c₁Fn b) (c₂Fn b)).toEuclideanLin
              ((mpcSplitMean μ).gaussianCondMean (mpcSplitCov S) b) := by
          have hmean_eq : (fun b : EuclideanSpace ℝ (Fin 1) =>
              (mpcCondMatrix (c₁Fn b) (c₂Fn b)).toEuclideanLin
                ((mpcSplitMean μ).gaussianCondMean (mpcSplitCov S) b)) =
              fun b =>
                let mC := (mpcSplitMean μ).gaussianCondMean (mpcSplitCov S) b
                WithLp.toLp 2 ![mC 0 - c₁Fn b * mC 2, mC 1 - c₂Fn b * mC 2, mC 2] := by
            ext b i
            simp
          rw [hmean_eq]
          have hmC : Measurable fun b : EuclideanSpace ℝ (Fin 1) =>
              (mpcSplitMean μ).gaussianCondMean (mpcSplitCov S) b := by
            simp_rw [EuclideanSpace.gaussianCondMean_def]
            fun_prop
          refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp
            (measurable_pi_iff.mpr fun i => ?_)
          fin_cases i <;> dsimp [c₁Fn, c₂Fn] <;> fun_prop
        have hcov : Measurable fun b : EuclideanSpace ℝ (Fin 1) =>
            mpcCondMatrix (c₁Fn b) (c₂Fn b) * (mpcSplitCov S).gaussianCondCov *
              (mpcCondMatrix (c₁Fn b) (c₂Fn b))ᵀ := by
          refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          fun_prop
        exact measurable_multivariateGaussian.comp (hmean.prodMk hcov) }
  have hres := condDistrib_prod_comp_ae_eq (by fun_prop) (by fun_prop) hcond hφ_meas κ'
    (fun b => by change IsProbabilityMeasure (multivariateGaussian _ _); infer_instance) fun b => by
    simp only [EuclideanSpace.gaussianCondKernel_apply, φ, κ']
    exact TauCeti.Probability.map_affine_multivariateGaussian _ hSsplit.gaussianCondCov
      (mpcCondMatrix (c₁Fn b) (c₂Fn b)) 0 |> fun h => by simpa using h
  have hY_eq : (fun x => φ (WithLp.toLp 2 ![x 0], WithLp.toLp 2 ![x 1, x 2, x 3])) =
      fun x => WithLp.toLp 2
        ![mpcTurnMap Δvx Δvy x 1, mpcTurnMap Δvx Δvy x 2, mpcTurnMap Δvx Δvy x 3] := by
    ext x i
    fin_cases i <;> simp [φ, c₁Fn, c₂Fn, mpcTurnPerturbBeta_apply, mpcTurnPerturbRate_apply] <;>
      ring
  rw [hY_eq] at hres
  exact hres

/-- Conditional distribution of `(β̇⁺, ρ̇⁺, s⁺)` given `β⁺` in MPC when the prior bearing `β` is
uncorrelated with `(β̇, ρ̇, s)`. -/
theorem condDistrib_postManoeuvre_mpc_of_uncorrelated (Δvx Δvy : ℝ)
    (μ : EuclideanSpace ℝ (Fin 4)) {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef)
    (h0 : S 0 1 = 0 ∧ S 0 2 = 0 ∧ S 0 3 = 0) :
    condDistrib
        (fun x => WithLp.toLp 2
          ![mpcTurnMap Δvx Δvy x 1, mpcTurnMap Δvx Δvy x 2, mpcTurnMap Δvx Δvy x 3])
        (fun x => WithLp.toLp 2 ![x 0]) (multivariateGaussian μ S) =ᵐ[
      (multivariateGaussian μ S).map (fun x => WithLp.toLp 2 ![x 0])]
      fun b =>
        let c₁ := Δvx * Real.cos (b 0) - Δvy * Real.sin (b 0)
        let c₂ := Δvx * Real.sin (b 0) + Δvy * Real.cos (b 0)
        let P := mpcCondMatrix c₁ c₂
        multivariateGaussian
          (WithLp.toLp 2 ![μ 1 - c₁ * μ 3, μ 2 - c₂ * μ 3, μ 3])
          (P * mpcSubCov S * Pᵀ) := by
  have h12 : (mpcSplitCov S).submatrix Sum.inl Sum.inr = 0 := by
    ext i j
    fin_cases j
    rcases h0 with ⟨h01, h02, h03⟩
    fin_cases i
    · have hsym : S 1 0 = S 0 1 := by simpa using (hS.isHermitian.apply 1 0).symm
      simp [mpcSplitCov, hsym, h01]
    · have hsym : S 2 0 = S 0 2 := by simpa using (hS.isHermitian.apply 2 0).symm
      simp [mpcSplitCov, hsym, h02]
    · have hsym : S 3 0 = S 0 3 := by simpa using (hS.isHermitian.apply 3 0).symm
      simp [mpcSplitCov, hsym, h03]
  have h21 : (mpcSplitCov S).submatrix Sum.inr Sum.inl = 0 := by
    ext i j
    fin_cases i
    rcases h0 with ⟨h01, h02, h03⟩
    fin_cases j
    · simp [mpcSplitCov, h01]
    · simp [mpcSplitCov, h02]
    · simp [mpcSplitCov, h03]
  filter_upwards [condDistrib_postManoeuvre_mpc Δvx Δvy μ hS] with b hb
  rw [hb]
  have hm : (mpcSplitMean μ).gaussianCondMean (mpcSplitCov S) b =
      WithLp.toLp 2 ![μ 1, μ 2, μ 3] := by
    rw [EuclideanSpace.gaussianCondMean_def, h12, Matrix.zero_mul, zero_toEuclideanLin_apply,
      add_zero]
    ext i
    fin_cases i <;> rfl
  have hc : (mpcSplitCov S).gaussianCondCov = mpcSubCov S := by
    rw [Matrix.gaussianCondCov_def, h12, h21, Matrix.zero_mul, Matrix.mul_zero, sub_zero,
      mpcSplitCov_submatrix_inl_inl]
  rw [hm, hc]
  dsimp only
  rw [mpcCondMatrix_toEuclideanLin_apply]
  congr 1

/-- Regular conditional distribution of `(β̇⁺, ρ̇⁺, s⁺)` given `β⁺` directly under the
post-manoeuvre pushforward law `(multivariateGaussian μ S).map (mpcTurnMap Δvx Δvy)` for an
arbitrary positive-semidefinite Gaussian prior `N(μ, S)`. -/
theorem condDistrib_postManoeuvre_map_mpc (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) :
    condDistrib
        (fun xPlus => WithLp.toLp 2 ![xPlus 1, xPlus 2, xPlus 3])
        (fun xPlus => WithLp.toLp 2 ![xPlus 0])
        ((multivariateGaussian μ S).map (mpcTurnMap Δvx Δvy)) =ᵐ[
      ((multivariateGaussian μ S).map (mpcTurnMap Δvx Δvy)).map
        (fun xPlus => WithLp.toLp 2 ![xPlus 0])]
      fun b =>
        let c₁ := Δvx * Real.cos (b 0) - Δvy * Real.sin (b 0)
        let c₂ := Δvx * Real.sin (b 0) + Δvy * Real.cos (b 0)
        let P := mpcCondMatrix c₁ c₂
        multivariateGaussian
          (P.toEuclideanLin ((mpcSplitMean μ).gaussianCondMean (mpcSplitCov S) b))
          (P * (mpcSplitCov S).gaussianCondCov * Pᵀ) := by
  have hX : Measurable (fun xPlus : EuclideanSpace ℝ (Fin 4) => WithLp.toLp 2 ![xPlus 0]) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i => ?_)
    fin_cases i
    fun_prop
  have hY : Measurable
      (fun xPlus : EuclideanSpace ℝ (Fin 4) => WithLp.toLp 2 ![xPlus 1, xPlus 2, xPlus 3]) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i => ?_)
    fin_cases i <;> fun_prop
  have heq := condDistrib_map_measurableEquiv (ν := multivariateGaussian μ S)
    (mpcTurnMeasurableEquiv Δvx Δvy) hX hY
  simp only [coe_mpcTurnMeasurableEquiv, Function.comp_def, mpcTurnMap_apply_zero] at heq
  refine heq.trans ?_
  rw [map_bearing_mpcTurnMap Δvx Δvy (multivariateGaussian μ S)]
  exact condDistrib_postManoeuvre_mpc Δvx Δvy μ hS

/-- Regular conditional distribution of `(β̇⁺, ρ̇⁺, s⁺)` given `β⁺` directly under the
post-manoeuvre pushforward law `(multivariateGaussian μ S).map (mpcTurnMap Δvx Δvy)` when the
prior bearing `β` is uncorrelated with `(β̇, ρ̇, s)`. -/
theorem condDistrib_postManoeuvre_map_mpc_of_uncorrelated (Δvx Δvy : ℝ)
    (μ : EuclideanSpace ℝ (Fin 4)) {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef)
    (h0 : S 0 1 = 0 ∧ S 0 2 = 0 ∧ S 0 3 = 0) :
    condDistrib
        (fun xPlus => WithLp.toLp 2 ![xPlus 1, xPlus 2, xPlus 3])
        (fun xPlus => WithLp.toLp 2 ![xPlus 0])
        ((multivariateGaussian μ S).map (mpcTurnMap Δvx Δvy)) =ᵐ[
      ((multivariateGaussian μ S).map (mpcTurnMap Δvx Δvy)).map
        (fun xPlus => WithLp.toLp 2 ![xPlus 0])]
      fun b =>
        let c₁ := Δvx * Real.cos (b 0) - Δvy * Real.sin (b 0)
        let c₂ := Δvx * Real.sin (b 0) + Δvy * Real.cos (b 0)
        let P := mpcCondMatrix c₁ c₂
        multivariateGaussian
          (WithLp.toLp 2 ![μ 1 - c₁ * μ 3, μ 2 - c₂ * μ 3, μ 3])
          (P * mpcSubCov S * Pᵀ) := by
  have hX : Measurable (fun xPlus : EuclideanSpace ℝ (Fin 4) => WithLp.toLp 2 ![xPlus 0]) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i => ?_)
    fin_cases i
    fun_prop
  have hY : Measurable
      (fun xPlus : EuclideanSpace ℝ (Fin 4) => WithLp.toLp 2 ![xPlus 1, xPlus 2, xPlus 3]) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i => ?_)
    fin_cases i <;> fun_prop
  have heq := condDistrib_map_measurableEquiv (ν := multivariateGaussian μ S)
    (mpcTurnMeasurableEquiv Δvx Δvy) hX hY
  simp only [coe_mpcTurnMeasurableEquiv, Function.comp_def, mpcTurnMap_apply_zero] at heq
  refine heq.trans ?_
  rw [map_bearing_mpcTurnMap Δvx Δvy (multivariateGaussian μ S)]
  exact condDistrib_postManoeuvre_mpc_of_uncorrelated Δvx Δvy μ hS h0

/-! ### Conditional Gaussianity in Log-Polar Coordinates (LPC) -/

/-- Coordinate index map selecting `(β̇, ρ̇)` from `[β, β̇, ρ̇, ρ]` in LPC. -/
def lpcRatesIdx : Fin 2 → Fin 4 := ![1, 2]

/-- Definitional unfolding of `lpcRatesIdx`. -/
theorem lpcRatesIdx_def : lpcRatesIdx = ![1, 2] := by
  rfl

/-- Coordinate index map selecting `(β, ρ)` from `[β, β̇, ρ̇, ρ]` in LPC. -/
def lpcObsIdx : Fin 2 → Fin 4 := ![0, 3]

/-- Definitional unfolding of `lpcObsIdx`. -/
theorem lpcObsIdx_def : lpcObsIdx = ![0, 3] := by
  rfl

/-- First entry of `lpcRatesIdx`, selecting the bearing-rate index `1`. -/
@[simp]
theorem lpcRatesIdx_zero : lpcRatesIdx 0 = 1 := by
  rfl

/-- Second entry of `lpcRatesIdx`, selecting the scaled range-rate index `2`. -/
@[simp]
theorem lpcRatesIdx_one : lpcRatesIdx 1 = 2 := by
  rfl

/-- First entry of `lpcObsIdx`, selecting the bearing index `0`. -/
@[simp]
theorem lpcObsIdx_zero : lpcObsIdx 0 = 0 := by
  rfl

/-- Second entry of `lpcObsIdx`, selecting the log-range index `3`. -/
@[simp]
theorem lpcObsIdx_one : lpcObsIdx 1 = 3 := by
  rfl

/-- Index equivalence splitting `Fin 4` into `[β̇, ρ̇]` (`Fin 2`) and `[β, ρ]` (`Fin 2`) for LPC
conditioning. -/
def lpcSplitEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun := Sum.elim lpcRatesIdx lpcObsIdx
  invFun := ![Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inr 1]
  left_inv := by
    rintro (i | i) <;> fin_cases i <;> rfl
  right_inv := by
    intro i
    fin_cases i <;> rfl

/-- Left-summand evaluation of `lpcSplitEquiv`, selecting the rate indices `lpcRatesIdx`. -/
@[simp]
theorem lpcSplitEquiv_inl (i : Fin 2) : lpcSplitEquiv (Sum.inl i) = lpcRatesIdx i := by
  rfl

/-- Right-summand evaluation of `lpcSplitEquiv`, selecting the conditioned indices `lpcObsIdx`. -/
@[simp]
theorem lpcSplitEquiv_inr (j : Fin 2) : lpcSplitEquiv (Sum.inr j) = lpcObsIdx j := by
  rfl

/-- Inverse evaluation of `lpcSplitEquiv` on the bearing index `0`. -/
@[simp]
theorem lpcSplitEquiv_symm_zero : lpcSplitEquiv.symm 0 = Sum.inr 0 := by
  rfl

/-- Inverse evaluation of `lpcSplitEquiv` on the bearing-rate index `1`. -/
@[simp]
theorem lpcSplitEquiv_symm_one : lpcSplitEquiv.symm 1 = Sum.inl 0 := by
  rfl

/-- Inverse evaluation of `lpcSplitEquiv` on the scaled range-rate index `2`. -/
@[simp]
theorem lpcSplitEquiv_symm_two : lpcSplitEquiv.symm 2 = Sum.inl 1 := by
  rfl

/-- Inverse evaluation of `lpcSplitEquiv` on the log-range index `3`. -/
@[simp]
theorem lpcSplitEquiv_symm_three : lpcSplitEquiv.symm 3 = Sum.inr 1 := by
  rfl

/-- Prior mean reindexed into `Fin 2 ⊕ Fin 2` (`[β̇, ρ̇] ⊕ [β, ρ]`) for LPC conditioning. -/
def lpcSplitMean (μ : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
  WithLp.toLp 2 (fun k => μ (lpcSplitEquiv k))

/-- Definitional unfolding of `lpcSplitMean`. -/
theorem lpcSplitMean_def (μ : EuclideanSpace ℝ (Fin 4)) :
    lpcSplitMean μ = WithLp.toLp 2 (fun k => μ (lpcSplitEquiv k)) := by
  rfl

/-- Coordinatewise evaluation of `lpcSplitMean`. -/
@[simp]
theorem lpcSplitMean_apply (μ : EuclideanSpace ℝ (Fin 4)) (k : Fin 2 ⊕ Fin 2) :
    lpcSplitMean μ k = μ (lpcSplitEquiv k) := by
  rfl

/-- Prior covariance reindexed into `(Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2)` for LPC conditioning. -/
def lpcSplitCov (S : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  S.submatrix lpcSplitEquiv lpcSplitEquiv

/-- Definitional unfolding of `lpcSplitCov`. -/
theorem lpcSplitCov_def (S : Matrix (Fin 4) (Fin 4) ℝ) :
    lpcSplitCov S = S.submatrix lpcSplitEquiv lpcSplitEquiv := by
  rfl

/-- Entrywise evaluation of `lpcSplitCov`. -/
@[simp]
theorem lpcSplitCov_apply (S : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 2 ⊕ Fin 2) :
    lpcSplitCov S i j = S (lpcSplitEquiv i) (lpcSplitEquiv j) := by
  rfl

/-- The `2 × 2` principal submatrix `S_{-βρ}` of `S` obtained by omitting the first and last rows
and columns. -/
def lpcSubCov (S : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  S.submatrix lpcRatesIdx lpcRatesIdx

/-- Definitional unfolding of `lpcSubCov`. -/
theorem lpcSubCov_def (S : Matrix (Fin 4) (Fin 4) ℝ) :
    lpcSubCov S = S.submatrix lpcRatesIdx lpcRatesIdx := by
  rfl

/-- Entrywise evaluation of `lpcSubCov`. -/
@[simp]
theorem lpcSubCov_apply (S : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 2) :
    lpcSubCov S i j = S (lpcRatesIdx i) (lpcRatesIdx j) := by
  rfl

/-- Top-left `(Fin 2) × (Fin 2)` block of `lpcSplitCov S` equals `lpcSubCov S`. -/
@[simp]
theorem lpcSplitCov_submatrix_inl_inl (S : Matrix (Fin 4) (Fin 4) ℝ) :
    (lpcSplitCov S).submatrix Sum.inl Sum.inl = lpcSubCov S := by
  rfl

/-- Conditional distribution of `(β̇⁺, ρ̇⁺)` given `(β⁺, ρ⁺)` in LPC for an arbitrary
positive-semidefinite Gaussian prior `N(μ, S)`. -/
theorem condDistrib_postManoeuvre_lpc (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) :
    condDistrib
        (fun x => WithLp.toLp 2 ![lpcTurnMap Δvx Δvy x 1, lpcTurnMap Δvx Δvy x 2])
        (fun x => WithLp.toLp 2 ![x 0, x 3]) (multivariateGaussian μ S) =ᵐ[
      (multivariateGaussian μ S).map (fun x => WithLp.toLp 2 ![x 0, x 3])]
      fun z =>
        let mCond := (lpcSplitMean μ).gaussianCondMean (lpcSplitCov S) z
        multivariateGaussian
          (WithLp.toLp 2 ![
            mCond 0 - lpcTurnPerturbBeta Δvx Δvy (z 0) (z 1),
            mCond 1 - lpcTurnPerturbRate Δvx Δvy (z 0) (z 1)])
          (lpcSplitCov S).gaussianCondCov := by
  let X : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
    fun x => WithLp.toLp 2 (fun k => x (lpcSplitEquiv k))
  have hX : HasLaw X (multivariateGaussian (lpcSplitMean μ) (lpcSplitCov S))
      (multivariateGaussian μ S) :=
    ⟨by fun_prop, TauCeti.Probability.map_comp_multivariateGaussian μ hS lpcSplitEquiv⟩
  have hSsplit : (lpcSplitCov S).PosSemidef := hS.submatrix lpcSplitEquiv
  have hcond := TauCeti.Probability.condDistrib_multivariateGaussian
    X (lpcSplitMean μ) hX hSsplit
  have hfst : (fun x => (EuclideanSpace.sumEquivProd (X x)).1) =
      fun x => WithLp.toLp 2 ![x 1, x 2] := by
    ext x i
    fin_cases i <;> rfl
  have hsnd : (fun x => (EuclideanSpace.sumEquivProd (X x)).2) =
      fun x => WithLp.toLp 2 ![x 0, x 3] := by
    ext x i
    fin_cases i <;> rfl
  rw [hfst, hsnd] at hcond
  let shift : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z =>
    -WithLp.toLp 2 ![
      lpcTurnPerturbBeta Δvx Δvy (z 0) (z 1),
      lpcTurnPerturbRate Δvx Δvy (z 0) (z 1)]
  let φ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p => p.2 + shift p.1
  have hshift_meas : Measurable shift := by
    refine Measurable.neg ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i => ?_))
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, lpcTurnPerturbBeta_apply]
      fun_prop
    · simp only [Fin.mk_one, Matrix.cons_val_one, lpcTurnPerturbRate_apply]
      fun_prop
  have hφ_meas : Measurable φ := measurable_snd.add (hshift_meas.comp measurable_fst)
  let κ' : Kernel (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun z =>
        let mCond := (lpcSplitMean μ).gaussianCondMean (lpcSplitCov S) z
        multivariateGaussian
          (WithLp.toLp 2 ![
            mCond 0 - lpcTurnPerturbBeta Δvx Δvy (z 0) (z 1),
            mCond 1 - lpcTurnPerturbRate Δvx Δvy (z 0) (z 1)])
          (lpcSplitCov S).gaussianCondCov
      measurable' := by
        have hmCond : Measurable fun z : EuclideanSpace ℝ (Fin 2) =>
            (lpcSplitMean μ).gaussianCondMean (lpcSplitCov S) z := by
          simp_rw [EuclideanSpace.gaussianCondMean_def]
          fun_prop
        have hmean : Measurable fun z : EuclideanSpace ℝ (Fin 2) =>
            let mCond := (lpcSplitMean μ).gaussianCondMean (lpcSplitCov S) z
            WithLp.toLp 2 ![
              mCond 0 - lpcTurnPerturbBeta Δvx Δvy (z 0) (z 1),
              mCond 1 - lpcTurnPerturbRate Δvx Δvy (z 0) (z 1)] := by
          refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp
            (measurable_pi_iff.mpr fun i => ?_)
          fin_cases i
          · simp only [Fin.zero_eta, Matrix.cons_val_zero, lpcTurnPerturbBeta_apply]
            fun_prop
          · simp only [Fin.mk_one, Matrix.cons_val_one, lpcTurnPerturbRate_apply]
            fun_prop
        exact measurable_multivariateGaussian.comp (hmean.prodMk measurable_const) }
  have hres := condDistrib_prod_comp_ae_eq (by fun_prop) (by fun_prop) hcond hφ_meas κ'
    (fun z => by change IsProbabilityMeasure (multivariateGaussian _ _); infer_instance) fun z => by
    simp only [EuclideanSpace.gaussianCondKernel_apply, φ, κ']
    have h1 : (fun w : EuclideanSpace ℝ (Fin 2) => w + shift z) =
        fun w => (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin w + shift z := by
      funext w
      simp
    rw [h1, TauCeti.Probability.map_affine_multivariateGaussian _ hSsplit.gaussianCondCov 1]
    congr 1
    · ext i
      fin_cases i <;> simp [shift, sub_eq_add_neg]
    · simp
  have hY_eq : (fun x => φ (WithLp.toLp 2 ![x 0, x 3], WithLp.toLp 2 ![x 1, x 2])) =
      fun x => WithLp.toLp 2 ![lpcTurnMap Δvx Δvy x 1, lpcTurnMap Δvx Δvy x 2] := by
    ext x i
    fin_cases i <;> simp [φ, shift, sub_eq_add_neg]
  rw [hY_eq] at hres
  exact hres

/-- Conditional distribution of `(β̇⁺, ρ̇⁺)` given `(β⁺, ρ⁺)` in LPC when the prior `(β, ρ)` is
uncorrelated with `(β̇, ρ̇)`. -/
theorem condDistrib_postManoeuvre_lpc_of_uncorrelated (Δvx Δvy : ℝ)
    (μ : EuclideanSpace ℝ (Fin 4)) {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef)
    (h0 : S 0 1 = 0 ∧ S 0 2 = 0 ∧ S 3 1 = 0 ∧ S 3 2 = 0) :
    condDistrib
        (fun x => WithLp.toLp 2 ![lpcTurnMap Δvx Δvy x 1, lpcTurnMap Δvx Δvy x 2])
        (fun x => WithLp.toLp 2 ![x 0, x 3]) (multivariateGaussian μ S) =ᵐ[
      (multivariateGaussian μ S).map (fun x => WithLp.toLp 2 ![x 0, x 3])]
      fun z =>
        multivariateGaussian
          (WithLp.toLp 2 ![
            μ 1 - lpcTurnPerturbBeta Δvx Δvy (z 0) (z 1),
            μ 2 - lpcTurnPerturbRate Δvx Δvy (z 0) (z 1)])
          (lpcSubCov S) := by
  rcases h0 with ⟨h01, h02, h31, h32⟩
  have h10 : S 1 0 = 0 := by simpa [h01] using (hS.isHermitian.apply 1 0).symm
  have h20 : S 2 0 = 0 := by simpa [h02] using (hS.isHermitian.apply 2 0).symm
  have h13 : S 1 3 = 0 := by simpa [h31] using (hS.isHermitian.apply 1 3).symm
  have h23 : S 2 3 = 0 := by simpa [h32] using (hS.isHermitian.apply 2 3).symm
  have h12 : (lpcSplitCov S).submatrix Sum.inl Sum.inr = 0 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [lpcSplitCov, h10]
    · simp [lpcSplitCov, h13]
    · simp [lpcSplitCov, h20]
    · simp [lpcSplitCov, h23]
  have h21 : (lpcSplitCov S).submatrix Sum.inr Sum.inl = 0 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [lpcSplitCov, h01]
    · simp [lpcSplitCov, h02]
    · simp [lpcSplitCov, h31]
    · simp [lpcSplitCov, h32]
  filter_upwards [condDistrib_postManoeuvre_lpc Δvx Δvy μ hS] with z hz
  rw [hz]
  have hm : (lpcSplitMean μ).gaussianCondMean (lpcSplitCov S) z =
      WithLp.toLp 2 ![μ 1, μ 2] := by
    rw [EuclideanSpace.gaussianCondMean_def, h12, Matrix.zero_mul, zero_toEuclideanLin_apply,
      add_zero]
    ext i
    fin_cases i <;> rfl
  have hc : (lpcSplitCov S).gaussianCondCov = lpcSubCov S := by
    rw [Matrix.gaussianCondCov_def, h12, h21, Matrix.zero_mul, Matrix.mul_zero, sub_zero,
      lpcSplitCov_submatrix_inl_inl]
  rw [hm, hc]
  rfl

/-- Regular conditional distribution of `(β̇⁺, ρ̇⁺)` given `(β⁺, ρ⁺)` directly under the
post-manoeuvre pushforward law `(multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy)` for an
arbitrary positive-semidefinite Gaussian prior `N(μ, S)`. -/
theorem condDistrib_postManoeuvre_map_lpc (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) :
    condDistrib
        (fun xPlus => WithLp.toLp 2 ![xPlus 1, xPlus 2])
        (fun xPlus => WithLp.toLp 2 ![xPlus 0, xPlus 3])
        ((multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy)) =ᵐ[
      ((multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy)).map
        (fun xPlus => WithLp.toLp 2 ![xPlus 0, xPlus 3])]
      fun z =>
        let mCond := (lpcSplitMean μ).gaussianCondMean (lpcSplitCov S) z
        multivariateGaussian
          (WithLp.toLp 2 ![
            mCond 0 - lpcTurnPerturbBeta Δvx Δvy (z 0) (z 1),
            mCond 1 - lpcTurnPerturbRate Δvx Δvy (z 0) (z 1)])
          (lpcSplitCov S).gaussianCondCov := by
  have hX : Measurable
      (fun xPlus : EuclideanSpace ℝ (Fin 4) => WithLp.toLp 2 ![xPlus 0, xPlus 3]) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i => ?_)
    fin_cases i <;> fun_prop
  have hY : Measurable
      (fun xPlus : EuclideanSpace ℝ (Fin 4) => WithLp.toLp 2 ![xPlus 1, xPlus 2]) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i => ?_)
    fin_cases i <;> fun_prop
  have heq := condDistrib_map_measurableEquiv (ν := multivariateGaussian μ S)
    (lpcTurnMeasurableEquiv Δvx Δvy) hX hY
  simp only [coe_lpcTurnMeasurableEquiv, Function.comp_def, lpcTurnMap_apply_zero,
    lpcTurnMap_apply_three] at heq
  refine heq.trans ?_
  rw [map_obs_lpcTurnMap Δvx Δvy (multivariateGaussian μ S)]
  exact condDistrib_postManoeuvre_lpc Δvx Δvy μ hS

/-- Regular conditional distribution of `(β̇⁺, ρ̇⁺)` given `(β⁺, ρ⁺)` directly under the
post-manoeuvre pushforward law `(multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy)` when the
prior `(β, ρ)` is uncorrelated with `(β̇, ρ̇)`. -/
theorem condDistrib_postManoeuvre_map_lpc_of_uncorrelated (Δvx Δvy : ℝ)
    (μ : EuclideanSpace ℝ (Fin 4)) {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef)
    (h0 : S 0 1 = 0 ∧ S 0 2 = 0 ∧ S 3 1 = 0 ∧ S 3 2 = 0) :
    condDistrib
        (fun xPlus => WithLp.toLp 2 ![xPlus 1, xPlus 2])
        (fun xPlus => WithLp.toLp 2 ![xPlus 0, xPlus 3])
        ((multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy)) =ᵐ[
      ((multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy)).map
        (fun xPlus => WithLp.toLp 2 ![xPlus 0, xPlus 3])]
      fun z =>
        multivariateGaussian
          (WithLp.toLp 2 ![
            μ 1 - lpcTurnPerturbBeta Δvx Δvy (z 0) (z 1),
            μ 2 - lpcTurnPerturbRate Δvx Δvy (z 0) (z 1)])
          (lpcSubCov S) := by
  have hX : Measurable
      (fun xPlus : EuclideanSpace ℝ (Fin 4) => WithLp.toLp 2 ![xPlus 0, xPlus 3]) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i => ?_)
    fin_cases i <;> fun_prop
  have hY : Measurable
      (fun xPlus : EuclideanSpace ℝ (Fin 4) => WithLp.toLp 2 ![xPlus 1, xPlus 2]) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i => ?_)
    fin_cases i <;> fun_prop
  have heq := condDistrib_map_measurableEquiv (ν := multivariateGaussian μ S)
    (lpcTurnMeasurableEquiv Δvx Δvy) hX hY
  simp only [coe_lpcTurnMeasurableEquiv, Function.comp_def, lpcTurnMap_apply_zero,
    lpcTurnMap_apply_three] at heq
  refine heq.trans ?_
  rw [map_obs_lpcTurnMap Δvx Δvy (multivariateGaussian μ S)]
  exact condDistrib_postManoeuvre_lpc_of_uncorrelated Δvx Δvy μ hS h0

/-! ### Positive-Definite Prior Counterexamples for Conditional Mean Sign and Cross-Covariance -/

private def correlatedPriorCov : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 1 / 2, 0, 0],
              ![1 / 2, 1, 0, 0],
              ![0, 0, 1, 0],
              ![0, 0, 0, 1]]

private lemma posDef_correlatedPriorCov : correlatedPriorCov.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [correlatedPriorCov]
  · have hquad : star x ⬝ᵥ correlatedPriorCov *ᵥ x =
        (x 0 + x 1 / 2) ^ 2 + 3 / 4 * x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
      simp [correlatedPriorCov, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      ring
    rw [hquad]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    fin_cases i
    · by_cases hx1 : x 1 = 0
      · have h0 : 0 < (x 0 + x 1 / 2) ^ 2 := by
          rw [hx1]
          simpa using sq_pos_of_ne_zero hi
        positivity
      · have h1 : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
        positivity
    · have h1 : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hi
      positivity
    · have h2 : 0 < x 2 ^ 2 := sq_pos_of_ne_zero hi
      positivity
    · have h3 : 0 < x 3 ^ 2 := sq_pos_of_ne_zero hi
      positivity

/-- Positive-definite Gaussian prior counterexample (`μ = 0`, `S = I₄`, `Δvx = 1`, `Δvy = 0`)
showing that the LPC post-manoeuvre conditional distribution of `(β̇⁺, ρ̇⁺)` given `(β⁺, ρ⁺)` does
not almost-everywhere equal the kernel with `+ f₁` and `+ f₂` in the conditional mean. -/
theorem condDistrib_postManoeuvre_lpc_printed_sign_ne :
    let μ : EuclideanSpace ℝ (Fin 4) := 0
    let S : Matrix (Fin 4) (Fin 4) ℝ := 1
    S.PosDef ∧
      ¬ (condDistrib
          (fun xPlus => WithLp.toLp 2 ![xPlus 1, xPlus 2])
          (fun xPlus => WithLp.toLp 2 ![xPlus 0, xPlus 3])
          ((multivariateGaussian μ S).map (lpcTurnMap 1 0)) =ᵐ[
        ((multivariateGaussian μ S).map (lpcTurnMap 1 0)).map
          (fun xPlus => WithLp.toLp 2 ![xPlus 0, xPlus 3])]
        fun z =>
          multivariateGaussian
            (WithLp.toLp 2 ![
              μ 1 + lpcTurnPerturbBeta 1 0 (z 0) (z 1),
              μ 2 + lpcTurnPerturbRate 1 0 (z 0) (z 1)])
            (lpcSubCov S)) := by
  dsimp only
  refine ⟨Matrix.PosDef.one, fun hplus => ?_⟩
  have h0 : (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 1 = 0 ∧ (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 2 = 0 ∧
      (1 : Matrix (Fin 4) (Fin 4) ℝ) 3 1 = 0 ∧ (1 : Matrix (Fin 4) (Fin 4) ℝ) 3 2 = 0 := by
    simp
  have hminus := condDistrib_postManoeuvre_map_lpc_of_uncorrelated 1 0 0
    (Matrix.PosDef.one : (1 : Matrix (Fin 4) (Fin 4) ℝ).PosDef).posSemidef h0
  have hae := hminus.symm.trans hplus
  rw [map_obs_lpcTurnMap 1 0 (multivariateGaussian 0 1)] at hae
  have hobs_eq : (fun x : EuclideanSpace ℝ (Fin 4) => WithLp.toLp 2 ![x 0, x 3]) =
      fun x => WithLp.toLp 2 (fun k => x (lpcObsIdx k)) := by
    ext x i
    fin_cases i <;> rfl
  have hmap_obs : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4))
      (1 : Matrix (Fin 4) (Fin 4) ℝ)).map
      (fun x : EuclideanSpace ℝ (Fin 4) => WithLp.toLp 2 ![x 0, x 3]) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hobs_eq, TauCeti.Probability.map_comp_multivariateGaussian 0
      (Matrix.PosDef.one : (1 : Matrix (Fin 4) (Fin 4) ℝ).PosDef).posSemidef lpcObsIdx]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hmap_obs, TauCeti.Probability.multivariateGaussian_eq_withDensity
    (Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef) 0] at hae
  let κMinus : EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) := fun z =>
    multivariateGaussian
      (WithLp.toLp 2 ![
        (0 : EuclideanSpace ℝ (Fin 4)) 1 - lpcTurnPerturbBeta 1 0 (z 0) (z 1),
        (0 : EuclideanSpace ℝ (Fin 4)) 2 - lpcTurnPerturbRate 1 0 (z 0) (z 1)])
      (lpcSubCov 1)
  let κPlus : EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) := fun z =>
    multivariateGaussian
      (WithLp.toLp 2 ![
        (0 : EuclideanSpace ℝ (Fin 4)) 1 + lpcTurnPerturbBeta 1 0 (z 0) (z 1),
        (0 : EuclideanSpace ℝ (Fin 4)) 2 + lpcTurnPerturbRate 1 0 (z 0) (z 1)])
      (lpcSubCov 1)
  have hwd0 : (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 1))
      {z : EuclideanSpace ℝ (Fin 2) | κMinus z ≠ κPlus z} = 0 := hae
  rw [withDensity_apply_eq_zero'
    (TauCeti.Probability.measurable_multivariateGaussianPDF 0 1).aemeasurable] at hwd0
  have hpdf_nz : {z : EuclideanSpace ℝ (Fin 2) |
      TauCeti.Probability.multivariateGaussianPDF 0 1 z ≠ 0} = Set.univ := by
    ext z
    simp [(TauCeti.Probability.multivariateGaussianPDF_pos
      (Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef).det_pos 0 z).ne']
  rw [hpdf_nz, Set.univ_inter] at hwd0
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {z | Real.cos (z 0) ≠ 0}
  have hU_open : IsOpen U :=
    isOpen_compl_singleton.preimage
      (Real.continuous_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)
  have hU_ne : (volume : Measure (EuclideanSpace ℝ (Fin 2))) U ≠ 0 :=
    hU_open.measure_ne_zero volume ⟨0, by simp [U]⟩
  have hex : ∃ z ∈ U, κMinus z = κPlus z := by
    by_contra! hdisj
    have hsub : U ⊆ {z : EuclideanSpace ℝ (Fin 2) | κMinus z ≠ κPlus z} := fun z hz => hdisj z hz
    exact hU_ne (measure_mono_null hsub hwd0)
  obtain ⟨z, hzU, hzeq⟩ := hex
  have hint := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin 2)) => ∫ w, w.ofLp 0 ∂m) hzeq
  simp only [κMinus, κPlus, TauCeti.Probability.integral_eval_multivariateGaussian] at hint
  simp only [PiLp.zero_apply, zero_sub, zero_add, Matrix.cons_val_zero, lpcTurnPerturbBeta_apply,
    one_mul, zero_mul, sub_zero] at hint
  have hmul : Real.exp (-z 1) * Real.cos (z 0) = 0 := by linarith
  exact hzU ((mul_eq_zero.mp hmul).resolve_left (Real.exp_ne_zero _))

/-- Positive-definite Gaussian prior counterexample with nonzero cross-covariance (`S 0 1 = 1 / 2`)
showing that the LPC post-manoeuvre conditional distribution of `(β̇⁺, ρ̇⁺)` given `(β⁺, ρ⁺)` does
not almost-everywhere equal the unconditioned-submatrix Gaussian kernel using `lpcSubCov S`. -/
theorem condDistrib_postManoeuvre_lpc_subcov_ne_of_correlated :
    let μ : EuclideanSpace ℝ (Fin 4) := 0
    let S : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![1, 1 / 2, 0, 0],
                  ![1 / 2, 1, 0, 0],
                  ![0, 0, 1, 0],
                  ![0, 0, 0, 1]]
    S.PosDef ∧
      ¬ (condDistrib
          (fun xPlus => WithLp.toLp 2 ![xPlus 1, xPlus 2])
          (fun xPlus => WithLp.toLp 2 ![xPlus 0, xPlus 3])
          ((multivariateGaussian μ S).map (lpcTurnMap 1 0)) =ᵐ[
        ((multivariateGaussian μ S).map (lpcTurnMap 1 0)).map
          (fun xPlus => WithLp.toLp 2 ![xPlus 0, xPlus 3])]
        fun z =>
          multivariateGaussian
            (WithLp.toLp 2 ![
              μ 1 - lpcTurnPerturbBeta 1 0 (z 0) (z 1),
              μ 2 - lpcTurnPerturbRate 1 0 (z 0) (z 1)])
            (lpcSubCov S)) := by
  change correlatedPriorCov.PosDef ∧ _
  refine ⟨posDef_correlatedPriorCov, fun hnaive => ?_⟩
  let S := correlatedPriorCov
  have hS : S.PosSemidef := posDef_correlatedPriorCov.posSemidef
  have htrue := condDistrib_postManoeuvre_map_lpc 1 0 0 hS
  have hobs_meas : Measurable
      (fun xPlus : EuclideanSpace ℝ (Fin 4) => WithLp.toLp 2 ![xPlus 0, xPlus 3]) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i => ?_)
    fin_cases i <;> fun_prop
  have : IsProbabilityMeasure (((multivariateGaussian 0 S).map (lpcTurnMap 1 0)).map
      (fun xPlus => WithLp.toLp 2 ![xPlus 0, xPlus 3])) := by
    rw [map_obs_lpcTurnMap 1 0 (multivariateGaussian 0 S)]
    exact ⟨by rw [Measure.map_apply hobs_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  obtain ⟨z, hz⟩ := (htrue.symm.trans hnaive).exists
  have hcov := congrArg (fun m => TauCeti.covMatrix m 0 0) hz
  have hSsplit : (lpcSplitCov S).PosSemidef := hS.submatrix lpcSplitEquiv
  have hSub : (lpcSubCov S).PosSemidef := hS.submatrix lpcRatesIdx
  change TauCeti.covMatrix (multivariateGaussian _ (lpcSplitCov S).gaussianCondCov) 0 0 =
    TauCeti.covMatrix (multivariateGaussian _ (lpcSubCov S)) 0 0 at hcov
  rw [TauCeti.Probability.covMatrix_multivariateGaussian _ hSsplit.gaussianCondCov,
    TauCeti.Probability.covMatrix_multivariateGaussian _ hSub] at hcov
  have hinr : (lpcSplitCov S).submatrix Sum.inr Sum.inr = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lpcSplitCov, S, correlatedPriorCov, lpcObsIdx]
  have hpd_inr : ((lpcSplitCov S).submatrix Sum.inr Sum.inr).PosDef := by
    rw [hinr]
    exact Matrix.PosDef.one
  rw [Matrix.gaussianCondCov_of_posDef hpd_inr, hinr, inv_one, Matrix.mul_one] at hcov
  simp [lpcSplitCov, lpcSubCov, S, correlatedPriorCov, lpcRatesIdx, lpcObsIdx,
    Matrix.mul_apply, Fin.sum_univ_two] at hcov

/-- Positive-definite Gaussian prior counterexample with nonzero cross-covariance (`S 0 1 = 1 / 2`)
showing that the MPC post-manoeuvre conditional distribution of `(β̇⁺, ρ̇⁺, s⁺)` given `β⁺` does
not almost-everywhere equal the unconditioned-submatrix Gaussian kernel using `mpcSubCov S`. -/
theorem condDistrib_postManoeuvre_mpc_subcov_ne_of_correlated :
    let μ : EuclideanSpace ℝ (Fin 4) := 0
    let S : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![1, 1 / 2, 0, 0],
                  ![1 / 2, 1, 0, 0],
                  ![0, 0, 1, 0],
                  ![0, 0, 0, 1]]
    S.PosDef ∧
      ¬ (condDistrib
          (fun xPlus => WithLp.toLp 2 ![xPlus 1, xPlus 2, xPlus 3])
          (fun xPlus => WithLp.toLp 2 ![xPlus 0])
          ((multivariateGaussian μ S).map (mpcTurnMap 1 0)) =ᵐ[
        ((multivariateGaussian μ S).map (mpcTurnMap 1 0)).map
          (fun xPlus => WithLp.toLp 2 ![xPlus 0])]
        fun b =>
          let c₁ := Real.cos (b 0)
          let c₂ := Real.sin (b 0)
          let P := mpcCondMatrix c₁ c₂
          multivariateGaussian
            (WithLp.toLp 2 ![μ 1 - c₁ * μ 3, μ 2 - c₂ * μ 3, μ 3])
            (P * mpcSubCov S * Pᵀ)) := by
  change correlatedPriorCov.PosDef ∧ _
  refine ⟨posDef_correlatedPriorCov, fun hnaive => ?_⟩
  let S := correlatedPriorCov
  have hS : S.PosSemidef := posDef_correlatedPriorCov.posSemidef
  have htrue := condDistrib_postManoeuvre_map_mpc 1 0 0 hS
  have hobs_meas : Measurable
      (fun xPlus : EuclideanSpace ℝ (Fin 4) => WithLp.toLp 2 ![xPlus 0]) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i => ?_)
    fin_cases i
    fun_prop
  have : IsProbabilityMeasure (((multivariateGaussian 0 S).map (mpcTurnMap 1 0)).map
      (fun xPlus => WithLp.toLp 2 ![xPlus 0])) := by
    rw [map_bearing_mpcTurnMap 1 0 (multivariateGaussian 0 S)]
    exact ⟨by rw [Measure.map_apply hobs_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  obtain ⟨b, hb⟩ := (htrue.symm.trans hnaive).exists
  have hcov := congrArg (fun m => TauCeti.covMatrix m 0 0) hb
  have hSsplit : (mpcSplitCov S).PosSemidef := hS.submatrix mpcSplitEquiv
  have hSub : (mpcSubCov S).PosSemidef := hS.submatrix Fin.succ
  let P₁ := mpcCondMatrix (1 * Real.cos (b 0) - 0 * Real.sin (b 0))
    (1 * Real.sin (b 0) + 0 * Real.cos (b 0))
  let P₂ := mpcCondMatrix (Real.cos (b 0)) (Real.sin (b 0))
  have hPeq : P₁ = P₂ := by simp [P₁, P₂]
  have hpsd1 : (P₂ * (mpcSplitCov S).gaussianCondCov * P₂ᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hSsplit.gaussianCondCov.mul_mul_conjTranspose_same P₂
  have hpsd2 : (P₂ * mpcSubCov S * P₂ᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hSub.mul_mul_conjTranspose_same P₂
  change TauCeti.covMatrix
      (multivariateGaussian _ (P₁ * (mpcSplitCov S).gaussianCondCov * P₁ᵀ)) 0 0 =
    TauCeti.covMatrix (multivariateGaussian _ (P₂ * mpcSubCov S * P₂ᵀ)) 0 0 at hcov
  rw [hPeq, TauCeti.Probability.covMatrix_multivariateGaussian _ hpsd1,
    TauCeti.Probability.covMatrix_multivariateGaussian _ hpsd2] at hcov
  have hinr : (mpcSplitCov S).submatrix Sum.inr Sum.inr = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [mpcSplitCov, S, correlatedPriorCov]
  have hpd_inr : ((mpcSplitCov S).submatrix Sum.inr Sum.inr).PosDef := by
    rw [hinr]
    exact Matrix.PosDef.one
  rw [Matrix.gaussianCondCov_of_posDef hpd_inr, hinr, inv_one, Matrix.mul_one] at hcov
  simp [P₂, mpcCondMatrix, mpcSplitCov, mpcSubCov, S, correlatedPriorCov,
    Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] at hcov

end Papers.arxiv_2406_19599
