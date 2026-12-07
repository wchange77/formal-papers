module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuntong Gu, Xiangming meng, Zhiyuan Lin,
   Sheng Wu, Linling Kuang, "Generative Spectrum Cartography: Unified Reconstruction and Active
   Sensing via Diffusion Models", arXiv:2512.20108 (v2), https://arxiv.org/abs/2512.20108v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Posterior
public import Papers.arxiv_2512_20108.ObservationModels

import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# DDPM Forward-Reverse Bayesian Posterior Disintegration

This module formalizes the exact single-step DDPM forward-marginal recursion and Bayesian posterior
disintegration from Section III of *Generative Spectrum Cartography: Unified Reconstruction and
Active Sensing via Diffusion Models* (`arXiv:2512.20108v2`, `IEEE_TAES_regular_template_latex.tex`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_20108.ddpmForwardMarginalKernel`,
  `Papers.arxiv_2512_20108.ddpmReverseTransitionKernel`: Markov transition kernels for the
  forward diffusion marginal $q(\mathbf{x}_t \mid \mathbf{x}_0)$ and the tractable reverse step
  $q(\mathbf{x}_{t-1} \mid \mathbf{x}_t, \mathbf{x}_0)$ given the clean signal $\mathbf{x}_0$.
* `Papers.arxiv_2512_20108.ddpmForwardStepKernel_comp_marginalMeasure`,
  `Papers.arxiv_2512_20108.ddpmForwardStepKernel_comp_marginalKernel`: exact forward-marginal
  recursion $q(\mathbf{x}_t \mid \mathbf{x}_{t-1}) \circ q(\mathbf{x}_{t-1} \mid \mathbf{x}_0) =
  q(\mathbf{x}_t \mid \mathbf{x}_0)$.
* `Papers.arxiv_2512_20108.compProd_ddpmReverseTransitionKernel_eq_map_swap`,
  `Papers.arxiv_2512_20108.ddpmReverseKernel_ae_eq_posterior`: exact Bayesian posterior
  disintegration of the single-step DDPM forward kernel.

## Source correspondence

* `IEEE_TAES_regular_template_latex.tex`, Section III (`lines 528–575`):
  `\label{eq:posterior_marginal_recursion}`, `\label{eq:reverse_marginal_cond}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder NNReal ENNReal ProbabilityTheory

namespace Papers.arxiv_2512_20108

open scoped Papers.arxiv_2512_20108

/-! ### Internal affine-Gaussian conjugate disintegration machinery -/

section InternalGaussian

private lemma posSemidef_smul_one {ι : Type*} [DecidableEq ι] {c : ℝ} (hc : 0 ≤ c) :
    (c • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hc

private lemma posDef_smul_one {ι : Type*} [DecidableEq ι] {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hc

private lemma inv_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix ι ι ℝ))⁻¹ = c⁻¹ • (1 : Matrix ι ι ℝ) :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, Matrix.mul_one]

private lemma toEuclideanLin_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (x : EuclideanSpace ℝ ι) :
    (c • (1 : Matrix ι ι ℝ)).toEuclideanLin x = c • x := by
  ext i
  have h : ((c • (1 : Matrix ι ι ℝ)).toEuclideanLin x).ofLp =
      (c • (1 : Matrix ι ι ℝ)).mulVec x.ofLp := by
    simpa only [Matrix.toLin'_apply] using
      Matrix.ofLp_toLpLin (p := 2) (q := 2) (c • (1 : Matrix ι ι ℝ)) x
  change ((c • (1 : Matrix ι ι ℝ)).toEuclideanLin x).ofLp i = _
  rw [h, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl

private lemma posSemidef_fromBlocks_diag {ι κ : Type*} [Finite ι] [Finite κ]
    {P : Matrix ι ι ℝ} {Q : Matrix κ κ ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (Matrix.fromBlocks P (0 : Matrix ι κ ℝ) (0 : Matrix κ ι ℝ) Q).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ
  let E₁ : Matrix (ι ⊕ κ) ι ℝ := Matrix.fromRows 1 0
  let E₂ : Matrix (ι ⊕ κ) κ ℝ := Matrix.fromRows 0 1
  have hsum : E₁ * P * E₁ᴴ + E₂ * Q * E₂ᴴ =
      Matrix.fromBlocks P (0 : Matrix ι κ ℝ) (0 : Matrix κ ι ℝ) Q := by
    simp only [E₁, E₂, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext (i | k) (j | l) <;> simp [Matrix.mul_apply, Matrix.one_apply]
  rw [← hsum]
  exact (hP.mul_mul_conjTranspose_same E₁).add (hQ.mul_mul_conjTranspose_same E₂)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private def affineBlockMean (m : EuclideanSpace ℝ ι) (F : Matrix κ ι ℝ)
    (u : EuclideanSpace ℝ κ) : EuclideanSpace ℝ (ι ⊕ κ) :=
  (Matrix.fromBlocks (1 : Matrix ι ι ℝ) (0 : Matrix ι κ ℝ) F (1 : Matrix κ κ ℝ)).toEuclideanLin
    (EuclideanSpace.sumEquivProd.symm (m, u))

private def affineBlockCov (P : Matrix ι ι ℝ) (F : Matrix κ ι ℝ) (Q : Matrix κ κ ℝ) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  let L : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks 1 0 F 1
  L * Matrix.fromBlocks P 0 0 Q * Lᵀ

private lemma posSemidef_affineBlockCov {P : Matrix ι ι ℝ} {Q : Matrix κ κ ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (F : Matrix κ ι ℝ) :
    (affineBlockCov P F Q).PosSemidef := by
  simpa only [affineBlockCov, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_fromBlocks_diag hP hQ).mul_mul_conjTranspose_same
      (Matrix.fromBlocks (1 : Matrix ι ι ℝ) (0 : Matrix ι κ ℝ) F (1 : Matrix κ κ ℝ))

private lemma affineBlockCov_eq_fromBlocks (P : Matrix ι ι ℝ) (F : Matrix κ ι ℝ)
    (Q : Matrix κ κ ℝ) :
    affineBlockCov P F Q = Matrix.fromBlocks P (P * Fᵀ) (F * P) (F * P * Fᵀ + Q) := by
  unfold affineBlockCov; dsimp only
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [Matrix.mul_assoc]

private lemma sumEquivProd_affineBlockMean (m : EuclideanSpace ℝ ι) (F : Matrix κ ι ℝ)
    (u : EuclideanSpace ℝ κ) :
    EuclideanSpace.sumEquivProd (affineBlockMean m F u) = (m, F.toEuclideanLin m + u) := by
  have happly : (affineBlockMean m F u).ofLp =
      (Matrix.fromBlocks (1 : Matrix ι ι ℝ) (0 : Matrix ι κ ℝ) F (1 : Matrix κ κ ℝ)).mulVec
        (EuclideanSpace.sumEquivProd.symm (m, u)).ofLp := by
    simpa only [affineBlockMean, Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2)
      (Matrix.fromBlocks (1 : Matrix ι ι ℝ) (0 : Matrix ι κ ℝ) F (1 : Matrix κ κ ℝ))
      (EuclideanSpace.sumEquivProd.symm (m, u))
  have hsymm : (EuclideanSpace.sumEquivProd.symm (m, u)).ofLp = Sum.elim m.ofLp u.ofLp := by
    ext (a | b) <;> rfl
  have hF : (F.toEuclideanLin m).ofLp = F.mulVec m.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) F m
  ext i
  · change (affineBlockMean m F u).ofLp (Sum.inl i) = m.ofLp i
    rw [happly, hsymm, Matrix.fromBlocks_mulVec]; simp
  · change (affineBlockMean m F u).ofLp (Sum.inr i) = (F.toEuclideanLin m + u).ofLp i
    rw [happly, hsymm, Matrix.fromBlocks_mulVec, WithLp.ofLp_add, hF]; simp

private lemma prod_multivariateGaussian_eq_map_sumEquivProd
    (m : EuclideanSpace ℝ ι) {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (u : EuclideanSpace ℝ κ) {Q : Matrix κ κ ℝ} (hQ : Q.PosSemidef) :
    (multivariateGaussian m P).prod (multivariateGaussian u Q) =
      (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (m, u))
        (Matrix.fromBlocks P 0 0 Q)).map EuclideanSpace.sumEquivProd := by
  let m₀ := EuclideanSpace.sumEquivProd.symm (m, u)
  let S₀ := Matrix.fromBlocks P (0 : Matrix ι κ ℝ) (0 : Matrix κ ι ℝ) Q
  have hS₀ : S₀.PosSemidef := posSemidef_fromBlocks_diag hP hQ
  have hindep :=
    (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff m₀ hS₀).mpr rfl
  let E₁ : Matrix ι (ι ⊕ κ) ℝ := Matrix.fromCols 1 0
  let E₂ : Matrix κ (ι ⊕ κ) ℝ := Matrix.fromCols 0 1
  have hE₁_vec (z : EuclideanSpace ℝ (ι ⊕ κ)) :
      E₁.toEuclideanLin z = (EuclideanSpace.sumEquivProd z).1 := by
    ext i
    have h : (E₁.toEuclideanLin z).ofLp = E₁.mulVec z.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) E₁ z
    change (E₁.toEuclideanLin z).ofLp i = _; rw [h, Matrix.fromCols_mulVec]; simp
  have hE₂_vec (z : EuclideanSpace ℝ (ι ⊕ κ)) :
      E₂.toEuclideanLin z = (EuclideanSpace.sumEquivProd z).2 := by
    ext k
    have h : (E₂.toEuclideanLin z).ofLp = E₂.mulVec z.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) E₂ z
    change (E₂.toEuclideanLin z).ofLp k = _; rw [h, Matrix.fromCols_mulVec]; simp
  have hcov₁ : E₁ * S₀ * E₁ᵀ = P := by
    ext i j; simp [E₁, S₀, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
      Matrix.fromCols_mul_fromRows]
  have hcov₂ : E₂ * S₀ * E₂ᵀ = Q := by
    ext i j; simp [E₂, S₀, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
      Matrix.fromCols_mul_fromRows]
  have hlaw₁ : HasLaw (fun z ↦ (EuclideanSpace.sumEquivProd z).1)
      (multivariateGaussian m P) (multivariateGaussian m₀ S₀) := by
    refine ⟨by fun_prop, ?_⟩
    have hm := TauCeti.Probability.map_affine_multivariateGaussian m₀ hS₀ E₁ 0
    rw [hcov₁, add_zero, hE₁_vec] at hm
    have hmean : (EuclideanSpace.sumEquivProd m₀).1 = m := by simp [m₀]
    simpa only [hE₁_vec, hmean, add_zero] using hm
  have hlaw₂ : HasLaw (fun z ↦ (EuclideanSpace.sumEquivProd z).2)
      (multivariateGaussian u Q) (multivariateGaussian m₀ S₀) := by
    refine ⟨by fun_prop, ?_⟩
    have hm := TauCeti.Probability.map_affine_multivariateGaussian m₀ hS₀ E₂ 0
    rw [hcov₂, add_zero, hE₂_vec] at hm
    have hmean : (EuclideanSpace.sumEquivProd m₀).2 = u := by simp [m₀]
    simpa only [hE₂_vec, hmean, add_zero] using hm
  exact (hindep.hasLaw_prod hlaw₁ hlaw₂).map_eq.symm

private lemma compProd_affineGaussian_eq_map_swap
    (m : EuclideanSpace ℝ ι) {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (F : Matrix κ ι ℝ) (u : EuclideanSpace ℝ κ) {Q : Matrix κ κ ℝ} (hQ : Q.PosSemidef)
    (κ_aff : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)) [IsMarkovKernel κ_aff]
    (hκ : ∀ x, κ_aff x = multivariateGaussian (F.toEuclideanLin x + u) Q) :
    ((multivariateGaussian m P) ⊗ₘ κ_aff).map Prod.swap =
      multivariateGaussian (F.toEuclideanLin m + u) (F * P * Fᵀ + Q) ⊗ₘ
        (affineBlockMean m F u).gaussianCondKernel (affineBlockCov P F Q) := by
  let μ := multivariateGaussian m P; let ν := multivariateGaussian u Q
  have hcompProd : μ ⊗ₘ κ_aff =
      (μ.prod ν).map (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
        (p.1, F.toEuclideanLin p.1 + p.2)) := by
    have hg : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
        (p.1, F.toEuclideanLin p.1 + p.2)) := by fun_prop
    ext s hs
    rw [Measure.compProd_apply hs, Measure.map_apply hg hs, Measure.prod_apply (hg hs)]
    refine lintegral_congr fun x ↦ ?_
    have hshift : κ_aff x = ν.map (fun n ↦ F.toEuclideanLin x + n) := by
      rw [hκ x]; simpa only [one_smul, one_pow] using
        (TauCeti.Probability.map_add_smul_multivariateGaussian u hQ (F.toEuclideanLin x) 1).symm
    rw [hshift, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]; rfl
  let m₀ := EuclideanSpace.sumEquivProd.symm (m, u)
  let S₀ := Matrix.fromBlocks P (0 : Matrix ι κ ℝ) (0 : Matrix κ ι ℝ) Q
  let L : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks 1 0 F 1
  have hmapL : (multivariateGaussian m₀ S₀).map L.toEuclideanLin =
      multivariateGaussian (affineBlockMean m F u) (affineBlockCov P F Q) := by
    simpa only [add_zero, affineBlockMean, affineBlockCov] using
      TauCeti.Probability.map_affine_multivariateGaussian m₀ (posSemidef_fromBlocks_diag hP hQ) L 0
  have hdisint := (affineBlockMean m F u).map_snd_fst_multivariateGaussian
    (posSemidef_affineBlockCov hP hQ F)
  have hm_snd : (EuclideanSpace.sumEquivProd (affineBlockMean m F u)).2 =
      F.toEuclideanLin m + u := by rw [sumEquivProd_affineBlockMean]
  have hS_snd : (affineBlockCov P F Q).submatrix Sum.inr Sum.inr = F * P * Fᵀ + Q := by
    rw [affineBlockCov_eq_fromBlocks P F Q]; rfl
  rw [hm_snd, hS_snd] at hdisint
  rw [← hdisint, ← hmapL, hcompProd, prod_multivariateGaussian_eq_map_sumEquivProd m hP u hQ,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext z; simp only [Function.comp_apply, Prod.swap]
  have hz : EuclideanSpace.sumEquivProd (L.toEuclideanLin z) =
      ((EuclideanSpace.sumEquivProd z).1,
        F.toEuclideanLin (EuclideanSpace.sumEquivProd z).1 +
          (EuclideanSpace.sumEquivProd z).2) := by
    conv_lhs => rw [(EuclideanSpace.sumEquivProd.symm_apply_apply z).symm]
    exact sumEquivProd_affineBlockMean (EuclideanSpace.sumEquivProd z).1 F
      (EuclideanSpace.sumEquivProd z).2
  rw [hz]

private lemma comp_affineGaussian_eq
    (m : EuclideanSpace ℝ ι) {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (F : Matrix κ ι ℝ) (u : EuclideanSpace ℝ κ) {Q : Matrix κ κ ℝ} (hQ : Q.PosSemidef)
    (κ_aff : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)) [IsMarkovKernel κ_aff]
    (hκ : ∀ x, κ_aff x = multivariateGaussian (F.toEuclideanLin x + u) Q) :
    κ_aff ∘ₘ multivariateGaussian m P =
      multivariateGaussian (F.toEuclideanLin m + u) (F * P * Fᵀ + Q) := by
  have hfst := congrArg Measure.fst (compProd_affineGaussian_eq_map_swap m hP F u hQ κ_aff hκ)
  rw [Measure.fst_map_swap, Measure.snd_compProd, Measure.fst_compProd] at hfst
  exact hfst

end InternalGaussian

/-! ### 1. Exact DDPM forward-reverse Bayesian posterior identity -/

section DDPMForwardReverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Markov transition kernel $\mathbf{x}_0 \mapsto q(\mathbf{x}_t \mid \mathbf{x}_0) =
\mathcal{N}(\sqrt{\bar{\alpha}_t}\,\mathbf{x}_0, (1 - \bar{\alpha}_t)\mathbf{I})$ of the forward
diffusion marginal given the clean signal $\mathbf{x}_0$. -/
def ddpmForwardMarginalKernel (αBar_t : ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) where
  toFun := ddpmForwardMarginalMeasure αBar_t
  measurable' := by
    have hmean : Measurable (fun x0 : EuclideanSpace ℝ ι ↦ Real.sqrt αBar_t • x0) :=
      (Continuous.const_smul continuous_id (Real.sqrt αBar_t)).measurable
    have hfun : ddpmForwardMarginalMeasure (ι := ι) αBar_t = fun x0 ↦
        multivariateGaussian (Real.sqrt αBar_t • x0) ((1 - αBar_t) • (1 : Matrix ι ι ℝ)) :=
      funext fun x0 ↦ ddpmForwardMarginalMeasure_def αBar_t x0
    rw [hfun]; exact measurable_multivariateGaussian.comp (hmean.prodMk measurable_const)

@[simp, grind =]
theorem ddpmForwardMarginalKernel_apply (αBar_t : ℝ) (x0 : EuclideanSpace ℝ ι) :
    ddpmForwardMarginalKernel αBar_t x0 = ddpmForwardMarginalMeasure αBar_t x0 := by rfl

scoped instance isMarkovKernel_ddpmForwardMarginalKernel (αBar_t : ℝ) :
    ProbabilityTheory.IsMarkovKernel (ddpmForwardMarginalKernel (ι := ι) αBar_t) :=
  ⟨fun x0 ↦ isProbabilityMeasure_ddpmForwardMarginalMeasure αBar_t x0⟩

@[simp, grind =]
theorem ddpmForwardMarginalMeasure_one (x0 : EuclideanSpace ℝ ι) :
    ddpmForwardMarginalMeasure 1 x0 = Measure.dirac x0 := by simp [ddpmForwardMarginalMeasure_def]

@[simp, grind =]
theorem ddpmForwardMarginalKernel_one :
    ddpmForwardMarginalKernel (ι := ι) 1 = Kernel.id := by
  ext x0 s hs; rw [ddpmForwardMarginalKernel_apply, ddpmForwardMarginalMeasure_one, Kernel.id_apply]

/-- Markov transition kernel $\mathbf{x}_t \mapsto q(\mathbf{x}_{t-1} \mid \mathbf{x}_t,
\mathbf{x}_0)$ of the tractable DDPM reverse transition for a fixed clean signal $\mathbf{x}_0$. -/
def ddpmReverseTransitionKernel (a_t b_t σTilde_t : ℝ) (x0 : EuclideanSpace ℝ ι) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  (ddpmReverseKernel a_t b_t σTilde_t).comap (fun x_t ↦ (x_t, x0))
    (measurable_id.prodMk measurable_const)

@[simp, grind =]
theorem ddpmReverseTransitionKernel_apply (a_t b_t σTilde_t : ℝ) (x0 x_t : EuclideanSpace ℝ ι) :
    ddpmReverseTransitionKernel a_t b_t σTilde_t x0 x_t =
      ddpmReverseMeasure a_t b_t σTilde_t x_t x0 := by
  rw [ddpmReverseTransitionKernel, Kernel.comap_apply, ddpmReverseKernel_apply]

scoped instance isMarkovKernel_ddpmReverseTransitionKernel (a_t b_t σTilde_t : ℝ)
    (x0 : EuclideanSpace ℝ ι) :
    ProbabilityTheory.IsMarkovKernel (ddpmReverseTransitionKernel a_t b_t σTilde_t x0) :=
  ⟨fun x_t ↦ by
    rw [ddpmReverseTransitionKernel_apply]
    exact isProbabilityMeasure_ddpmReverseMeasure a_t b_t σTilde_t x_t x0⟩

/-- Pushing forward the step-$(t-1)$ DDPM forward marginal $q(\mathbf{x}_{t-1} \mid \mathbf{x}_0)$
through the step-$t$ forward transition kernel $q(\mathbf{x}_t \mid \mathbf{x}_{t-1})$ yields the
step-$t$ forward marginal $q(\mathbf{x}_t \mid \mathbf{x}_0)$. -/
theorem ddpmForwardStepKernel_comp_marginalMeasure {α_t αBar_prev αBar_t β_t : ℝ}
    (hα : α_t = 1 - β_t) (hαBar : αBar_t = α_t * αBar_prev)
    (hβ₀ : 0 ≤ β_t) (hβ₁ : β_t ≤ 1) (hαPrev₀ : 0 ≤ αBar_prev) (hαPrev₁ : αBar_prev ≤ 1)
    (x0 : EuclideanSpace ℝ ι) :
    ddpmForwardStepKernel β_t ∘ₘ ddpmForwardMarginalMeasure αBar_prev x0 =
      ddpmForwardMarginalMeasure αBar_t x0 := by
  have h1β : 0 ≤ 1 - β_t := sub_nonneg.mpr hβ₁
  let F : Matrix ι ι ℝ := Real.sqrt (1 - β_t) • (1 : Matrix ι ι ℝ)
  have hκ : ∀ x_prev : EuclideanSpace ℝ ι, ddpmForwardStepKernel β_t x_prev =
      multivariateGaussian (F.toEuclideanLin x_prev + 0) (β_t • (1 : Matrix ι ι ℝ)) := fun x ↦ by
    rw [ddpmForwardStepKernel_apply, ddpmForwardStepMeasure_def, toEuclideanLin_smul_one, add_zero]
  have hcomp := comp_affineGaussian_eq (Real.sqrt αBar_prev • x0)
    (posSemidef_smul_one (sub_nonneg.mpr hαPrev₁)) F 0 (posSemidef_smul_one hβ₀)
    (ddpmForwardStepKernel β_t) hκ
  rw [ddpmForwardMarginalMeasure_def, hcomp, ddpmForwardMarginalMeasure_def]
  congr 1
  · rw [toEuclideanLin_smul_one, add_zero, smul_smul, ← Real.sqrt_mul' (1 - β_t) hαPrev₀,
      ← hα, ← hαBar]
  · simp only [F, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, ← add_smul]
    congr 1
    have hsq : Real.sqrt (1 - β_t) * Real.sqrt (1 - β_t) = 1 - β_t := Real.mul_self_sqrt h1β
    linear_combination (1 - αBar_prev) * hsq + hαBar + αBar_prev * hα

/-- Composing `ddpmForwardStepKernel β_t` with `ddpmForwardMarginalKernel αBar_prev` equals
`ddpmForwardMarginalKernel αBar_t`. -/
theorem ddpmForwardStepKernel_comp_marginalKernel {α_t αBar_prev αBar_t β_t : ℝ}
    (hα : α_t = 1 - β_t) (hαBar : αBar_t = α_t * αBar_prev)
    (hβ₀ : 0 ≤ β_t) (hβ₁ : β_t ≤ 1) (hαPrev₀ : 0 ≤ αBar_prev) (hαPrev₁ : αBar_prev ≤ 1) :
    ddpmForwardStepKernel (ι := ι) β_t ∘ₖ ddpmForwardMarginalKernel αBar_prev =
      ddpmForwardMarginalKernel αBar_t := by
  ext x0 s hs
  rw [Kernel.comp_apply' _ _ _ hs, ddpmForwardMarginalKernel_apply,
    ddpmForwardMarginalKernel_apply,
    ← ddpmForwardStepKernel_comp_marginalMeasure hα hαBar hβ₀ hβ₁ hαPrev₀ hαPrev₁ x0,
    Measure.bind_apply hs (Kernel.aemeasurable _)]

/-- Exact swapped composition-product identity between the forward DDPM step from
$\mathbf{x}_{t-1}$ to $\mathbf{x}_t$ and the reverse Gaussian transition kernel
`ddpmReverseTransitionKernel`. -/
theorem compProd_ddpmReverseTransitionKernel_eq_map_swap {α_t αBar_prev αBar_t β_t : ℝ}
    (hα : α_t = 1 - β_t) (hαBar : αBar_t = α_t * αBar_prev)
    (hβ₀ : 0 < β_t) (hβ₁ : β_t < 1) (hαPrev₀ : 0 ≤ αBar_prev) (hαPrev₁ : αBar_prev ≤ 1)
    (x0 : EuclideanSpace ℝ ι) :
    ddpmForwardMarginalMeasure αBar_t x0 ⊗ₘ
        ddpmReverseTransitionKernel
          (ddpmReverseCoeffA αBar_prev αBar_t β_t)
          (ddpmReverseCoeffB α_t αBar_prev αBar_t)
          (Real.sqrt (ddpmReverseVar α_t αBar_prev αBar_t)) x0 =
      (ddpmForwardMarginalMeasure αBar_prev x0 ⊗ₘ ddpmForwardStepKernel β_t).map Prod.swap := by
  have hα_pos : 0 < α_t := by linarith
  have h1β_nonneg : 0 ≤ 1 - β_t := by linarith
  have h1αPrev_nonneg : 0 ≤ 1 - αBar_prev := sub_nonneg.mpr hαPrev₁
  have hαBar_lt : αBar_t < 1 := by
    rw [hαBar]; exact (mul_le_of_le_one_right hα_pos.le hαPrev₁).trans_lt (by linarith)
  have h1αBar_pos : 0 < 1 - αBar_t := sub_pos.mpr hαBar_lt
  let m := Real.sqrt αBar_prev • x0
  let P : Matrix ι ι ℝ := (1 - αBar_prev) • (1 : Matrix ι ι ℝ)
  let F : Matrix ι ι ℝ := Real.sqrt (1 - β_t) • (1 : Matrix ι ι ℝ)
  let Q : Matrix ι ι ℝ := β_t • (1 : Matrix ι ι ℝ)
  have hκ : ∀ x_prev : EuclideanSpace ℝ ι, ddpmForwardStepKernel β_t x_prev =
      multivariateGaussian (F.toEuclideanLin x_prev + 0) Q := fun x ↦ by
    rw [ddpmForwardStepKernel_apply, ddpmForwardStepMeasure_def, toEuclideanLin_smul_one, add_zero]
  have hswap := compProd_affineGaussian_eq_map_swap m (posSemidef_smul_one h1αPrev_nonneg)
    F 0 (posSemidef_smul_one hβ₀.le) (ddpmForwardStepKernel β_t) hκ
  have hm_out : F.toEuclideanLin m + 0 = Real.sqrt αBar_t • x0 := by
    rw [toEuclideanLin_smul_one, add_zero, show m = Real.sqrt αBar_prev • x0 from rfl,
      smul_smul, ← Real.sqrt_mul h1β_nonneg, ← hα, ← hαBar]
  have hS_out : F * P * Fᵀ + Q = (1 - αBar_t) • (1 : Matrix ι ι ℝ) := by
    simp only [F, P, Q, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul, ← add_smul]
    congr 1
    have hsq : Real.sqrt (1 - β_t) * Real.sqrt (1 - β_t) = 1 - β_t :=
      Real.mul_self_sqrt h1β_nonneg
    linear_combination (1 - αBar_prev) * hsq + hαBar + αBar_prev * hα
  have hblocks := affineBlockCov_eq_fromBlocks P F Q
  have hS₂₂_eq : (affineBlockCov P F Q).submatrix Sum.inr Sum.inr =
      (1 - αBar_t) • (1 : Matrix ι ι ℝ) := by rw [hblocks]; exact hS_out
  have hS₂₂_pos : ((affineBlockCov P F Q).submatrix Sum.inr Sum.inr).PosDef := by
    rw [hS₂₂_eq]; exact posDef_smul_one h1αBar_pos
  have hS₁₁_eq : (affineBlockCov P F Q).submatrix Sum.inl Sum.inl = P := by rw [hblocks]; rfl
  have hS₁₂_eq : (affineBlockCov P F Q).submatrix Sum.inl Sum.inr =
      ((1 - αBar_prev) * Real.sqrt α_t) • (1 : Matrix ι ι ℝ) := by
    rw [hblocks]; change P * Fᵀ = _; simp [P, F, ← hα, smul_smul, mul_comm]
  have hS₂₁_eq : (affineBlockCov P F Q).submatrix Sum.inr Sum.inl =
      (Real.sqrt α_t * (1 - αBar_prev)) • (1 : Matrix ι ι ℝ) := by
    rw [hblocks]; change F * P = _; simp [P, F, ← hα, smul_smul, mul_comm]
  have hsq : Real.sqrt α_t ^ 2 = α_t := Real.sq_sqrt hα_pos.le
  have hne' : 1 - α_t * αBar_prev ≠ 0 := by rw [← hαBar]; exact h1αBar_pos.ne'
  have hkern_eq : (affineBlockMean m F 0).gaussianCondKernel (affineBlockCov P F Q) =
      ddpmReverseTransitionKernel (ddpmReverseCoeffA αBar_prev αBar_t β_t)
        (ddpmReverseCoeffB α_t αBar_prev αBar_t)
        (Real.sqrt (ddpmReverseVar α_t αBar_prev αBar_t)) x0 := by
    ext x_t s hs
    have hmean_eq : (affineBlockMean m F 0).gaussianCondMean (affineBlockCov P F Q) x_t =
        ddpmReverseMean (ddpmReverseCoeffA αBar_prev αBar_t β_t)
          (ddpmReverseCoeffB α_t αBar_prev αBar_t) x_t x0 := by
      rw [EuclideanSpace.gaussianCondMean_of_posDef _ hS₂₂_pos, sumEquivProd_affineBlockMean,
        hm_out, hS₁₂_eq, hS₂₂_eq, inv_smul_one h1αBar_pos.ne']
      simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul]; rw [toEuclideanLin_smul_one]; ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        ddpmReverseMean_apply, ddpmReverseCoeffA_def, ddpmReverseCoeffB_def]
      have hαBar_sqrt : Real.sqrt αBar_t = Real.sqrt α_t * Real.sqrt αBar_prev := by
        rw [hαBar, Real.sqrt_mul' α_t hαPrev₀]
      have h1α_eq : 1 - α_t = β_t := by linarith
      change Real.sqrt αBar_prev * x0 i +
          (1 - αBar_t)⁻¹ * ((1 - αBar_prev) * Real.sqrt α_t) *
            (x_t i - Real.sqrt αBar_t * x0 i) =
        Real.sqrt αBar_prev * β_t / (1 - αBar_t) * x0 i +
          Real.sqrt α_t * (1 - αBar_prev) / (1 - αBar_t) * x_t i
      rw [hαBar_sqrt, hαBar, ← h1α_eq]; field_simp [hne']
      linear_combination -(1 - αBar_prev) * Real.sqrt αBar_prev * x0 i * hsq
    have hcov_eq : (affineBlockCov P F Q).gaussianCondCov =
        ((Real.sqrt (ddpmReverseVar α_t αBar_prev αBar_t)) ^ 2) • (1 : Matrix ι ι ℝ) := by
      have hvar_nonneg : 0 ≤ ddpmReverseVar α_t αBar_prev αBar_t := by
        rw [ddpmReverseVar_def]
        exact div_nonneg (mul_nonneg (by linarith) h1αPrev_nonneg) h1αBar_pos.le
      rw [Real.sq_sqrt hvar_nonneg, Matrix.gaussianCondCov_of_posDef hS₂₂_pos,
        hS₁₁_eq, hS₁₂_eq, hS₂₂_eq, hS₂₁_eq, inv_smul_one h1αBar_pos.ne']
      simp only [P, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sub_smul]; congr 1
      rw [ddpmReverseVar_def]
      change 1 - αBar_prev -
          Real.sqrt α_t * (1 - αBar_prev) *
            ((1 - αBar_t)⁻¹ * ((1 - αBar_prev) * Real.sqrt α_t)) =
        (1 - α_t) * (1 - αBar_prev) / (1 - αBar_t)
      rw [hαBar]; apply mul_right_cancel₀ hne'; rw [div_mul_cancel₀ _ hne']
      calc
        (1 - αBar_prev - Real.sqrt α_t * (1 - αBar_prev) *
            ((1 - α_t * αBar_prev)⁻¹ * ((1 - αBar_prev) * Real.sqrt α_t))) * (1 - α_t * αBar_prev)
          = (1 - αBar_prev) * (1 - α_t * αBar_prev) -
              (1 - αBar_prev) ^ 2 * Real.sqrt α_t ^ 2 *
                ((1 - α_t * αBar_prev)⁻¹ * (1 - α_t * αBar_prev)) := by ring
        _ = (1 - αBar_prev) * (1 - α_t * αBar_prev) - (1 - αBar_prev) ^ 2 * α_t * 1 := by
            rw [hsq, inv_mul_cancel₀ hne']
        _ = (1 - α_t) * (1 - αBar_prev) := by ring
    rw [EuclideanSpace.gaussianCondKernel_apply, ddpmReverseTransitionKernel_apply,
      ddpmReverseMeasure_def, hmean_eq, hcov_eq]
  rw [ddpmForwardMarginalMeasure_def, ddpmForwardMarginalMeasure_def]
  change multivariateGaussian (Real.sqrt αBar_t • x0) ((1 - αBar_t) • 1) ⊗ₘ _ =
    Measure.map Prod.swap (multivariateGaussian m P ⊗ₘ ddpmForwardStepKernel β_t)
  rw [← hm_out, ← hS_out, ← hkern_eq, hswap]

/-- Exact Bayesian posterior disintegration of the single-step DDPM forward transition:
for $0 < \beta_t < 1$ and $0 \le \bar{\alpha}_{t-1} \le 1$ with $\alpha_t = 1 - \beta_t$ and
$\bar{\alpha}_t = \alpha_t \bar{\alpha}_{t-1}$, the Bayesian posterior of
`ddpmForwardStepKernel β_t` with respect to `ddpmForwardMarginalMeasure αBar_prev x0` agrees
`ddpmForwardMarginalMeasure αBar_t x0`-almost everywhere with `ddpmReverseTransitionKernel`. -/
theorem ddpmReverseKernel_ae_eq_posterior {α_t αBar_prev αBar_t β_t : ℝ}
    (hα : α_t = 1 - β_t) (hαBar : αBar_t = α_t * αBar_prev)
    (hβ₀ : 0 < β_t) (hβ₁ : β_t < 1) (hαPrev₀ : 0 ≤ αBar_prev) (hαPrev₁ : αBar_prev ≤ 1)
    (x0 : EuclideanSpace ℝ ι) :
    ddpmReverseTransitionKernel
        (ddpmReverseCoeffA αBar_prev αBar_t β_t)
        (ddpmReverseCoeffB α_t αBar_prev αBar_t)
        (Real.sqrt (ddpmReverseVar α_t αBar_prev αBar_t)) x0 =ᵐ[
      ddpmForwardMarginalMeasure αBar_t x0]
      (ddpmForwardStepKernel β_t)†(ddpmForwardMarginalMeasure αBar_prev x0) := by
  have hmarg := ddpmForwardStepKernel_comp_marginalMeasure hα hαBar hβ₀.le hβ₁.le
    hαPrev₀ hαPrev₁ x0
  rw [← hmarg]; refine ProbabilityTheory.ae_eq_posterior_of_compProd_eq ?_; rw [hmarg]
  exact compProd_ddpmReverseTransitionKernel_eq_map_swap hα hαBar hβ₀ hβ₁ hαPrev₀ hαPrev₁ x0

end DDPMForwardReverse

end Papers.arxiv_2512_20108
