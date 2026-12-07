module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Lang, Tomas Sauer, "Feature-Adaptive
   Interactive Thresholding of Large 3D Volumes", arXiv:2210.06961 (v1),
   https://arxiv.org/abs/2210.06961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06961.Spectral
public import PaperLib.Analysis.AbstractConvexity.Envelope
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Statistics.HighDimensional.ElasticNet

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The FAITH Constrained Elastic-Net Optimization Problem

Formalizes Section 3 (, lines 356–483) of Lang and Sauer,
*Feature-Adaptive Interactive Thresholding of Large 3D Volumes* (`arXiv:2210.06961v1`), using
`Papers.arxiv_2210_06961.Spectral` (`matVecMul`, `matVecCLM`, `maxEigenvalueGram`,
`smoothLipschitz`) for the constrained elastic-net problem, gradient
`∇f`, Lipschitz gradient continuity, strong convexity, properness,
epigraph convexity, lower semicontinuity of `f`, `g`, `ι_𝒞`, and `g + ι_𝒞`, link to
`Real.elasticNetPenalty`, and existence and uniqueness of the minimizer `β* ∈ 𝒞`.

## Main declarations

* `constraintMatrix`, `constraintMatrix_apply`, `constraintBound`, `constraintBound_apply`,
  `constraintPolytope`, `constraintPolytope_def`, `mem_constraintPolytope_iff`,
  `zero_mem_constraintPolytope`, `nonempty_constraintPolytope`, `convex_constraintPolytope`,
  `isClosed_constraintPolytope`: admissible constraint polytope `𝒞 = {x | C x ≤ b}`.
* `smoothObj`, `smoothGrad`, `hasFDerivAt_smoothObj`, `hasLipschitzGrad_smoothObj`,
  `strongConvexOn_smoothObj`, `convexOn_smoothObj`, `continuous_smoothObj`,
  `lowerSemicontinuous_smoothObj`, `isProper_smoothObj_ereal`, `convex_epigraph_smoothObj_ereal`,
  `lowerSemicontinuous_smoothObj_ereal`, `smoothObj_quadratic_lower_bound`: smooth term `f`.
* `l1Reg`, `polytopeIndicator`, `isProper_*`, `convex_epigraph_*`, `lowerSemicontinuous_*`,
  `faithCompositeObj`, `faithCompositeObj_def`, `faithCompositeObj_eq_elasticNet`,
  `faithCompositeObj_eq_sum_elasticNetPenalty`, `faithExtendedObj`, `faithExtendedObj_def`,
  `faithExtendedObj_of_{mem,notMem}`, `isProper_faithExtendedObj`,
  `convex_epigraph_faithExtendedObj`, `lowerSemicontinuous_faithExtendedObj`: nonsmooth regularizer
  `g`, indicator `ι_𝒞`, and Equation (3).
* `existsUnique_minimizer_faithProblem`, `faithMinimizer`, `faithMinimizer_mem_polytope`,
  `faithMinimizer_isMinOn`, `faithMinimizer_unique`, `faithMinimizer_isMinOn_extendedObj`,
  `existsUnique_minimizer_faithExtendedObj`: existence and uniqueness of `β* ∈ 𝒞`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2210_06961

/-! ### Admissible Local-Threshold Constraint Polytope -/

/-- Block constraint matrix `C = [-FF; FF]` of size `2M × d`. -/
def constraintMatrix {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ) :
    Matrix (Fin M ⊕ Fin M) (Fin d) ℝ :=
  Matrix.of fun r i => match r with | Sum.inl j => -FF j i | Sum.inr j => FF j i
/-- Coordinate formula for `constraintMatrix FF`. -/
@[simp] theorem constraintMatrix_apply {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (r : Fin M ⊕ Fin M) (i : Fin d) :
    constraintMatrix FF r i = match r with | Sum.inl j => -FF j i | Sum.inr j => FF j i := rfl
/-- Right-hand side vector `b = [θ_g · 1; (W - θ_g) · 1]` of size `2M`. -/
noncomputable def constraintBound {M : ℕ} (θ_g W : ℝ) : EuclideanSpace ℝ (Fin M ⊕ Fin M) :=
  WithLp.toLp 2 fun r => match r with | Sum.inl _ => θ_g | Sum.inr _ => W - θ_g
/-- Coordinate formula for `constraintBound θ_g W`. -/
@[simp] theorem constraintBound_apply {M : ℕ} (θ_g W : ℝ) (r : Fin M ⊕ Fin M) :
    constraintBound θ_g W r = match r with | Sum.inl _ => θ_g | Sum.inr _ => W - θ_g := rfl
/-- Closed convex polytope `𝒞 = {x ∈ ℝ^d | C x ≤ b}` of weights producing valid local
thresholds in `[0, W]` across all `M` training seed environments. -/
def constraintPolytope {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ) (θ_g W : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ r : Fin M ⊕ Fin M, matVecMul (constraintMatrix FF) x r ≤ constraintBound θ_g W r}
/-- Defining set comprehension for `constraintPolytope`. -/
theorem constraintPolytope_def {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ) (θ_g W : ℝ) :
    constraintPolytope FF θ_g W =
      {x | ∀ r : Fin M ⊕ Fin M,
        matVecMul (constraintMatrix FF) x r ≤ constraintBound θ_g W r} := rfl
/-- Membership in `constraintPolytope FF θ_g W` is equivalent to `0 ≤ θ_g + (FF x)_j ≤ W`
for every training seed `j : Fin M`. -/
theorem mem_constraintPolytope_iff {M d : ℕ} {FF : Matrix (Fin M) (Fin d) ℝ}
    {θ_g W : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ constraintPolytope FF θ_g W ↔
      ∀ j : Fin M, 0 ≤ θ_g + matVecMul FF x j ∧ θ_g + matVecMul FF x j ≤ W := by
  simp only [constraintPolytope, Set.mem_ofPred_eq, Sum.forall, matVecMul_apply,
    constraintMatrix_apply, constraintBound_apply, neg_mul, Finset.sum_neg_distrib]
  exact ⟨fun h j => ⟨by linarith [h.1 j], by linarith [h.2 j]⟩,
    fun h => ⟨fun j => by linarith [(h j).1], fun j => by linarith [(h j).2]⟩⟩
/-- When `0 ≤ θ_g ≤ W`, the zero weight vector `0` is always feasible (`0 ∈ 𝒞`). -/
theorem zero_mem_constraintPolytope {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    {θ_g W : ℝ} (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ constraintPolytope FF θ_g W := by
  rw [mem_constraintPolytope_iff]; intro j; simp [hθ, hW]
/-- When `0 ≤ θ_g ≤ W`, the constraint polytope `𝒞` is nonempty. -/
theorem nonempty_constraintPolytope {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    {θ_g W : ℝ} (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) : (constraintPolytope FF θ_g W).Nonempty :=
  ⟨0, zero_mem_constraintPolytope FF hθ hW⟩
/-- The constraint polytope `𝒞` is convex. -/
theorem convex_constraintPolytope {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ) (θ_g W : ℝ) :
    Convex ℝ (constraintPolytope FF θ_g W) := by
  intro x hx y hy a b ha hb hab r
  rw [matVecMul_add, matVecMul_smul, matVecMul_smul, PiLp.add_apply, PiLp.smul_apply,
    PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (hx r) ha; have h2 := mul_le_mul_of_nonneg_left (hy r) hb
  have h3 : a * constraintBound θ_g W r + b * constraintBound θ_g W r =
    constraintBound θ_g W r := by linear_combination (constraintBound θ_g W r) * hab
  linarith

/-- The constraint polytope `𝒞` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_constraintPolytope {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ) (θ_g W : ℝ) :
    IsClosed (constraintPolytope FF θ_g W) := by
  rw [show constraintPolytope FF θ_g W = ⋂ r : Fin M ⊕ Fin M,
      {x | matVecMul (constraintMatrix FF) x r ≤ constraintBound θ_g W r} by
    ext x; simp [constraintPolytope]]
  exact isClosed_iInter fun r => isClosed_le
    ((EuclideanSpace.proj r).continuous.comp (matVecCLM (constraintMatrix FF)).continuous)
    continuous_const

/-! ### Smooth Objective, Gradient, Strong Convexity, and Regularity -/

/-- Differentiable quadratic data-fidelity and `ℓ^2`-regularization term
`f(x) = (1/2) ‖FF x - Θ‖_2^2 + (λ(1 - μ)/2) ‖x‖_2^2`. -/
noncomputable def smoothObj {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ‖matVecMul FF x - Θ‖ ^ 2 + (lam * (1 - mu) / 2) * ‖x‖ ^ 2
/-- Defining formula for `smoothObj`. -/
theorem smoothObj_def {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    smoothObj FF Θ lam mu x =
      (1 / 2 : ℝ) * ‖matVecMul FF x - Θ‖ ^ 2 + (lam * (1 - mu) / 2) * ‖x‖ ^ 2 := rfl

/-- Gradient `∇f(x) = FFᵀ (FF x - Θ) + λ(1 - μ) x`. -/
noncomputable def smoothGrad {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  matVecMul FFᵀ (matVecMul FF x - Θ) + (lam * (1 - mu)) • x
/-- Defining formula for `smoothGrad`. -/
theorem smoothGrad_def {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    smoothGrad FF Θ lam mu x = matVecMul FFᵀ (matVecMul FF x - Θ) + (lam * (1 - mu)) • x := rfl

/-- Fréchet derivative of squared Euclidean norm `‖u‖ ^ 2` at `u₀` is `innerSL ℝ ((2 : ℝ) • u₀)`. -/
private theorem hasFDerivAt_euclidean_norm_sq {ι : Type*} [Fintype ι] (u₀ : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun u : EuclideanSpace ℝ ι => ‖u‖ ^ 2) (innerSL ℝ ((2 : ℝ) • u₀)) u₀ := by
  have hinner := (hasFDerivAt_id u₀).inner ℝ (hasFDerivAt_id u₀)
  have heq : (fun t : EuclideanSpace ℝ ι => ⟪id t, id t⟫) =
      (fun u : EuclideanSpace ℝ ι => ‖u‖ ^ 2) := funext fun u => real_inner_self_eq_norm_sq u
  rw [heq] at hinner; convert hinner using 1; ext v
  simp only [innerSL_apply_apply, inner_smul_left, conj_trivial, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq,
    fderivInnerCLM_apply]
  rw [real_inner_comm]; ring

/-- Fréchet differentiability of `smoothObj` with Riesz gradient `smoothGrad`. -/
theorem hasFDerivAt_smoothObj {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (smoothObj FF Θ lam mu) (innerSL ℝ (smoothGrad FF Θ lam mu x)) x := by
  have hsum : HasFDerivAt (smoothObj FF Θ lam mu)
      (((1 / 2 : ℝ) • ((innerSL ℝ ((2 : ℝ) • (matVecMul FF x - Θ))).comp (matVecCLM FF))) +
        ((lam * (1 - mu) / 2) • innerSL ℝ ((2 : ℝ) • x))) x :=
    (((hasFDerivAt_euclidean_norm_sq (matVecMul FF x - Θ)).comp x
      ((matVecCLM FF).hasFDerivAt.sub_const Θ)).const_mul (1 / 2 : ℝ)).add
      ((hasFDerivAt_euclidean_norm_sq x).const_mul (lam * (1 - mu) / 2))
  convert hsum using 1; ext v
  simp only [FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.add_apply,
    Pi.smul_apply, Function.comp_apply, innerSL_apply_apply, matVecCLM_apply, smul_eq_mul,
    smoothGrad_def, inner_add_left, inner_smul_left, conj_trivial]
  rw [inner_matVecMul FFᵀ (matVecMul FF x - Θ) v, Matrix.transpose_transpose]; ring

/-- Global Lipschitz continuity of `∇f` with modulus `L = EigMax(FFᵀ FF) + λ(1 - μ)`. -/
theorem hasLipschitzGrad_smoothObj {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu : ℝ} (hlam : 0 < lam) (hmu : mu ≤ 1) :
    TauCeti.HasLipschitzGrad (smoothLipschitz FF lam mu)
      (smoothObj FF Θ lam mu) (smoothGrad FF Θ lam mu) := by
  have hσ : 0 ≤ lam * (1 - mu) := mul_nonneg hlam.le (sub_nonneg.mpr hmu)
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by rw [smoothLipschitz_def]; linarith [maxEigenvalueGram_nonneg FF],
    hasFDerivAt_smoothObj FF Θ lam mu, fun x y => ?_⟩
  have hdiff : smoothGrad FF Θ lam mu x - smoothGrad FF Θ lam mu y =
      matVecMul (FFᵀ * FF) (x - y) + (lam * (1 - mu)) • (x - y) := by
    simp only [smoothGrad_def]
    rw [matVecMul_mul, matVecMul_sub, matVecMul_sub, matVecMul_sub, matVecMul_sub, smul_sub]; abel
  rw [hdiff]
  calc ‖matVecMul (FFᵀ * FF) (x - y) + (lam * (1 - mu)) • (x - y)‖
      ≤ ‖matVecMul (FFᵀ * FF) (x - y)‖ + ‖(lam * (1 - mu)) • (x - y)‖ := norm_add_le _ _
    _ ≤ maxEigenvalueGram FF * ‖x - y‖ + |lam * (1 - mu)| * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs]; exact add_le_add_left (norm_matVecMul_gram_le FF (x - y)) _
    _ = smoothLipschitz FF lam mu * ‖x - y‖ := by
      rw [abs_of_nonneg hσ, smoothLipschitz_def]; ring

/-- Euclidean parallelogram identity along affine combinations `a + b = 1`. -/
private theorem euclidean_affine_norm_sq {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℝ ι) {a b : ℝ} (hab : a + b = 1) :
    ‖a • u + b • v‖ ^ 2 + a * b * ‖u - v‖ ^ 2 = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
  simp only [norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    inner_smul_left, inner_smul_right, conj_trivial, mul_pow, sq_abs]
  linear_combination (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) * hab

/-- Affine linearity of `x ↦ FF x - Θ` for `a + b = 1`. -/
private theorem matVecMul_sub_affine {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (x y : EuclideanSpace ℝ (Fin d))
    {a b : ℝ} (hab : a + b = 1) :
    matVecMul FF (a • x + b • y) - Θ =
      a • (matVecMul FF x - Θ) + b • (matVecMul FF y - Θ) := by
  rw [matVecMul_add, matVecMul_smul, matVecMul_smul]
  calc a • matVecMul FF x + b • matVecMul FF y - Θ
      = a • matVecMul FF x + b • matVecMul FF y - (a + b) • Θ := by rw [hab, one_smul]
    _ = a • (matVecMul FF x - Θ) + b • (matVecMul FF y - Θ) := by
      rw [add_smul, smul_sub, smul_sub]; abel

/-- Strong convexity of `smoothObj` for any `0 ≤ λ` and `μ ≤ 1`. -/
private theorem strongConvexOn_smoothObj_of_nonneg {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : mu ≤ 1) :
    StrongConvexOn Set.univ (lam * (1 - mu)) (smoothObj FF Θ lam mu) := by
  have hσ_nonneg : 0 ≤ lam * (1 - mu) / 2 :=
    div_nonneg (mul_nonneg hlam (sub_nonneg.mpr hmu)) (by norm_num)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h1 := euclidean_affine_norm_sq (matVecMul FF x - Θ) (matVecMul FF y - Θ) hab
  have h2 := euclidean_affine_norm_sq x y hab
  have hdrop : 0 ≤ (1 / 2 : ℝ) * (a * b * ‖(matVecMul FF x - Θ) - (matVecMul FF y - Θ)‖ ^ 2) :=
    by positivity
  simp only [smoothObj_def, smul_eq_mul]; rw [matVecMul_sub_affine FF Θ x y hab]; nlinarith

/-- `smoothObj` is `σ`-strongly convex on `ℝ^d` with modulus `σ = λ(1 - μ)`. -/
theorem strongConvexOn_smoothObj {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu : ℝ} (hlam : 0 < lam) (hmu : mu ≤ 1) :
    StrongConvexOn Set.univ (lam * (1 - mu)) (smoothObj FF Θ lam mu) :=
  strongConvexOn_smoothObj_of_nonneg FF Θ hlam.le hmu

/-- `smoothObj` is convex on `ℝ^d` whenever `0 ≤ λ` and `μ ≤ 1`. -/
theorem convexOn_smoothObj {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : mu ≤ 1) :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) (smoothObj FF Θ lam mu) := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab => ?_⟩
  have hs := (strongConvexOn_smoothObj_of_nonneg FF Θ hlam hmu).2 hx hy ha hb hab
  have hdrop : 0 ≤ (lam * (1 - mu)) / 2 * (a * b * ‖x - y‖ ^ 2) :=
    mul_nonneg (div_nonneg (mul_nonneg hlam (sub_nonneg.mpr hmu)) (by norm_num))
      (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
  simp only [smul_eq_mul] at hs ⊢; linarith

/-- `smoothObj` is continuous on `ℝ^d`. -/
theorem continuous_smoothObj {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (lam mu : ℝ) : Continuous (smoothObj FF Θ lam mu) := by
  change Continuous fun x =>
    (1 / 2 : ℝ) * ‖matVecCLM FF x - Θ‖ ^ 2 + (lam * (1 - mu) / 2) * ‖x‖ ^ 2
  fun_prop
/-- `smoothObj` is lower semicontinuous on `ℝ^d`. -/
theorem lowerSemicontinuous_smoothObj {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (lam mu : ℝ) : LowerSemicontinuous (smoothObj FF Θ lam mu) :=
  (continuous_smoothObj FF Θ lam mu).lowerSemicontinuous

/-- Epigraph convexity of `x ↦ (g x : EReal)` for a convex real function `g` on `ℝ^d`. -/
private theorem convex_epigraph_coe {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ConvexOn ℝ Set.univ g) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | ((g p.1 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
  have heq : {p : EuclideanSpace ℝ (Fin d) × ℝ | ((g p.1 : ℝ) : EReal) ≤ (p.2 : EReal)} =
      {p : EuclideanSpace ℝ (Fin d) × ℝ | p.1 ∈ Set.univ ∧ g p.1 ≤ p.2} := by ext p; simp
  rw [heq]; exact hg.convex_epigraph
/-- Lower semicontinuity of `x ↦ (g x : EReal)` for a continuous real function `g` on `ℝ^d`. -/
private theorem lowerSemicontinuous_coe {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Continuous g) :
    LowerSemicontinuous (fun y : EuclideanSpace ℝ (Fin d) => ((g y : ℝ) : EReal)) :=
  (continuous_coe_real_ereal.comp hg).lowerSemicontinuous

/-- The extended-real smooth objective `x ↦ (smoothObj FF Θ lam mu x : EReal)` is proper. -/
theorem isProper_smoothObj_ereal {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (lam mu : ℝ) :
    TauCeti.IsProper
      (fun y : EuclideanSpace ℝ (Fin d) => ((smoothObj FF Θ lam mu y : ℝ) : EReal)) :=
  TauCeti.isProper_coe _
/-- The epigraph of `x ↦ (smoothObj FF Θ lam mu x : EReal)` is convex whenever `0 ≤ λ` and
`μ ≤ 1`. -/
theorem convex_epigraph_smoothObj_ereal {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : mu ≤ 1) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ |
      ((smoothObj FF Θ lam mu p.1 : ℝ) : EReal) ≤ (p.2 : EReal)} :=
  convex_epigraph_coe (convexOn_smoothObj FF Θ hlam hmu)
/-- The extended-real smooth objective `x ↦ (smoothObj FF Θ lam mu x : EReal)` is lower
semicontinuous. -/
theorem lowerSemicontinuous_smoothObj_ereal {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (lam mu : ℝ) :
    LowerSemicontinuous
      (fun y : EuclideanSpace ℝ (Fin d) => ((smoothObj FF Θ lam mu y : ℝ) : EReal)) :=
  lowerSemicontinuous_coe (continuous_smoothObj FF Θ lam mu)
/-- Strong-convexity tangent lower bound for `smoothObj`. -/
theorem smoothObj_quadratic_lower_bound {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu : ℝ} (hlam : 0 < lam) (hmu : mu ≤ 1)
    (x z : EuclideanSpace ℝ (Fin d)) :
    smoothObj FF Θ lam mu x + ⟪smoothGrad FF Θ lam mu x, z - x⟫ +
      (lam * (1 - mu)) / 2 * ‖z - x‖ ^ 2 ≤ smoothObj FF Θ lam mu z :=
  (strongConvexOn_smoothObj FF Θ hlam hmu).add_inner_add_half_le_of_hasFDerivAt
    (hasFDerivAt_smoothObj FF Θ lam mu x) z

/-! ### Composite Objective and Existence/Uniqueness of Global Minimizer -/

/-- Nonsmooth `ℓ^1` regularization term `g(x) = λ μ ‖x‖_1`. -/
noncomputable def l1Reg {d : ℕ} (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (lam * mu) * ∑ i : Fin d, |x i|
/-- Defining formula for `l1Reg`. -/
theorem l1Reg_def {d : ℕ} (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    l1Reg lam mu x = (lam * mu) * ∑ i : Fin d, |x i| := rfl
/-- `l1Reg lam mu` is nonnegative whenever `0 ≤ lam` and `0 ≤ mu`. -/
theorem l1Reg_nonneg {d : ℕ} {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ l1Reg lam mu x :=
  mul_nonneg (mul_nonneg hlam hmu) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
/-- `l1Reg lam mu` is convex on `ℝ^d` whenever `0 ≤ lam` and `0 ≤ mu`. -/
theorem convexOn_l1Reg {d : ℕ} {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) (l1Reg lam mu) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  simp only [l1Reg_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hsum : ∑ i : Fin d, |a * x i + b * y i| ≤
      a * (∑ i : Fin d, |x i|) + b * (∑ i : Fin d, |y i|) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  nlinarith [mul_nonneg hlam hmu]
/-- Continuity of `l1Reg lam mu` on `ℝ^d`. -/
private theorem continuous_l1Reg {d : ℕ} (lam mu : ℝ) : Continuous (l1Reg (d := d) lam mu) := by
  unfold l1Reg; fun_prop
/-- The extended-real `ℓ^1` regularizer `x ↦ (l1Reg lam mu x : EReal)` is proper. -/
theorem isProper_l1Reg_ereal {d : ℕ} (lam mu : ℝ) :
    TauCeti.IsProper (fun y : EuclideanSpace ℝ (Fin d) => ((l1Reg lam mu y : ℝ) : EReal)) :=
  TauCeti.isProper_coe _
/-- The epigraph of `x ↦ (l1Reg lam mu x : EReal)` is convex whenever `0 ≤ λ` and `0 ≤ μ`. -/
theorem convex_epigraph_l1Reg_ereal {d : ℕ} {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ |
      ((l1Reg lam mu p.1 : ℝ) : EReal) ≤ (p.2 : EReal)} :=
  convex_epigraph_coe (convexOn_l1Reg hlam hmu)
/-- The extended-real `ℓ^1` regularizer `x ↦ (l1Reg lam mu x : EReal)` is lower
semicontinuous. -/
theorem lowerSemicontinuous_l1Reg_ereal {d : ℕ} (lam mu : ℝ) :
    LowerSemicontinuous
      (fun y : EuclideanSpace ℝ (Fin d) => ((l1Reg lam mu y : ℝ) : EReal)) :=
  lowerSemicontinuous_coe (continuous_l1Reg lam mu)

/-- Indicator function `ι_𝒞 : ℝ^d → EReal` taking `0` on `𝒞` and `⊤` outside `𝒞`. -/
noncomputable def polytopeIndicator {d : ℕ} (𝒞 : Set (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) → EReal :=
  Convex.erealIndicator 𝒞
/-- Defining formula for `polytopeIndicator`. -/
theorem polytopeIndicator_def {d : ℕ} (𝒞 : Set (EuclideanSpace ℝ (Fin d))) :
    polytopeIndicator 𝒞 = Convex.erealIndicator 𝒞 := rfl
/-- Value of `polytopeIndicator 𝒞` on a point inside `𝒞`. -/
@[simp] theorem polytopeIndicator_of_mem {d : ℕ} {𝒞 : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ 𝒞) : polytopeIndicator 𝒞 x = 0 :=
  Convex.erealIndicator_of_mem hx
/-- Value of `polytopeIndicator 𝒞` on a point outside `𝒞`. -/
@[simp] theorem polytopeIndicator_of_notMem {d : ℕ} {𝒞 : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ 𝒞) : polytopeIndicator 𝒞 x = ⊤ :=
  Convex.erealIndicator_of_notMem hx
/-- `polytopeIndicator 𝒞` never takes the value `⊥`. -/
@[simp] theorem polytopeIndicator_ne_bot {d : ℕ} (𝒞 : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : polytopeIndicator 𝒞 x ≠ ⊥ := by
  by_cases hx : x ∈ 𝒞 <;> simp [hx]
/-- `polytopeIndicator 𝒞 x = ⊤` if and only if `x ∉ 𝒞`. -/
@[simp] theorem polytopeIndicator_eq_top_iff {d : ℕ} {𝒞 : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} : polytopeIndicator 𝒞 x = ⊤ ↔ x ∉ 𝒞 :=
  Convex.erealIndicator_eq_top_iff

/-- Sublevel characterization of `((g : EReal) + polytopeIndicator 𝒞)` at finite real heights. -/
private theorem coe_add_polytopeIndicator_le_coe_iff {d : ℕ}
    {𝒞 : Set (EuclideanSpace ℝ (Fin d))} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    ((g x : ℝ) : EReal) + polytopeIndicator 𝒞 x ≤ (r : EReal) ↔ x ∈ 𝒞 ∧ g x ≤ r := by
  by_cases hx : x ∈ 𝒞 <;> simp [hx, (EReal.coe_lt_top r).not_ge]

/-- Properness of `(g : EReal) + polytopeIndicator 𝒞` when `𝒞` is nonempty. -/
private theorem isProper_coe_add_polytopeIndicator {d : ℕ}
    {𝒞 : Set (EuclideanSpace ℝ (Fin d))} (h𝒞 : 𝒞.Nonempty)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    TauCeti.IsProper (fun y => ((g y : ℝ) : EReal) + polytopeIndicator 𝒞 y) := by
  rw [TauCeti.isProper_iff]; obtain ⟨x₀, hx₀⟩ := h𝒞
  exact ⟨fun y => by by_cases hy : y ∈ 𝒞 <;> simp [hy], x₀, by simp [hx₀]⟩

/-- Epigraph convexity of `(g : EReal) + polytopeIndicator 𝒞` for convex `𝒞` and convex `g`. -/
private theorem convex_epigraph_coe_add_polytopeIndicator {d : ℕ}
    {𝒞 : Set (EuclideanSpace ℝ (Fin d))} (h𝒞 : Convex ℝ 𝒞)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ |
      ((g p.1 : ℝ) : EReal) + polytopeIndicator 𝒞 p.1 ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, coe_add_polytopeIndicator_le_coe_iff] at hp₁ hp₂ ⊢
  refine ⟨h𝒞 hp₁.1 hp₂.1 ha hb hab, ?_⟩
  have hc := hg.2 (Set.mem_univ p₁.1) (Set.mem_univ p₂.1) ha hb hab
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hc ⊢
  linarith [mul_le_mul_of_nonneg_left hp₁.2 ha, mul_le_mul_of_nonneg_left hp₂.2 hb]

/-- Lower semicontinuity of `(g : EReal) + polytopeIndicator 𝒞` for closed `𝒞` and continuous
`g`. -/
private theorem lowerSemicontinuous_coe_add_polytopeIndicator {d : ℕ}
    {𝒞 : Set (EuclideanSpace ℝ (Fin d))} (h𝒞 : IsClosed 𝒞)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    LowerSemicontinuous (fun y => ((g y : ℝ) : EReal) + polytopeIndicator 𝒞 y) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c; induction c using EReal.rec with
  | bot =>
    convert isClosed_empty; ext y
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, le_bot_iff]
    by_cases hy : y ∈ 𝒞 <;> simp [hy]
  | coe r =>
    have h : (fun y => ((g y : ℝ) : EReal) + polytopeIndicator 𝒞 y) ⁻¹' Set.Iic (r : EReal) =
        𝒞 ∩ {y | g y ≤ r} := by ext y; simp [coe_add_polytopeIndicator_le_coe_iff]
    rw [h]; exact h𝒞.inter (isClosed_le hg continuous_const)
  | top => convert isClosed_univ; ext y; simp

/-- `polytopeIndicator 𝒞` is proper whenever `𝒞` is nonempty. -/
theorem isProper_polytopeIndicator {d : ℕ} {𝒞 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒞 : 𝒞.Nonempty) : TauCeti.IsProper (polytopeIndicator 𝒞) := by
  simpa using isProper_coe_add_polytopeIndicator h𝒞 (fun _ => 0)
/-- The epigraph of `polytopeIndicator 𝒞` is convex whenever `𝒞` is convex. -/
theorem convex_epigraph_polytopeIndicator {d : ℕ} {𝒞 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒞 : Convex ℝ 𝒞) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | polytopeIndicator 𝒞 p.1 ≤ (p.2 : EReal)} := by
  simpa using convex_epigraph_coe_add_polytopeIndicator h𝒞 (convexOn_const 0 convex_univ)
/-- `polytopeIndicator 𝒞` is lower semicontinuous whenever `𝒞` is closed. -/
theorem lowerSemicontinuous_polytopeIndicator {d : ℕ} {𝒞 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒞 : IsClosed 𝒞) : LowerSemicontinuous (polytopeIndicator 𝒞) := by
  simpa using
    lowerSemicontinuous_coe_add_polytopeIndicator h𝒞 (continuous_const (y := (0 : ℝ)))

/-- The sum `(l1Reg lam mu : EReal) + polytopeIndicator 𝒞` is proper whenever `𝒞` is nonempty. -/
theorem isProper_l1Reg_add_polytopeIndicator {d : ℕ} {𝒞 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒞 : 𝒞.Nonempty) (lam mu : ℝ) :
    TauCeti.IsProper (fun y => ((l1Reg lam mu y : ℝ) : EReal) + polytopeIndicator 𝒞 y) :=
  isProper_coe_add_polytopeIndicator h𝒞 (l1Reg lam mu)
/-- The epigraph of `(l1Reg lam mu : EReal) + polytopeIndicator 𝒞` is convex whenever `𝒞`
is convex, `0 ≤ λ`, and `0 ≤ μ`. -/
theorem convex_epigraph_l1Reg_add_polytopeIndicator {d : ℕ}
    {𝒞 : Set (EuclideanSpace ℝ (Fin d))} (h𝒞 : Convex ℝ 𝒞)
    {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ |
      ((l1Reg lam mu p.1 : ℝ) : EReal) + polytopeIndicator 𝒞 p.1 ≤ (p.2 : EReal)} :=
  convex_epigraph_coe_add_polytopeIndicator h𝒞 (convexOn_l1Reg hlam hmu)
/-- The sum `(l1Reg lam mu : EReal) + polytopeIndicator 𝒞` is lower semicontinuous
whenever `𝒞` is closed. -/
theorem lowerSemicontinuous_l1Reg_add_polytopeIndicator {d : ℕ}
    {𝒞 : Set (EuclideanSpace ℝ (Fin d))} (h𝒞 : IsClosed 𝒞) (lam mu : ℝ) :
    LowerSemicontinuous (fun y => ((l1Reg lam mu y : ℝ) : EReal) + polytopeIndicator 𝒞 y) :=
  lowerSemicontinuous_coe_add_polytopeIndicator h𝒞 (continuous_l1Reg lam mu)

/-- Real-valued composite objective `f(x) + g(x)` minimized over `𝒞` in Equation (3). -/
noncomputable def faithCompositeObj {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  smoothObj FF Θ lam mu x + l1Reg lam mu x
/-- Defining formula for `faithCompositeObj`. -/
theorem faithCompositeObj_def {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    faithCompositeObj FF Θ lam mu x = smoothObj FF Θ lam mu x + l1Reg lam mu x := rfl
/-- Closed-form elastic-net decomposition of `faithCompositeObj` matching Equation (3). -/
theorem faithCompositeObj_eq_elasticNet {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    faithCompositeObj FF Θ lam mu x =
      (1 / 2 : ℝ) * ‖matVecMul FF x - Θ‖ ^ 2 +
        lam * (((1 - mu) / 2) * ‖x‖ ^ 2 + mu * ∑ i : Fin d, |x i|) := by
  simp only [faithCompositeObj_def, smoothObj_def, l1Reg_def]; ring
/-- Coordinatewise `Real.elasticNetPenalty` decomposition of `faithCompositeObj`. -/
theorem faithCompositeObj_eq_sum_elasticNetPenalty {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    faithCompositeObj FF Θ lam mu x =
      (1 / 2 : ℝ) * ‖matVecMul FF x - Θ‖ ^ 2 +
        lam * ∑ i : Fin d, Real.elasticNetPenalty mu (x i) := by
  rw [faithCompositeObj_eq_elasticNet, EuclideanSpace.norm_sq_eq x]
  simp only [Real.elasticNetPenalty_def, Real.norm_eq_abs, sq_abs, Finset.sum_add_distrib,
    ← Finset.mul_sum]; ring

/-- Extended-real composite objective `f(x) + g(x) + ι_𝒞(x)`. -/
noncomputable def faithExtendedObj {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (lam mu θ_g W : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EReal :=
  TauCeti.erealCompositeObj (smoothObj FF Θ lam mu)
    (fun y => ((l1Reg lam mu y : ℝ) : EReal) +
      polytopeIndicator (constraintPolytope FF θ_g W) y) x
/-- Defining formula for `faithExtendedObj`. -/
theorem faithExtendedObj_def {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (lam mu θ_g W : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    faithExtendedObj FF Θ lam mu θ_g W x =
      TauCeti.erealCompositeObj (smoothObj FF Θ lam mu)
        (fun y => ((l1Reg lam mu y : ℝ) : EReal) +
          polytopeIndicator (constraintPolytope FF θ_g W) y) x := rfl
/-- Inside `constraintPolytope`, `faithExtendedObj` equals `(faithCompositeObj ... : EReal)`. -/
theorem faithExtendedObj_of_mem {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (lam mu θ_g W : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ constraintPolytope FF θ_g W) :
    faithExtendedObj FF Θ lam mu θ_g W x = (faithCompositeObj FF Θ lam mu x : EReal) := by
  simp [faithExtendedObj_def, TauCeti.erealCompositeObj_def, faithCompositeObj_def, hx]
/-- Outside `constraintPolytope`, `faithExtendedObj` takes the value `⊤`. -/
theorem faithExtendedObj_of_notMem {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (lam mu θ_g W : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ constraintPolytope FF θ_g W) :
    faithExtendedObj FF Θ lam mu θ_g W x = ⊤ := by
  simp [faithExtendedObj_def, TauCeti.erealCompositeObj_def, hx]

/-- Decomposition of `faithExtendedObj` as `(faithCompositeObj : EReal) + polytopeIndicator`. -/
private theorem faithExtendedObj_eq_add_indicator {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (lam mu θ_g W : ℝ) :
    faithExtendedObj FF Θ lam mu θ_g W = fun y =>
      ((faithCompositeObj FF Θ lam mu y : ℝ) : EReal) +
        polytopeIndicator (constraintPolytope FF θ_g W) y := by
  ext y
  by_cases hy : y ∈ constraintPolytope FF θ_g W
  · simp [faithExtendedObj_of_mem _ _ _ _ _ _ hy, hy]
  · simp [faithExtendedObj_of_notMem _ _ _ _ _ _ hy, hy]

/-- `faithExtendedObj` is proper whenever `0 ≤ θ_g ≤ W`. -/
theorem isProper_faithExtendedObj {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (lam mu : ℝ) {θ_g W : ℝ} (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) :
    TauCeti.IsProper (faithExtendedObj FF Θ lam mu θ_g W) := by
  rw [faithExtendedObj_eq_add_indicator]
  exact isProper_coe_add_polytopeIndicator (nonempty_constraintPolytope FF hθ hW)
    (faithCompositeObj FF Θ lam mu)

/-- The epigraph of `faithExtendedObj` is convex whenever `0 ≤ λ` and `0 ≤ μ ≤ 1`. -/
theorem convex_epigraph_faithExtendedObj {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu0 : 0 ≤ mu)
    (hmu1 : mu ≤ 1) (θ_g W : ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ |
      faithExtendedObj FF Θ lam mu θ_g W p.1 ≤ (p.2 : EReal)} := by
  rw [faithExtendedObj_eq_add_indicator]
  exact convex_epigraph_coe_add_polytopeIndicator (convex_constraintPolytope FF θ_g W)
    ((convexOn_smoothObj FF Θ hlam hmu1).add (convexOn_l1Reg hlam hmu0))

/-- `faithExtendedObj` is lower semicontinuous on `ℝ^d`. -/
theorem lowerSemicontinuous_faithExtendedObj {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (lam mu θ_g W : ℝ) :
    LowerSemicontinuous (faithExtendedObj FF Θ lam mu θ_g W) := by
  rw [faithExtendedObj_eq_add_indicator]
  exact lowerSemicontinuous_coe_add_polytopeIndicator (isClosed_constraintPolytope FF θ_g W)
    ((continuous_smoothObj FF Θ lam mu).add (continuous_l1Reg lam mu))

/-- `faithCompositeObj` is `σ`-strongly convex on `ℝ^d` with `σ = λ(1 - μ)`. -/
theorem strongConvexOn_faithCompositeObj {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu : ℝ} (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1) :
    StrongConvexOn Set.univ (lam * (1 - mu)) (faithCompositeObj FF Θ lam mu) := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab => ?_⟩
  have hs' := (strongConvexOn_smoothObj FF Θ hlam hmu1).2 hx hy ha hb hab
  have hc' := (convexOn_l1Reg (d := d) hlam.le hmu0).2 hx hy ha hb hab
  simp only [faithCompositeObj, smul_eq_mul] at hs' hc' ⊢; linarith

/-- Existence and uniqueness of the global minimizer `β* ∈ 𝒞` of Equation (3)
when `λ > 0`, `0 ≤ μ < 1`, and `0 ≤ θ_g ≤ W`. -/
theorem existsUnique_minimizer_faithProblem {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) :
    ∃! βStar : EuclideanSpace ℝ (Fin d),
      βStar ∈ constraintPolytope FF θ_g W ∧
      ∀ β ∈ constraintPolytope FF θ_g W,
        faithCompositeObj FF Θ lam mu βStar ≤ faithCompositeObj FF Θ lam mu β := by
  set 𝒞 := constraintPolytope FF θ_g W; set obj := faithCompositeObj FF Θ lam mu
  set S := 𝒞 ∩ {x | obj x ≤ obj 0}
  have hobj_cont : Continuous obj :=
    (continuous_smoothObj FF Θ lam mu).add (continuous_l1Reg lam mu)
  have hσ_pos : 0 < lam * (1 - mu) := mul_pos hlam (sub_pos.mpr hmu1)
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.sqrt (2 * obj 0 / (lam * (1 - mu))), fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]; have hx_le : obj x ≤ obj 0 := hx.2
    have hlb : (lam * (1 - mu) / 2) * ‖x‖ ^ 2 ≤ obj x := by
      have h1 : 0 ≤ (1 / 2 : ℝ) * ‖matVecMul FF x - Θ‖ ^ 2 := by positivity
      have h2 : 0 ≤ l1Reg lam mu x := l1Reg_nonneg hlam.le hmu0 x
      dsimp only [obj, faithCompositeObj, smoothObj]; linarith
    have hsq : ‖x‖ ^ 2 ≤ 2 * obj 0 / (lam * (1 - mu)) := by rw [le_div_iff₀ hσ_pos]; linarith
    exact (Real.sqrt_sq (norm_nonneg x)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  obtain ⟨βStar, hβStar_S, hβStar_min⟩ :=
    (Metric.isCompact_of_isClosed_isBounded
      ((isClosed_constraintPolytope FF θ_g W).inter (isClosed_le hobj_cont continuous_const))
      hS_bdd).exists_isMinOn ⟨0, zero_mem_constraintPolytope FF hθ hW,
        le_rfl⟩ hobj_cont.continuousOn
  have hmin_all : ∀ β ∈ 𝒞, obj βStar ≤ obj β := fun β hβ => by
    by_cases hβS : obj β ≤ obj 0
    · exact hβStar_min ⟨hβ, hβS⟩
    · exact hβStar_S.2.trans (not_le.mp hβS).le
  refine ⟨βStar, ⟨hβStar_S.1, hmin_all⟩, fun β₁ ⟨hβ₁_C, hβ₁_min⟩ => ?_⟩
  by_contra hne
  have hstrict := (strongConvexOn_faithCompositeObj FF Θ hlam hmu0 hmu1.le).strictConvexOn hσ_pos
  have hmid_C : ((1 / 2 : ℝ) • β₁ + (1 / 2 : ℝ) • βStar) ∈ 𝒞 :=
    convex_constraintPolytope FF θ_g W hβ₁_C hβStar_S.1 (by norm_num) (by norm_num) (by norm_num)
  have hlt := hstrict.2 (Set.mem_univ β₁) (Set.mem_univ βStar) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle1 := hβ₁_min _ hmid_C; have hle3 := hmin_all β₁ hβ₁_C; simp only [smul_eq_mul] at hlt
  linarith

/-- Unique optimal feature weight vector `β* ∈ 𝒞` solving Equation (3). -/
noncomputable def faithMinimizer {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) :
    EuclideanSpace ℝ (Fin d) :=
  (existsUnique_minimizer_faithProblem FF Θ hlam hmu0 hmu1 hθ hW).choose
/-- `faithMinimizer` belongs to the admissible constraint polytope `𝒞`. -/
theorem faithMinimizer_mem_polytope {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) :
    faithMinimizer FF Θ hlam hmu0 hmu1 hθ hW ∈ constraintPolytope FF θ_g W :=
  (existsUnique_minimizer_faithProblem FF Θ hlam hmu0 hmu1 hθ hW).choose_spec.1.1
/-- `faithMinimizer` globally minimizes `faithCompositeObj` over `constraintPolytope`. -/
theorem faithMinimizer_isMinOn {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) :
    ∀ β ∈ constraintPolytope FF θ_g W,
      faithCompositeObj FF Θ lam mu (faithMinimizer FF Θ hlam hmu0 hmu1 hθ hW) ≤
        faithCompositeObj FF Θ lam mu β :=
  (existsUnique_minimizer_faithProblem FF Θ hlam hmu0 hmu1 hθ hW).choose_spec.1.2
/-- Uniqueness of `faithMinimizer` among all global minimizers on `constraintPolytope`. -/
theorem faithMinimizer_unique {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W)
    {β : EuclideanSpace ℝ (Fin d)} (hβ_C : β ∈ constraintPolytope FF θ_g W)
    (hβ_min : ∀ β' ∈ constraintPolytope FF θ_g W,
      faithCompositeObj FF Θ lam mu β ≤ faithCompositeObj FF Θ lam mu β') :
    β = faithMinimizer FF Θ hlam hmu0 hmu1 hθ hW :=
  (existsUnique_minimizer_faithProblem FF Θ hlam hmu0 hmu1 hθ hW).choose_spec.2 β ⟨hβ_C, hβ_min⟩
/-- `faithMinimizer` globally minimizes `faithExtendedObj` over all of `ℝ^d`. -/
theorem faithMinimizer_isMinOn_extendedObj {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) :
    ∀ β : EuclideanSpace ℝ (Fin d),
      faithExtendedObj FF Θ lam mu θ_g W (faithMinimizer FF Θ hlam hmu0 hmu1 hθ hW) ≤
        faithExtendedObj FF Θ lam mu θ_g W β := by
  intro β
  rw [faithExtendedObj_of_mem _ _ _ _ _ _ (faithMinimizer_mem_polytope FF Θ hlam hmu0 hmu1 hθ hW)]
  by_cases hβ : β ∈ constraintPolytope FF θ_g W
  · rw [faithExtendedObj_of_mem _ _ _ _ _ _ hβ, EReal.coe_le_coe_iff]
    exact faithMinimizer_isMinOn FF Θ hlam hmu0 hmu1 hθ hW β hβ
  · rw [faithExtendedObj_of_notMem _ _ _ _ _ _ hβ]; exact le_top

/-- Existence and uniqueness of the global minimizer `β* ∈ ℝ^d` of `faithExtendedObj`. -/
theorem existsUnique_minimizer_faithExtendedObj {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) :
    ∃! βStar : EuclideanSpace ℝ (Fin d),
      ∀ β : EuclideanSpace ℝ (Fin d),
        faithExtendedObj FF Θ lam mu θ_g W βStar ≤
          faithExtendedObj FF Θ lam mu θ_g W β := by
  refine ⟨faithMinimizer FF Θ hlam hmu0 hmu1 hθ hW,
    faithMinimizer_isMinOn_extendedObj FF Θ hlam hmu0 hmu1 hθ hW, fun β₁ hβ₁_min => ?_⟩
  have hβ₁_mem : β₁ ∈ constraintPolytope FF θ_g W := by
    by_contra hnot; have hle := hβ₁_min 0
    rw [faithExtendedObj_of_notMem _ _ _ _ _ _ hnot,
      faithExtendedObj_of_mem _ _ _ _ _ _ (zero_mem_constraintPolytope FF hθ hW)] at hle
    exact (EReal.coe_lt_top (faithCompositeObj FF Θ lam mu 0)).not_ge hle
  refine faithMinimizer_unique FF Θ hlam hmu0 hmu1 hθ hW hβ₁_mem fun β' hβ' => ?_
  have hle := hβ₁_min β'
  rwa [faithExtendedObj_of_mem _ _ _ _ _ _ hβ₁_mem,
    faithExtendedObj_of_mem _ _ _ _ _ _ hβ', EReal.coe_le_coe_iff] at hle

end Papers.arxiv_2210_06961
