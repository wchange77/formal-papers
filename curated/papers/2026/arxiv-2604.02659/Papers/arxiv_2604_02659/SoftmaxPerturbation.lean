module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farhad Pourkamali-Anaraki, "Low-Rank
   Compression of Pretrained Models via Randomized Subspace Iteration", arXiv:2604.02659 (v1),
   https://arxiv.org/abs/2604.02659v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2604_02659.RandomizedSubspaceIteration

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2604_02659.SoftmaxJacobian

/-!
# Softmax Perturbation Bounds under Low-Rank Weight Approximation

This module formalizes the main theoretical guarantee of `arXiv:2604.02659v1` relating the
spectral approximation error $\|W - \widetilde{W}\|_2$ of a compressed linear classification
layer to the $\ell^\infty$ deviation in predicted softmax class probabilities:

1. **Logit perturbation bound (`norm_linearLogits_sub_le_spectralNorm_mul`)**:
   For $z(x) = W h(x) + b$ and $\widetilde{z}(x) = \widetilde{W} h(x) + b$ with
   $\|h(x)\|_2 \le R$,
   $$\|\widetilde{z}(x) - z(x)\|_\infty \le \|\widetilde{z}(x) - z(x)\|_2
     \le R \, \|W - \widetilde{W}\|_2.$$
2. **Main theorem (`norm_softmax_linearLogits_sub_le_on`, `norm_softmax_linearLogits_sub_le`,
   `abs_softmax_linearLogits_sub_le`)**:
   With $p(x) = \mathrm{softmax}(z(x))$ and $\widetilde{p}(x) = \mathrm{softmax}(\widetilde{z}(x))$,
   for every $x \in \mathcal{X}$,
   $$\|\widetilde{p}(x) - p(x)\|_\infty \le \frac{1}{2} \, R \, \|W - \widetilde{W}\|_2,$$
   and in particular $|\widetilde{p}_c(x) - p_c(x)| \le \frac{1}{2} R \|W - \widetilde{W}\|_2$
   for every class $c$.
3. **Truncated SVD specialization and RSI spectral decay interpretation**:
   Specializing $\widetilde{W}$ to `W.truncatedSVD k` yields
   $\|\widetilde{p}(x) - p(x)\|_\infty \le \frac{1}{2} R s_{k+1}$ (`W.singularValue k`),
   and integrating the deterministic perturbation bound over the standard Gaussian test matrix
   $\Omega$ (`stdGaussianMatrixMeasure`) links $\mathbb{E}_\Omega\|\widetilde{p}_\Omega(x) -
   p(x)\|_\infty^2$ to $\mathbb{E}_\Omega\|W - \mathrm{rsiApprox}\,W\,k\,q\,\Omega\|_2^2$,
   which combined with the logarithmic RSI expected error bound
   $\log(\mathbb{E}_\Omega\|W - \widetilde{W}\|_2^2 / s_{k+1}^2) \le \frac{1}{m - 1} \log H$
   gives $\mathbb{E}_\Omega\|\widetilde{p}_\Omega(x) - p(x)\|_\infty^2 \le
   \frac{1}{4} R^2 s_{k+1}^2 H^{1/(m - 1)} \to \frac{1}{4} R^2 s_{k+1}^2$ as $m \to \infty$.

## Main declarations

* `Papers.arxiv_2604_02659.linearLogits`, `linearLogits_def`, `linearLogits_apply`:
  affine classifier logits $W h(x) + b$.
* `Papers.arxiv_2604_02659.norm_linearLogits_sub_le_euclideanNorm`,
  `norm_linearLogits_sub_le_spectralNorm_mul`: $\ell^\infty$ and Euclidean bounds on
  $\widetilde{z}(x) - z(x)$.
* `Papers.arxiv_2604_02659.norm_softmax_linearLogits_sub_le_on`,
  `norm_softmax_linearLogits_sub_le`, `abs_softmax_linearLogits_sub_le`:
  main $\ell^\infty$ and per-class softmax perturbation bounds.
* `Papers.arxiv_2604_02659.spectralNorm_sub_truncatedSVD`,
  `norm_softmax_truncatedSVD_sub_le`: specialization to truncated SVD (`W.singularValue k`).
* `Papers.arxiv_2604_02659.stdGaussianMatrixMeasure`,
  `integral_sq_norm_softmax_rsiApprox_sub_le_on`, `integral_sq_norm_softmax_rsiApprox_sub_le`,
  `rpow_bound_of_log_div_le`, `tendsto_rpow_inv_sub_one_atTop`,
  `TroppWebberRsiExpectedErrorBound`, `expected_softmax_bound_of_troppWebber`:
  Gaussian expectation link inequality, exponential decay rate of RSI expected spectral error,
  and softmax expectation consequence.
* `Papers.arxiv_2604_02659.exists_softmaxPerturbation_fin2_witness`: non-degenerate concrete
  witness verifying joint satisfiability and nontrivial perturbation.

## Source correspondence

Formalizes Section 3.2 (`Theoretical Guarantees`) of `arXiv:2604.02659v1`
(`example_doublecolumn.tex`):

* Theorem 3.1 (Softmax perturbation under low-rank approximation, lines 319–348) and Proof
  (Eq. (3.10), lines 350–448) ->
  `linearLogits`, `norm_linearLogits_sub_le_euclideanNorm`,
  `norm_linearLogits_sub_le_spectralNorm_mul`, `norm_softmax_linearLogits_sub_le_on`,
  `norm_softmax_linearLogits_sub_le`, `abs_softmax_linearLogits_sub_le`.
* Remark 1 (Interpretation of the spectral error term, lines 452–479) ->
  `spectralNorm_sub_truncatedSVD`, `norm_softmax_truncatedSVD_sub_le`,
  `stdGaussianMatrixMeasure`, `integral_sq_norm_softmax_rsiApprox_sub_le_on`,
  `integral_sq_norm_softmax_rsiApprox_sub_le`, `rpow_bound_of_log_div_le`,
  `tendsto_rpow_inv_sub_one_atTop`, `TroppWebberRsiExpectedErrorBound`,
  `expected_softmax_bound_of_troppWebber`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_02659

open scoped Matrix

public section

section LogitsAndPerturbation

variable {X m n : Type*} [Fintype m] [Fintype n]

/-- Linear classifier logits $z(x) = W h(x) + b \in \mathbb{R}^m$ for a weight matrix
`W : Matrix m n ℝ`, bias `b : m → ℝ`, and feature map `h : X → EuclideanSpace ℝ n`. -/
@[expose] noncomputable def linearLogits [DecidableEq n] (W : Matrix m n ℝ) (b : m → ℝ)
    (h : X → EuclideanSpace ℝ n) (x : X) : m → ℝ :=
  fun i ↦ (W.toEuclideanLin (h x)).ofLp i + b i

omit [Fintype m] in
/-- Definitional expansion of `linearLogits`. -/
theorem linearLogits_def [DecidableEq n] (W : Matrix m n ℝ) (b : m → ℝ)
    (h : X → EuclideanSpace ℝ n) (x : X) :
    linearLogits W b h x = fun i ↦ (W.toEuclideanLin (h x)).ofLp i + b i :=
  rfl

omit [Fintype m] in
/-- Coordinate evaluation formula for `linearLogits`. -/
@[simp, grind =]
theorem linearLogits_apply [DecidableEq n] (W : Matrix m n ℝ) (b : m → ℝ)
    (h : X → EuclideanSpace ℝ n) (x : X) (i : m) :
    linearLogits W b h x i = (W.toEuclideanLin (h x)).ofLp i + b i :=
  rfl

/-- The $\ell^\infty$ logit perturbation $\|\widetilde{z}(x) - z(x)\|_\infty$ is bounded above
by the Euclidean norm $\|(\widetilde{W} - W) h(x)\|_2$. -/
theorem norm_linearLogits_sub_le_euclideanNorm [DecidableEq n]
    (W Wtilde : Matrix m n ℝ) (b : m → ℝ) (h : X → EuclideanSpace ℝ n) (x : X) :
    ‖linearLogits Wtilde b h x - linearLogits W b h x‖ ≤
      ‖(Wtilde - W).toEuclideanLin (h x)‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  have hdiff : linearLogits Wtilde b h x i - linearLogits W b h x i =
      ((Wtilde - W).toEuclideanLin (h x)).ofLp i := by
    change ((Wtilde *ᵥ (h x).ofLp) i + b i) - ((W *ᵥ (h x).ofLp) i + b i) =
      ((Wtilde - W) *ᵥ (h x).ofLp) i
    rw [Matrix.sub_mulVec, Pi.sub_apply]
    ring
  rw [Pi.sub_apply, hdiff]
  exact PiLp.norm_apply_le ((Wtilde - W).toEuclideanLin (h x)) i

/-- Logit perturbation bound in terms of the spectral norm $\|W - \widetilde{W}\|_2$:
if $\|h(x)\|_2 \le R$, then
$$\|\widetilde{z}(x) - z(x)\|_\infty \le R \, \|W - \widetilde{W}\|_2.$$ -/
theorem norm_linearLogits_sub_le_spectralNorm_mul [DecidableEq n]
    {W Wtilde : Matrix m n ℝ} {b : m → ℝ} {h : X → EuclideanSpace ℝ n} {R : ℝ} {x : X}
    (hx : ‖h x‖ ≤ R) :
    ‖linearLogits Wtilde b h x - linearLogits W b h x‖ ≤
      R * Matrix.spectralNorm (W - Wtilde) := by
  calc ‖linearLogits Wtilde b h x - linearLogits W b h x‖
      ≤ ‖(Wtilde - W).toEuclideanLin (h x)‖ :=
        norm_linearLogits_sub_le_euclideanNorm W Wtilde b h x
    _ ≤ Matrix.spectralNorm (Wtilde - W) * ‖h x‖ :=
        Matrix.norm_toEuclideanLin_le_spectralNorm (Wtilde - W) (h x)
    _ = Matrix.spectralNorm (W - Wtilde) * ‖h x‖ := by
        rw [Matrix.spectralNorm_sub_rev]
    _ ≤ Matrix.spectralNorm (W - Wtilde) * R :=
        mul_le_mul_of_nonneg_left hx (Matrix.spectralNorm_nonneg _)
    _ = R * Matrix.spectralNorm (W - Wtilde) :=
        mul_comm _ _

/-- **Main Theorem (Softmax perturbation under low-rank approximation, subset domain form).**
Let $h : X \to \mathbb{R}^n$ satisfy $\|h(x)\|_2 \le R$ for all $x \in S$. For
$p(x) = \mathrm{softmax}(W h(x) + b)$ and
$\widetilde{p}(x) = \mathrm{softmax}(\widetilde{W} h(x) + b)$,
every $x \in S$ satisfies
$$\|\widetilde{p}(x) - p(x)\|_\infty \le \frac{1}{2} \, R \, \|W - \widetilde{W}\|_2.$$ -/
theorem norm_softmax_linearLogits_sub_le_on [Nonempty m] [DecidableEq n]
    {S : Set X} {W Wtilde : Matrix m n ℝ} {b : m → ℝ} {h : X → EuclideanSpace ℝ n} {R : ℝ}
    (hR : ∀ x ∈ S, ‖h x‖ ≤ R) {x : X} (hx : x ∈ S) :
    ‖Finset.univ.softmax (linearLogits Wtilde b h x) -
        Finset.univ.softmax (linearLogits W b h x)‖ ≤
      1 / 2 * R * Matrix.spectralNorm (W - Wtilde) := by
  calc ‖Finset.univ.softmax (linearLogits Wtilde b h x) -
          Finset.univ.softmax (linearLogits W b h x)‖
      ≤ 1 / 2 * ‖linearLogits Wtilde b h x - linearLogits W b h x‖ :=
        norm_softmax_sub_le_half_norm_sub (linearLogits W b h x) (linearLogits Wtilde b h x)
    _ ≤ 1 / 2 * (R * Matrix.spectralNorm (W - Wtilde)) :=
        mul_le_mul_of_nonneg_left (norm_linearLogits_sub_le_spectralNorm_mul (hR x hx))
          (by positivity)
    _ = 1 / 2 * R * Matrix.spectralNorm (W - Wtilde) := by ring

/-- **Main Theorem (Softmax perturbation under low-rank approximation, global domain form).**
If $\|h(x)\|_2 \le R$ for all $x : X$, then for every $x : X$,
$$\|\widetilde{p}(x) - p(x)\|_\infty \le \frac{1}{2} \, R \, \|W - \widetilde{W}\|_2.$$ -/
theorem norm_softmax_linearLogits_sub_le [Nonempty m] [DecidableEq n]
    {W Wtilde : Matrix m n ℝ} {b : m → ℝ} {h : X → EuclideanSpace ℝ n} {R : ℝ}
    (hR : ∀ x : X, ‖h x‖ ≤ R) (x : X) :
    ‖Finset.univ.softmax (linearLogits Wtilde b h x) -
        Finset.univ.softmax (linearLogits W b h x)‖ ≤
      1 / 2 * R * Matrix.spectralNorm (W - Wtilde) :=
  norm_softmax_linearLogits_sub_le_on (S := Set.univ) (fun y _ ↦ hR y) (Set.mem_univ x)

/-- **Per-class softmax perturbation bound.** Under the hypotheses of
`norm_softmax_linearLogits_sub_le_on`, for every $x \in S$ and every class $c : m$,
$$|\widetilde{p}_c(x) - p_c(x)| \le \frac{1}{2} \, R \, \|W - \widetilde{W}\|_2.$$ -/
theorem abs_softmax_linearLogits_sub_le [Nonempty m] [DecidableEq n]
    {S : Set X} {W Wtilde : Matrix m n ℝ} {b : m → ℝ} {h : X → EuclideanSpace ℝ n} {R : ℝ}
    (hR : ∀ x ∈ S, ‖h x‖ ≤ R) {x : X} (hx : x ∈ S) (c : m) :
    |Finset.univ.softmax (linearLogits Wtilde b h x) c -
        Finset.univ.softmax (linearLogits W b h x) c| ≤
      1 / 2 * R * Matrix.spectralNorm (W - Wtilde) := by
  have hpi := norm_le_pi_norm
    (Finset.univ.softmax (linearLogits Wtilde b h x) -
      Finset.univ.softmax (linearLogits W b h x)) c
  rw [Pi.sub_apply, Real.norm_eq_abs] at hpi
  exact hpi.trans (norm_softmax_linearLogits_sub_le_on hR hx)

end LogitsAndPerturbation

section RemarkInterpretation

variable {X m n : Type*} [Fintype m] [Fintype n]

/-- Spectral approximation error of the rank-`k` truncated SVD equals the `(k + 1)`-st singular
value (0-indexed `W.singularValue k`): $\|W - W_k\|_2 = s_{k+1}$. -/
theorem spectralNorm_sub_truncatedSVD [DecidableEq n] (W : Matrix m n ℝ) (k : ℕ) :
    Matrix.spectralNorm (W - W.truncatedSVD k) = W.singularValue k := by
  rw [Matrix.spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_sub_truncatedSVD, Matrix.singularValue_def]

/-- **Truncated SVD softmax perturbation bound.** When $\widetilde{W} = W_k$ is the rank-`k`
truncated SVD of $W$, for every $x \in S$,
$$\|\widetilde{p}(x) - p(x)\|_\infty \le \frac{1}{2} \, R \, s_{k+1}.$$ -/
theorem norm_softmax_truncatedSVD_sub_le [Nonempty m] [DecidableEq n]
    {S : Set X} {W : Matrix m n ℝ} {b : m → ℝ} {h : X → EuclideanSpace ℝ n} {R : ℝ}
    (hR : ∀ x ∈ S, ‖h x‖ ≤ R) (k : ℕ) {x : X} (hx : x ∈ S) :
    ‖Finset.univ.softmax (linearLogits (W.truncatedSVD k) b h x) -
        Finset.univ.softmax (linearLogits W b h x)‖ ≤
      1 / 2 * R * W.singularValue k := by
  have hmain := norm_softmax_linearLogits_sub_le_on
    (W := W) (Wtilde := W.truncatedSVD k) (b := b) hR hx
  rwa [spectralNorm_sub_truncatedSVD] at hmain

/-- Exponentiating the logarithmic RSI spectral error decay bound
$\log(E / s^2) \le \frac{1}{m - 1} \log H$ yields $E \le s^2 H^{1 / (m - 1)}$. -/
theorem rpow_bound_of_log_div_le {E s m H : ℝ}
    (hE : 0 < E) (hs : 0 < s) (hH : 0 < H)
    (hlog : Real.log (E / s ^ 2) ≤ (1 / (m - 1)) * Real.log H) :
    E ≤ s ^ 2 * H ^ (1 / (m - 1)) := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have hexp : Real.exp (Real.log (E / s ^ 2)) ≤ Real.exp ((1 / (m - 1)) * Real.log H) :=
    Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (div_pos hE hs2), mul_comm, ← Real.rpow_def_of_pos hH] at hexp
  exact ((div_le_iff₀ hs2).mp hexp).trans_eq (mul_comm _ _)

/-- As the number of matrix multiplications $m \to \infty$, the amplification factor
$H^{1 / (m - 1)}$ converges to $1$ for every $H > 0$. -/
theorem tendsto_rpow_inv_sub_one_atTop {H : ℝ} (hH : 0 < H) :
    Filter.Tendsto (fun m : ℝ ↦ H ^ (1 / (m - 1))) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun m : ℝ ↦ 1 / (m - 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_id.atTop_add tendsto_const_nhds)
  simpa using Filter.Tendsto.rpow tendsto_const_nhds h1 (Or.inl hH.ne')

end RemarkInterpretation

section TroppWebberRemark

/-- Standard Gaussian test matrix distribution on `Matrix d (Fin k) ℝ` with i.i.d.
$\mathcal{N}(0, 1)$ entries (`example_doublecolumn.tex`, lines 207, 253, 472). -/
@[expose] noncomputable def stdGaussianMatrixMeasure (d : Type*) [Fintype d] (k : ℕ) :
    MeasureTheory.Measure (Matrix d (Fin k) ℝ) :=
  (MeasureTheory.Measure.pi fun _ : d ↦
    MeasureTheory.Measure.pi fun _ : Fin k ↦ ProbabilityTheory.gaussianReal 0 1).map
    (Matrix.ofMeasurableEquiv d (Fin k) ℝ)

/-- `stdGaussianMatrixMeasure d k` is a probability measure. -/
theorem isProbabilityMeasure_stdGaussianMatrixMeasure (d : Type*) [Fintype d] (k : ℕ) :
    MeasureTheory.IsProbabilityMeasure (stdGaussianMatrixMeasure d k) := by
  unfold stdGaussianMatrixMeasure
  infer_instance

private theorem continuous_spectralNorm {c d : Type*} [Fintype c] [Fintype d] [DecidableEq d] :
    Continuous (Matrix.spectralNorm : Matrix c d ℝ → ℝ) := by
  let L : Matrix c d ℝ →ₗ[ℝ] (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ c) :=
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap A.toEuclideanLin
      map_add' := fun A B ↦ by
        ext x i
        simp [Matrix.toEuclideanLin]
      map_smul' := fun r A ↦ by
        ext x i
        simp [Matrix.toEuclideanLin] }
  have hL : Continuous L := L.continuous_of_finiteDimensional
  have heq : (Matrix.spectralNorm : Matrix c d ℝ → ℝ) = fun A ↦ ‖L A‖ :=
    funext fun A ↦ Matrix.spectralNorm_def A
  rw [heq]
  exact hL.norm

private theorem continuous_linearLogits {X c d : Type*} [Fintype d] [DecidableEq d]
    (b : c → ℝ) (h : X → EuclideanSpace ℝ d) (x : X) :
    Continuous (fun Wtilde : Matrix c d ℝ ↦ linearLogits Wtilde b h x) := by
  refine continuous_pi fun i ↦ ?_
  simp only [linearLogits_apply]
  let F : Matrix c d ℝ → ℝ := ∑ j : d, fun Wtilde ↦ Wtilde i j * (h x).ofLp j
  have heq : (fun Wtilde : Matrix c d ℝ ↦ (Wtilde.toEuclideanLin (h x)).ofLp i) = F := by
    ext Wtilde
    simp [F, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Finset.sum_apply]
  have hF : Continuous F := by
    dsimp only [F]
    refine Finset.sum_induction _ (fun g : Matrix c d ℝ → ℝ ↦ Continuous g)
      (fun _ _ hf hg ↦ hf.add hg) continuous_const fun j _ ↦ ?_
    have hW : Continuous (fun Wtilde : Matrix c d ℝ ↦ Wtilde i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact hW.mul continuous_const
  exact (heq ▸ hF).add continuous_const

/-- Integrability of the squared RSI spectral error
$\Omega \mapsto \|W - \mathrm{rsiApprox}\,W\,k\,q\,\Omega\|_2^2$ under
`stdGaussianMatrixMeasure d k`. -/
theorem integrable_sq_spectralNorm_sub_rsiApprox {c d : Type*} [Fintype c] [Fintype d]
    [DecidableEq d] (W : Matrix c d ℝ) (k q : ℕ) :
    MeasureTheory.Integrable
      (fun Ω : Matrix d (Fin k) ℝ ↦ Matrix.spectralNorm (W - rsiApprox W k q Ω) ^ 2)
      (stdGaussianMatrixMeasure d k) := by
  have : MeasureTheory.IsProbabilityMeasure (stdGaussianMatrixMeasure d k) :=
    isProbabilityMeasure_stdGaussianMatrixMeasure d k
  have hmeas : Measurable
      (fun Ω : Matrix d (Fin k) ℝ ↦ Matrix.spectralNorm (W - rsiApprox W k q Ω) ^ 2) := by
    have hdiff : Measurable (fun Ω : Matrix d (Fin k) ℝ ↦ W - rsiApprox W k q Ω) :=
      (continuous_const.sub continuous_id).measurable.comp (measurable_rsiApprox W k q)
    exact ((continuous_spectralNorm.measurable.comp hdiff).pow_const 2)
  refine MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable
    (((1 + (k : ℝ)) * Matrix.spectralNorm W) ^ 2) ?_
  filter_upwards with Ω
  have hnorm : Matrix.spectralNorm (W - rsiApprox W k q Ω) ≤
      (1 + (k : ℝ)) * Matrix.spectralNorm W := by
    calc Matrix.spectralNorm (W - rsiApprox W k q Ω)
        ≤ Matrix.spectralNorm W + Matrix.spectralNorm (rsiApprox W k q Ω) :=
          Matrix.spectralNorm_sub_le W (rsiApprox W k q Ω)
      _ ≤ Matrix.spectralNorm W + (k : ℝ) * Matrix.spectralNorm W :=
          add_le_add_right (spectralNorm_rsiApprox_le W k q Ω) _
      _ = (1 + (k : ℝ)) * Matrix.spectralNorm W := by ring
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hnorm 2

/-- Integrability of the squared RSI softmax probability perturbation
$\Omega \mapsto \|\widetilde{p}_\Omega(x) - p(x)\|_\infty^2$ under
`stdGaussianMatrixMeasure d k`. -/
theorem integrable_sq_norm_softmax_rsiApprox_sub {X c d : Type*} [Fintype c] [Nonempty c]
    [Fintype d] [DecidableEq d] (W : Matrix c d ℝ) (b : c → ℝ) (h : X → EuclideanSpace ℝ d)
    (x : X) (k q : ℕ) :
    MeasureTheory.Integrable
      (fun Ω : Matrix d (Fin k) ℝ ↦
        ‖Finset.univ.softmax (linearLogits (rsiApprox W k q Ω) b h x) -
          Finset.univ.softmax (linearLogits W b h x)‖ ^ 2)
      (stdGaussianMatrixMeasure d k) := by
  have : MeasureTheory.IsProbabilityMeasure (stdGaussianMatrixMeasure d k) :=
    isProbabilityMeasure_stdGaussianMatrixMeasure d k
  have hmeas : Measurable
      (fun Ω : Matrix d (Fin k) ℝ ↦
        ‖Finset.univ.softmax (linearLogits (rsiApprox W k q Ω) b h x) -
          Finset.univ.softmax (linearLogits W b h x)‖ ^ 2) := by
    have hsoft : Continuous (fun Wtilde : Matrix c d ℝ ↦
        ‖Finset.univ.softmax (linearLogits Wtilde b h x) -
          Finset.univ.softmax (linearLogits W b h x)‖ ^ 2) :=
      (((Convexity.continuous_softmax.comp (continuous_linearLogits b h x)).sub
        continuous_const).norm).pow 2
    exact hsoft.measurable.comp (measurable_rsiApprox W k q)
  refine MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
  filter_upwards with Ω
  have hle1 : ‖Finset.univ.softmax (linearLogits (rsiApprox W k q Ω) b h x) -
      Finset.univ.softmax (linearLogits W b h x)‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h1_nn : 0 ≤ Finset.univ.softmax (linearLogits (rsiApprox W k q Ω) b h x) i :=
      Finset.softmax_nonneg _ _ _
    have h1_le : Finset.univ.softmax (linearLogits (rsiApprox W k q Ω) b h x) i ≤ 1 :=
      Finset.softmax_le_one _ (Finset.mem_univ i)
    have h2_nn : 0 ≤ Finset.univ.softmax (linearLogits W b h x) i :=
      Finset.softmax_nonneg _ _ _
    have h2_le : Finset.univ.softmax (linearLogits W b h x) i ≤ 1 :=
      Finset.softmax_le_one _ (Finset.mem_univ i)
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hsq : ‖Finset.univ.softmax (linearLogits (rsiApprox W k q Ω) b h x) -
      Finset.univ.softmax (linearLogits W b h x)‖ ^ 2 ≤ (1 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle1 2
  simpa using hsq

/-- **Derived Gaussian expectation link inequality (subset domain form).**
Integrating the deterministic bound `norm_softmax_linearLogits_sub_le_on` with respect to
`Ω ~ stdGaussianMatrixMeasure d k` yields
$$\mathbb{E}_\Omega \|\widetilde{p}_\Omega(x) - p(x)\|_\infty^2 \le
  \frac{1}{4} R^2 \, \mathbb{E}_\Omega \|W - \mathrm{rsiApprox}\,W\,k\,q\,\Omega\|_2^2.$$ -/
theorem integral_sq_norm_softmax_rsiApprox_sub_le_on {X c d : Type*} [Fintype c] [Nonempty c]
    [Fintype d] [DecidableEq d] {S : Set X} {W : Matrix c d ℝ} {b : c → ℝ}
    {h : X → EuclideanSpace ℝ d} {R : ℝ} (hR : ∀ x ∈ S, ‖h x‖ ≤ R) {x : X} (hx : x ∈ S)
    (k q : ℕ) :
    ∫ Ω : Matrix d (Fin k) ℝ,
      ‖Finset.univ.softmax (linearLogits (rsiApprox W k q Ω) b h x) -
        Finset.univ.softmax (linearLogits W b h x)‖ ^ 2 ∂(stdGaussianMatrixMeasure d k) ≤
      1 / 4 * R ^ 2 *
        ∫ Ω : Matrix d (Fin k) ℝ,
          Matrix.spectralNorm (W - rsiApprox W k q Ω) ^ 2 ∂(stdGaussianMatrixMeasure d k) := by
  have hmono :
      ∫ Ω : Matrix d (Fin k) ℝ,
        ‖Finset.univ.softmax (linearLogits (rsiApprox W k q Ω) b h x) -
          Finset.univ.softmax (linearLogits W b h x)‖ ^ 2 ∂(stdGaussianMatrixMeasure d k) ≤
      ∫ Ω : Matrix d (Fin k) ℝ,
        (1 / 4 * R ^ 2) * Matrix.spectralNorm (W - rsiApprox W k q Ω) ^ 2
          ∂(stdGaussianMatrixMeasure d k) := by
    refine MeasureTheory.integral_mono
      (integrable_sq_norm_softmax_rsiApprox_sub W b h x k q)
      ((integrable_sq_spectralNorm_sub_rsiApprox W k q).const_mul (1 / 4 * R ^ 2))
      fun Ω ↦ ?_
    have hdet := norm_softmax_linearLogits_sub_le_on
      (W := W) (Wtilde := rsiApprox W k q Ω) (b := b) hR hx
    have hsq : ‖Finset.univ.softmax (linearLogits (rsiApprox W k q Ω) b h x) -
          Finset.univ.softmax (linearLogits W b h x)‖ ^ 2 ≤
        (1 / 2 * R * Matrix.spectralNorm (W - rsiApprox W k q Ω)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdet 2
    calc ‖Finset.univ.softmax (linearLogits (rsiApprox W k q Ω) b h x) -
            Finset.univ.softmax (linearLogits W b h x)‖ ^ 2
        ≤ (1 / 2 * R * Matrix.spectralNorm (W - rsiApprox W k q Ω)) ^ 2 := hsq
      _ = 1 / 4 * R ^ 2 * Matrix.spectralNorm (W - rsiApprox W k q Ω) ^ 2 := by ring
  simpa [MeasureTheory.integral_const_mul] using hmono

/-- **Derived Gaussian expectation link inequality (global domain form).** -/
theorem integral_sq_norm_softmax_rsiApprox_sub_le {X c d : Type*} [Fintype c] [Nonempty c]
    [Fintype d] [DecidableEq d] {W : Matrix c d ℝ} {b : c → ℝ}
    {h : X → EuclideanSpace ℝ d} {R : ℝ} (hR : ∀ x : X, ‖h x‖ ≤ R) (x : X) (k q : ℕ) :
    ∫ Ω : Matrix d (Fin k) ℝ,
      ‖Finset.univ.softmax (linearLogits (rsiApprox W k q Ω) b h x) -
        Finset.univ.softmax (linearLogits W b h x)‖ ^ 2 ∂(stdGaussianMatrixMeasure d k) ≤
      1 / 4 * R ^ 2 *
        ∫ Ω : Matrix d (Fin k) ℝ,
          Matrix.spectralNorm (W - rsiApprox W k q Ω) ^ 2 ∂(stdGaussianMatrixMeasure d k) :=
  integral_sq_norm_softmax_rsiApprox_sub_le_on (S := Set.univ) (fun y _ ↦ hR y) (Set.mem_univ x)
    k q

/-- Statement predicate for the logarithmic expected spectral error decay bound of
randomized subspace iteration (`arXiv:2306.12418`, Theorem 9.1; `example_doublecolumn.tex`,
lines 466–472, Eq. (3.14)): for `W : Matrix c d ℝ`, target rank `k`, iteration count `q ≥ 1`,
matrix-vector multiplication count `m > 1`, and spectral constant `H > 1`,
$$\log\!\left(\frac{\mathbb{E}_\Omega\|W - \mathrm{rsiApprox}\,W\,k\,q\,\Omega\|_2^2}
  {s_{k+1}^2}\right) \le \frac{1}{m - 1} \log H,$$
where $\mathbb{E}_\Omega$ is the Bochner integral against `stdGaussianMatrixMeasure d k`. -/
def TroppWebberRsiExpectedErrorBound {c d : Type*} [Fintype c] [Fintype d] [DecidableEq d]
    (W : Matrix c d ℝ) (k q : ℕ) (m H : ℝ) : Prop :=
  let expErrSq : ℝ :=
    ∫ Ω : Matrix d (Fin k) ℝ,
      Matrix.spectralNorm (W - rsiApprox W k q Ω) ^ 2 ∂(stdGaussianMatrixMeasure d k)
  1 ≤ q ∧ 0 < expErrSq ∧ 0 < W.singularValue k ∧ 1 < m ∧ 1 < H ∧
    Real.log (expErrSq / W.singularValue k ^ 2) ≤ (1 / (m - 1)) * Real.log H

/-- Definitional expansion of `TroppWebberRsiExpectedErrorBound`. -/
theorem troppWebberRsiExpectedErrorBound_def {c d : Type*} [Fintype c] [Fintype d] [DecidableEq d]
    (W : Matrix c d ℝ) (k q : ℕ) (m H : ℝ) :
    TroppWebberRsiExpectedErrorBound W k q m H ↔
      1 ≤ q ∧
      0 < (∫ Ω : Matrix d (Fin k) ℝ,
        Matrix.spectralNorm (W - rsiApprox W k q Ω) ^ 2 ∂(stdGaussianMatrixMeasure d k)) ∧
      0 < W.singularValue k ∧ 1 < m ∧ 1 < H ∧
      Real.log
        ((∫ Ω : Matrix d (Fin k) ℝ,
            Matrix.spectralNorm (W - rsiApprox W k q Ω) ^ 2 ∂(stdGaussianMatrixMeasure d k)) /
          W.singularValue k ^ 2) ≤
        (1 / (m - 1)) * Real.log H :=
  Iff.rfl

/-- **Expected softmax perturbation bound under Tropp–Webber RSI spectral decay.**
Combines `TroppWebberRsiExpectedErrorBound` (`arXiv:2306.12418`, Theorem 9.1) with the
derived Gaussian expectation link inequality `integral_sq_norm_softmax_rsiApprox_sub_le_on`:
$$\mathbb{E}_\Omega \|\widetilde{p}_\Omega(x) - p(x)\|_\infty^2 \le
  \frac{1}{4} R^2 s_{k+1}^2 H^{1 / (m - 1)}.$$ -/
theorem expected_softmax_bound_of_troppWebber {X c d : Type*} [Fintype c] [Nonempty c]
    [Fintype d] [DecidableEq d] {S : Set X} {W : Matrix c d ℝ} {b : c → ℝ}
    {h : X → EuclideanSpace ℝ d} {R : ℝ} (hR : ∀ x ∈ S, ‖h x‖ ≤ R) {x : X} (hx : x ∈ S)
    {k q : ℕ} {m H : ℝ} (hTW : TroppWebberRsiExpectedErrorBound W k q m H) :
    ∫ Ω : Matrix d (Fin k) ℝ,
      ‖Finset.univ.softmax (linearLogits (rsiApprox W k q Ω) b h x) -
        Finset.univ.softmax (linearLogits W b h x)‖ ^ 2 ∂(stdGaussianMatrixMeasure d k) ≤
      1 / 4 * R ^ 2 * (W.singularValue k ^ 2 * H ^ (1 / (m - 1))) := by
  rcases hTW with ⟨_, hE, hs, _, hH, hlog⟩
  have hspec := rpow_bound_of_log_div_le hE hs (zero_lt_one.trans hH) hlog
  have hlink := integral_sq_norm_softmax_rsiApprox_sub_le_on
    (W := W) (b := b) hR hx k q
  exact hlink.trans (mul_le_mul_of_nonneg_left hspec (by positivity))

end TroppWebberRemark

section SanityWitness

/-- Non-degenerate `2 × 2` intended-domain witness verifying joint satisfiability of the main
theorem hypotheses (`W ≠ W̃`, `∀ x, ‖h x‖ ≤ 1`, `‖W - W̃‖₂ = 1`) and strict positivity of the
softmax perturbation bounded by `1 / 2`. -/
theorem exists_softmaxPerturbation_fin2_witness :
    ∃ (W Wtilde : Matrix (Fin 2) (Fin 2) ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      W ≠ Wtilde ∧
      (∀ x : Fin 2, ‖h x‖ ≤ 1) ∧
      Matrix.spectralNorm (W - Wtilde) = 1 ∧
      0 < ‖Finset.univ.softmax (linearLogits Wtilde 0 h 0) -
          Finset.univ.softmax (linearLogits W 0 h 0)‖ ∧
      ∀ x : Fin 2,
        ‖Finset.univ.softmax (linearLogits Wtilde 0 h x) -
            Finset.univ.softmax (linearLogits W 0 h x)‖ ≤
          1 / 2 * 1 * Matrix.spectralNorm (W - Wtilde) := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
  let Wtilde : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 0]
  let h : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 0]]
  have hne : W ≠ Wtilde := by
    intro heq
    have h11 := congrFun (congrFun heq 1) 1
    simp [W, Wtilde] at h11
  have hfeat0 : ‖h 0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [h, Fin.sum_univ_two]
  have hfeat : ∀ x : Fin 2, ‖h x‖ ≤ 1 := by
    intro x
    fin_cases x
    · exact hfeat0.le
    · rw [EuclideanSpace.norm_eq]
      simp [h, Fin.sum_univ_two]
  have hdiffMat : W - Wtilde = Matrix.diagonal ![0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W, Wtilde, Matrix.diagonal]
  have hspec : Matrix.spectralNorm (W - Wtilde) = 1 := by
    rw [hdiffMat]
    refine le_antisymm ?_ ?_
    · rw [Matrix.spectralNorm_le_iff zero_le_one]
      intro x
      rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      change ∑ i : Fin 2, ‖(Matrix.diagonal (![0, 1] : Fin 2 → ℝ) *ᵥ x.ofLp) i‖ ^ 2 ≤
        ∑ i : Fin 2, ‖x.ofLp i‖ ^ 2
      simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct]
      nlinarith [sq_nonneg (x.ofLp 0)]
    · have h1 := Matrix.norm_toEuclideanLin_le_spectralNorm
        (Matrix.diagonal (![0, 1] : Fin 2 → ℝ)) (h 0)
      have happly : ‖(Matrix.diagonal (![0, 1] : Fin 2 → ℝ)).toEuclideanLin (h 0)‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        change Real.sqrt
          (∑ i : Fin 2, ‖(Matrix.diagonal (![0, 1] : Fin 2 → ℝ) *ᵥ (h 0).ofLp) i‖ ^ 2) = 1
        simp [h, Fin.sum_univ_two, Matrix.mulVec, dotProduct]
      rw [happly, hfeat0, mul_one] at h1
      exact h1
  have hbound : ∀ x : Fin 2,
      ‖Finset.univ.softmax (linearLogits Wtilde 0 h x) -
          Finset.univ.softmax (linearLogits W 0 h x)‖ ≤
        1 / 2 * 1 * Matrix.spectralNorm (W - Wtilde) :=
    fun x ↦ norm_softmax_linearLogits_sub_le
      (W := W) (Wtilde := Wtilde) (b := 0) (h := h) (R := 1) hfeat x
  have hpos : 0 < ‖Finset.univ.softmax (linearLogits Wtilde 0 h 0) -
      Finset.univ.softmax (linearLogits W 0 h 0)‖ := by
    rw [norm_pos_iff]
    intro heq
    have h0 := congrFun heq 0
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h0
    have hval1 : linearLogits Wtilde 0 h 0 = ![0, 0] := by
      ext i
      change (Wtilde *ᵥ (h 0).ofLp) i + 0 = ![0, 0] i
      fin_cases i <;> simp [Wtilde, h, Matrix.mulVec, dotProduct]
    have hval2 : linearLogits W 0 h 0 = ![0, 1] := by
      ext i
      change (W *ᵥ (h 0).ofLp) i + 0 = ![0, 1] i
      fin_cases i <;> simp [W, h, Matrix.mulVec, dotProduct]
    rw [hval1, hval2] at h0
    simp only [Finset.softmax_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.exp_zero] at h0
    have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hdenom1 : (1 + 1 : ℝ) ≠ 0 := by norm_num
    have hdenom2 : (1 + Real.exp 1 : ℝ) ≠ 0 := by linarith
    rw [div_eq_div_iff hdenom1 hdenom2] at h0
    linarith
  exact ⟨W, Wtilde, h, hne, hfeat, hspec, hpos, hbound⟩

end SanityWitness

end

end Papers.arxiv_2604_02659
