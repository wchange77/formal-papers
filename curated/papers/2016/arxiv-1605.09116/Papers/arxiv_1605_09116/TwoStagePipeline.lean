module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baoli Shi, Zhi-Feng Pang, and Jing Xu,
   "Image segmentation based on the hybrid total variation model and the K-means clustering
   strategy", arXiv:1605.09116 (v1), https://arxiv.org/abs/1605.09116. Original paper copyright
   (c) 2016 Baoli Shi, Zhi-Feng Pang, and Jing Xu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1605_09116.SplitBregman
public import Papers.arxiv_1605_09116.KMeansThresholding

/-!
# Algorithm 4.1 and Two-Stage Segmentation Pipeline

Formalization under standard Lean axioms of the discrete periodic Gaussian smoother, smoothed edge
indicator (Algorithm 4.1, line 534), FFT-accelerated Algorithm 4.1 iteration with dual step
stopping (Algorithm 4.1, lines 522–534), Stage 2 contrast stretching and 1D $K$-means Lloyd loop
with midpoint thresholding (Section 3.3), and a `Fin 3 × Fin 3` witness from Baoli Shi,
Zhi-Feng Pang, and Jing Xu, *Image segmentation based on the hybrid total variation model and the
K-means clustering strategy* (`arXiv:1605.09116v1`).

## Main declarations

- `periodicCoordSq`, `periodicGaussianKernel`, `gaussianSmoothedImage`, `smoothedEdgeIndicator`:
  periodic Gaussian smoothing `f_σ = G_σ * f` and edge indicator `ω(x) = 1 / (1 + ς ‖∇ f_σ‖₂²)`.
- `algo31Init`, `algo31InitZero`, `algo31Step`, `algo31Iter`, `dualStepDiffB/C/D`,
  `algo31StoppingPred`, `tendsto_algo31Iter_and_stops`: Algorithm 4.1 Stage 1 solver & stopping.
- `lloyd1DCentersStep`, `lloyd1DCentersIter`, `antitone_partitionWCSS_lloyd1DCentersIter`,
  `twoStageCenters`, `twoStageSegment`, `twoStageSegmentFromIterate`, `twoStagePipeline`: Stage 2
  Lloyd loop and two-stage segmentation.
- `exists_nontrivial_algo31_end_to_end_witness`: `Fin 3 × Fin 3` end-to-end non-vacuity witness.

## Source correspondence

Anchored to `arXiv:1605.09116v1` Section 3.3 (lines 508–516) and Section 4 (Algorithm 4.1,
lines 522–534).

## Formalization notes

See `PeriodicOperators.lean`, `FFTSolver.lean`, `SplitBregmanKKT.lean`, and
`KMeansThresholding.lean` for `α > 0` and boundary thresholds.
-/

public section

namespace Papers.arxiv_1605_09116

open Set Filter Topology ProbabilityTheory
open scoped BigOperators Matrix

section GaussianSmoothingAndEdgeIndicator

/-- Wrap-around squared coordinate distance `min (i^2) ((m - i)^2)` on `Fin m`. -/
def periodicCoordSq (m : ℕ) (i : Fin m) : ℕ := min (i.val ^ 2) ((m - i.val) ^ 2)

@[grind =] lemma periodicCoordSq_apply (m : ℕ) (i : Fin m) :
    periodicCoordSq m i = min (i.val ^ 2) ((m - i.val) ^ 2) := by rfl

@[simp] theorem periodicCoordSq_zero (m : ℕ) [NeZero m] : periodicCoordSq m 0 = 0 := by
  simp [periodicCoordSq_apply]

@[simp] theorem periodicCoordSq_neg (m : ℕ) [NeZero m] (i : Fin m) :
    periodicCoordSq m (-i) = periodicCoordSq m i := by
  by_cases hi : i = 0
  · subst hi; simp
  · have hval : (-i).val = m - i.val := by simp [Fin.val_neg, hi]
    rw [periodicCoordSq_apply, periodicCoordSq_apply, hval, Nat.sub_sub_self i.isLt.le, min_comm]

/-- Unnormalized 2D periodic Gaussian weight. -/
noncomputable def periodicGaussianUnnorm (m n : ℕ) (σ : ℝ) (p : Fin m × Fin n) : ℝ :=
  Real.exp (-((periodicCoordSq m p.1 + periodicCoordSq n p.2 : ℕ) : ℝ) / (2 * σ ^ 2))

@[simp, grind =] lemma periodicGaussianUnnorm_apply (m n : ℕ) (σ : ℝ) (p : Fin m × Fin n) :
    periodicGaussianUnnorm m n σ p =
      Real.exp (-((periodicCoordSq m p.1 + periodicCoordSq n p.2 : ℕ) : ℝ) / (2 * σ ^ 2)) := by
  rfl

/-- Normalized 2D periodic discrete Gaussian kernel on `Fin m × Fin n`. -/
noncomputable def periodicGaussianKernel (m n : ℕ) (σ : ℝ)
    (p : Fin m × Fin n) : ℝ :=
  periodicGaussianUnnorm m n σ p / ∑ q : Fin m × Fin n, periodicGaussianUnnorm m n σ q

@[grind =] lemma periodicGaussianKernel_apply (m n : ℕ) (σ : ℝ)
    (p : Fin m × Fin n) : periodicGaussianKernel m n σ p =
      periodicGaussianUnnorm m n σ p / ∑ q : Fin m × Fin n, periodicGaussianUnnorm m n σ q := by
  rfl

private lemma sum_periodicGaussianUnnorm_pos (m n : ℕ) [NeZero m] [NeZero n] (σ : ℝ) :
    0 < ∑ q : Fin m × Fin n, periodicGaussianUnnorm m n σ q :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Strict positivity of every entry of `periodicGaussianKernel m n σ`. -/
theorem periodicGaussianKernel_pos (m n : ℕ) [NeZero m] [NeZero n] (σ : ℝ)
    (p : Fin m × Fin n) : 0 < periodicGaussianKernel m n σ p :=
  div_pos (Real.exp_pos _) (sum_periodicGaussianUnnorm_pos m n σ)

/-- Normalization of `periodicGaussianKernel m n σ`: all entries sum to `1`. -/
@[simp] theorem sum_periodicGaussianKernel (m n : ℕ) [NeZero m] [NeZero n] (σ : ℝ) :
    ∑ p : Fin m × Fin n, periodicGaussianKernel m n σ p = 1 := by
  simp_rw [periodicGaussianKernel_apply, ← Finset.sum_div]
  exact div_self (sum_periodicGaussianUnnorm_pos m n σ).ne'

/-- Upper bound `periodicGaussianKernel m n σ p ≤ 1`. -/
theorem periodicGaussianKernel_le_one (m n : ℕ) [NeZero m] [NeZero n] (σ : ℝ)
    (p : Fin m × Fin n) : periodicGaussianKernel m n σ p ≤ 1 := by
  rw [periodicGaussianKernel_apply, div_le_one (sum_periodicGaussianUnnorm_pos m n σ)]
  exact Finset.single_le_sum
    (fun q _ ↦ (periodicGaussianUnnorm_apply m n σ q ▸ (Real.exp_pos _).le)) (Finset.mem_univ p)

/-- Central reflection symmetry of `periodicGaussianKernel m n σ`. -/
theorem periodicGaussianKernel_reflect2D (m n : ℕ) [NeZero m] [NeZero n] (σ : ℝ) :
    Matrix.reflect2D (periodicGaussianKernel m n σ) = periodicGaussianKernel m n σ := by
  ext ⟨i, j⟩
  simp only [Matrix.reflect2D_apply, periodicGaussianKernel_apply, periodicGaussianUnnorm_apply,
    periodicCoordSq_neg]

/-- Periodic Gaussian smoothed image `f_σ = G_σ * f` via 2D circular convolution. -/
noncomputable def gaussianSmoothedImage (m n : ℕ) (σ : ℝ)
    (f : Fin m × Fin n → ℝ) : Fin m × Fin n → ℝ :=
  Matrix.circConv2D (periodicGaussianKernel m n σ) f

@[simp, grind =] lemma gaussianSmoothedImage_apply (m n : ℕ) (σ : ℝ)
    (f : Fin m × Fin n → ℝ) (p : Fin m × Fin n) : gaussianSmoothedImage m n σ f p =
      Matrix.circConv2D (periodicGaussianKernel m n σ) f p := by rfl

/-- Matrix form
`gaussianSmoothedImage m n σ f = Matrix.bccb2D (periodicGaussianKernel m n σ) *ᵥ f`. -/
theorem gaussianSmoothedImage_eq_bccb2D_mulVec (m n : ℕ) (σ : ℝ)
    (f : Fin m × Fin n → ℝ) :
    gaussianSmoothedImage m n σ f = Matrix.bccb2D (periodicGaussianKernel m n σ) *ᵥ f :=
  (Matrix.bccb2D_mulVec (periodicGaussianKernel m n σ) f).symm

/-- Periodic Gaussian smoothing preserves constant images. -/
theorem gaussianSmoothedImage_const (m n : ℕ) [NeZero m] [NeZero n] (σ c : ℝ) :
    gaussianSmoothedImage m n σ (fun _ ↦ c) = fun _ ↦ c := by
  ext p
  rw [gaussianSmoothedImage_apply, Matrix.circConv2D_apply, ← Finset.sum_mul,
    sum_periodicGaussianKernel, one_mul]

/-- Smoothed edge indicator weight `ω(x) = 1 / (1 + ς ‖∇ f_σ(x)‖₂²)` (line 534). -/
noncomputable def smoothedEdgeIndicator (m n : ℕ) [NeZero m] [NeZero n] (σ ς : ℝ)
    (f : Fin m × Fin n → ℝ) : Fin m × Fin n → ℝ :=
  edgeIndicatorWeight ς (fun q ↦ ‖discreteGrad (gaussianSmoothedImage m n σ f) q‖ ^ 2)

@[grind =] lemma smoothedEdgeIndicator_apply (m n : ℕ) [NeZero m] [NeZero n] (σ ς : ℝ)
    (f : Fin m × Fin n → ℝ) (p : Fin m × Fin n) : smoothedEdgeIndicator m n σ ς f p =
      edgeIndicatorWeight ς (fun q ↦ ‖discreteGrad (gaussianSmoothedImage m n σ f) q‖ ^ 2) p := by
  rfl

/-- Strict positivity `0 < smoothedEdgeIndicator m n σ ς f p` for `0 ≤ ς`. -/
theorem smoothedEdgeIndicator_pos {m n : ℕ} [NeZero m] [NeZero n] {σ ς : ℝ} (hς : 0 ≤ ς)
    (f : Fin m × Fin n → ℝ) (p : Fin m × Fin n) : 0 < smoothedEdgeIndicator m n σ ς f p :=
  edgeIndicatorWeight_pos hς (sq_nonneg _)

/-- Upper bound `smoothedEdgeIndicator m n σ ς f p ≤ 1` for `0 ≤ ς`. -/
theorem smoothedEdgeIndicator_le_one {m n : ℕ} [NeZero m] [NeZero n] {σ ς : ℝ} (hς : 0 ≤ ς)
    (f : Fin m × Fin n → ℝ) (p : Fin m × Fin n) : smoothedEdgeIndicator m n σ ς f p ≤ 1 :=
  edgeIndicatorWeight_le_one hς (sq_nonneg _)

/-- Strict edge response `ω(p) < 1` whenever `0 < ς` and `∇ f_σ(p) ≠ 0`. -/
theorem smoothedEdgeIndicator_lt_one {m n : ℕ} [NeZero m] [NeZero n] {σ ς : ℝ} (hς : 0 < ς)
    {f : Fin m × Fin n → ℝ} {p : Fin m × Fin n}
    (hne : discreteGrad (gaussianSmoothedImage m n σ f) p ≠ 0) :
    smoothedEdgeIndicator m n σ ς f p < 1 :=
  edgeIndicatorWeight_lt_one hς (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne))

/-- On constant images, `smoothedEdgeIndicator` equals `1` everywhere. -/
theorem smoothedEdgeIndicator_const (m n : ℕ) [NeZero m] [NeZero n] (σ ς c : ℝ) :
    smoothedEdgeIndicator m n σ ς (fun _ ↦ c) = fun _ ↦ 1 := by
  ext p; rw [smoothedEdgeIndicator_apply, gaussianSmoothedImage_const, discreteGrad_const]; simp

end GaussianSmoothingAndEdgeIndicator

section Algorithm31

/-- Step 1 initialization `(f, 0, 0, z₀, 0, 0, 0)` of Algorithm 4.1. -/
def algo31Init {m n : ℕ} (f z₀ : Fin m × Fin n → ℝ) : SplitBregmanIterate m n :=
  (f, 0, 0, z₀, 0, 0, 0)

/-- Zero-`z₀` Step 1 initialization `algo31Init f 0` of Algorithm 4.1. -/
def algo31InitZero {m n : ℕ} (f : Fin m × Fin n → ℝ) : SplitBregmanIterate m n :=
  algo31Init f 0

section Algo31StepDefs
variable {m n : ℕ} [NeZero m] [NeZero n]
  (kA f ω : Fin m × Fin n → ℝ) (α lam γ ι μ₁ μ₂ μ₃ : ℝ)

/-- One full FFT-accelerated Split Bregman sweep (Algorithm 4.1, Eqs. `(3.21)`–`(3.23)`,
`(3.15e)`–`(3.15g)`). -/
noncomputable def algo31Step (s : SplitBregmanIterate m n) : SplitBregmanIterate m n :=
  let gNext := fftNormalSolve kA α μ₁ μ₂ μ₃
    (hybridSubprobGRHS kA α μ₁ μ₂ μ₃ f (splitBregmanB s) (splitBregmanQ s)
      (splitBregmanC s) (splitBregmanV s) (splitBregmanD s) (splitBregmanZ s))
  let qNext := shrinkageSubprobQ lam μ₁ ω (splitBregmanB s + discreteHess gNext)
  let vNext := shrinkageSubprobV γ μ₂ ω (splitBregmanC s + discreteGrad gNext)
  let zNext := boxProject ι (splitBregmanD s + gNext)
  (gNext, qNext, vNext, zNext, splitBregmanB s + discreteHess gNext - qNext,
    splitBregmanC s + discreteGrad gNext - vNext, splitBregmanD s + gNext - zNext)

/-- `k`-th iterate `(algo31Step ...)^[k] s₀` of Algorithm 4.1. -/
noncomputable def algo31Iter (k : ℕ) (s₀ : SplitBregmanIterate m n) : SplitBregmanIterate m n :=
  (algo31Step kA f ω α lam γ ι μ₁ μ₂ μ₃)^[k] s₀

@[simp] lemma algo31Iter_zero (s₀ : SplitBregmanIterate m n) :
    algo31Iter kA f ω α lam γ ι μ₁ μ₂ μ₃ 0 s₀ = s₀ := by rfl

@[simp] lemma algo31Iter_succ (k : ℕ) (s₀ : SplitBregmanIterate m n) :
    algo31Iter kA f ω α lam γ ι μ₁ μ₂ μ₃ (k + 1) s₀ =
      algo31Step kA f ω α lam γ ι μ₁ μ₂ μ₃
        (algo31Iter kA f ω α lam γ ι μ₁ μ₂ μ₃ k s₀) := by
  rw [algo31Iter, Function.iterate_succ_apply', ← algo31Iter]

end Algo31StepDefs

/-- Exact equivalence between one FFT-based `algo31Step` and `splitBregmanStep` on BCCB
operator `Matrix.bccb2D kA`. -/
theorem algo31Step_eq_splitBregmanStep {m n : ℕ} [NeZero m] [NeZero n]
    (kA f ω : Fin m × Fin n → ℝ) {α lam γ ι μ₁ μ₂ μ₃ : ℝ}
    (hα : 0 ≤ α) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 < μ₃)
    (s : SplitBregmanIterate m n) :
    algo31Step kA f ω α lam γ ι μ₁ μ₂ μ₃ s =
      splitBregmanStep (Matrix.bccb2D kA) f ω α lam γ ι μ₁ μ₂ μ₃ s := by
  rcases hs₂ : splitBregmanStep (Matrix.bccb2D kA) f ω α lam γ ι μ₁ μ₂ μ₃ s with
    ⟨g₂, q₂, v₂, z₂, b₂, c₂, d₂⟩
  have hg₂ : g₂ = subprobGSolve (Matrix.bccb2D kA) α μ₁ μ₂ μ₃ f (splitBregmanB s)
      (splitBregmanQ s) (splitBregmanC s) (splitBregmanV s) (splitBregmanD s)
      (splitBregmanZ s) := by
    rw [← splitBregmanG_mk g₂ z₂ d₂ q₂ b₂ v₂ c₂, ← hs₂, splitBregmanG_step]
  have hq₂ : q₂ = shrinkageSubprobQ lam μ₁ ω (splitBregmanB s + discreteHess g₂) := by
    rw [← splitBregmanQ_mk g₂ z₂ d₂ q₂ b₂ v₂ c₂, ← hs₂, splitBregmanQ_step, hs₂, splitBregmanG_mk]
  have hv₂ : v₂ = shrinkageSubprobV γ μ₂ ω (splitBregmanC s + discreteGrad g₂) := by
    rw [← splitBregmanV_mk g₂ z₂ d₂ q₂ b₂ v₂ c₂, ← hs₂, splitBregmanV_step, hs₂, splitBregmanG_mk]
  have hz₂ : z₂ = boxProject ι (splitBregmanD s + g₂) := by
    rw [← splitBregmanZ_mk g₂ z₂ d₂ q₂ b₂ v₂ c₂, ← hs₂, splitBregmanZ_step, hs₂, splitBregmanG_mk]
  have hb₂ : b₂ = splitBregmanB s + discreteHess g₂ - q₂ := by
    rw [← splitBregmanB_mk g₂ z₂ d₂ q₂ b₂ v₂ c₂, ← hs₂, splitBregmanB_step, hs₂, splitBregmanG_mk,
      splitBregmanQ_mk]
  have hc₂ : c₂ = splitBregmanC s + discreteGrad g₂ - v₂ := by
    rw [← splitBregmanC_mk g₂ z₂ d₂ q₂ b₂ v₂ c₂, ← hs₂, splitBregmanC_step, hs₂, splitBregmanG_mk,
      splitBregmanV_mk]
  have hd₂ : d₂ = splitBregmanD s + g₂ - z₂ := by
    rw [← splitBregmanD_mk g₂ z₂ d₂ q₂ b₂ v₂ c₂, ← hs₂, splitBregmanD_step, hs₂, splitBregmanG_mk,
      splitBregmanZ_mk]
  have hg_fft : fftNormalSolve kA α μ₁ μ₂ μ₃ (hybridSubprobGRHS kA α μ₁ μ₂ μ₃ f
        (splitBregmanB s) (splitBregmanQ s) (splitBregmanC s) (splitBregmanV s)
        (splitBregmanD s) (splitBregmanZ s)) = g₂ := by
    rw [hg₂, subprobGSolve_bccb2D_eq_fftNormalSolve kA hα hμ₁ hμ₂ hμ₃]
  simp only [algo31Step, hg_fft, ← hq₂, ← hv₂, ← hz₂, ← hb₂, ← hc₂, ← hd₂]

/-- Exact iterate equivalence between `algo31Iter` and `splitBregmanIter (Matrix.bccb2D kA)`. -/
theorem algo31Iter_eq_splitBregmanIter {m n : ℕ} [NeZero m] [NeZero n]
    (kA f ω : Fin m × Fin n → ℝ) {α lam γ ι μ₁ μ₂ μ₃ : ℝ}
    (hα : 0 ≤ α) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 < μ₃)
    (k : ℕ) (s₀ : SplitBregmanIterate m n) :
    algo31Iter kA f ω α lam γ ι μ₁ μ₂ μ₃ k s₀ =
      splitBregmanIter (Matrix.bccb2D kA) f ω α lam γ ι μ₁ μ₂ μ₃ k s₀ := by
  induction k with
  | zero => rw [algo31Iter_zero, splitBregmanIter_zero]
  | succ k ih =>
    rw [algo31Iter_succ, splitBregmanIter_succ, ih,
      algo31Step_eq_splitBregmanStep kA f ω hα hμ₁ hμ₂ hμ₃]

/-- Dual step residual `‖b^{k+1} - b^k‖₂` (Algorithm 4.1, lines 533–534). -/
noncomputable def dualStepDiffB {m n : ℕ} (s : ℕ → SplitBregmanIterate m n) (k : ℕ) : ℝ :=
  Real.sqrt (∑ p, ‖splitBregmanB (s (k + 1)) p - splitBregmanB (s k) p‖ ^ 2)

@[grind =] lemma dualStepDiffB_apply {m n : ℕ} (s : ℕ → SplitBregmanIterate m n) (k : ℕ) :
    dualStepDiffB s k =
      Real.sqrt (∑ p, ‖splitBregmanB (s (k + 1)) p - splitBregmanB (s k) p‖ ^ 2) := by rfl

/-- Dual step residual `‖c^{k+1} - c^k‖₂` (Algorithm 4.1, lines 533–534). -/
noncomputable def dualStepDiffC {m n : ℕ} (s : ℕ → SplitBregmanIterate m n) (k : ℕ) : ℝ :=
  Real.sqrt (∑ p, ‖splitBregmanC (s (k + 1)) p - splitBregmanC (s k) p‖ ^ 2)

@[grind =] lemma dualStepDiffC_apply {m n : ℕ} (s : ℕ → SplitBregmanIterate m n) (k : ℕ) :
    dualStepDiffC s k =
      Real.sqrt (∑ p, ‖splitBregmanC (s (k + 1)) p - splitBregmanC (s k) p‖ ^ 2) := by rfl

/-- Dual step residual `‖d^{k+1} - d^k‖₂` (Algorithm 4.1, lines 533–534). -/
noncomputable def dualStepDiffD {m n : ℕ} (s : ℕ → SplitBregmanIterate m n) (k : ℕ) : ℝ :=
  Real.sqrt (∑ p, (splitBregmanD (s (k + 1)) p - splitBregmanD (s k) p) ^ 2)

@[grind =] lemma dualStepDiffD_apply {m n : ℕ} (s : ℕ → SplitBregmanIterate m n) (k : ℕ) :
    dualStepDiffD s k =
      Real.sqrt (∑ p, (splitBregmanD (s (k + 1)) p - splitBregmanD (s k) p) ^ 2) := by rfl

/-- Algorithm 4.1 Stage 1 stopping predicate (`Kmax ≤ k` or minimum dual step residual `≤ ε`). -/
def algo31StoppingPred {m n : ℕ} (Kmax : ℕ) (ε : ℝ) (s : ℕ → SplitBregmanIterate m n)
    (k : ℕ) : Prop :=
  algorithmStoppingPred Kmax ε (dualStepDiffB s) (dualStepDiffC s) (dualStepDiffD s) k

@[simp, grind =] lemma algo31StoppingPred_iff {m n : ℕ} (Kmax : ℕ) (ε : ℝ)
    (s : ℕ → SplitBregmanIterate m n) (k : ℕ) : algo31StoppingPred Kmax ε s k ↔
      Kmax ≤ k ∨ min (min (dualStepDiffB s k) (dualStepDiffC s k)) (dualStepDiffD s k) ≤ ε :=
  algorithmStoppingPred_iff Kmax ε (dualStepDiffB s) (dualStepDiffC s) (dualStepDiffD s) k

private lemma tendsto_sum_univ {α : Type*} [Fintype α] {φ : α → ℕ → ℝ} {L : α → ℝ}
    (hφ : ∀ i, Tendsto (φ i) atTop (𝓝 (L i))) :
    Tendsto (fun k ↦ ∑ i : α, φ i k) atTop (𝓝 (∑ i : α, L i)) := by
  classical
  have hs : ∀ s : Finset α, Tendsto (fun k ↦ ∑ i ∈ s, φ i k) atTop (𝓝 (∑ i ∈ s, L i)) :=
    fun s ↦ by induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hφ a).add ih
  exact hs Finset.univ

private lemma tendsto_sqrt_sum_euc_step_zero {m n N : ℕ}
    {u : ℕ → Fin m × Fin n → EuclideanSpace ℝ (Fin N)}
    {L : Fin m × Fin n → EuclideanSpace ℝ (Fin N)} (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun k ↦ Real.sqrt (∑ p, ‖u (k + 1) p - u k p‖ ^ 2)) atTop (𝓝 0) := by
  have hdiff : Tendsto (fun k ↦ u (k + 1) - u k) atTop (𝓝 0) := by
    simpa only [sub_self] using ((tendsto_add_atTop_iff_nat 1).mpr hu).sub hu
  have hcomp : ∀ (p : Fin m × Fin n) (i : Fin N),
      Tendsto (fun k ↦ ‖(u (k + 1) p - u k p).ofLp i‖ ^ 2) atTop (𝓝 0) := fun p i ↦ by
    have hi : Tendsto (fun k ↦ (u (k + 1) p - u k p).ofLp i) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Pi.sub_apply, PiLp.zero_apply] using
        ((PiLp.continuous_apply 2 _ i).tendsto 0).comp (tendsto_pi_nhds.mp hdiff p)
    simpa only [norm_zero, zero_pow two_ne_zero] using (hi.norm).pow 2
  have hsum : Tendsto (fun k ↦ ∑ p : Fin m × Fin n, ‖u (k + 1) p - u k p‖ ^ 2) atTop (𝓝 0) := by
    have hsum' := tendsto_sum_univ fun p ↦ tendsto_sum_univ fun i ↦ hcomp p i
    simp only [Finset.sum_const_zero] at hsum'
    simpa only [← EuclideanSpace.norm_sq_eq] using hsum'
  simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsum

private lemma tendsto_sqrt_sum_real_step_zero {m n : ℕ}
    {u : ℕ → Fin m × Fin n → ℝ} {L : Fin m × Fin n → ℝ} (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun k ↦ Real.sqrt (∑ p, (u (k + 1) p - u k p) ^ 2)) atTop (𝓝 0) := by
  have hdiff : Tendsto (fun k ↦ u (k + 1) - u k) atTop (𝓝 0) := by
    simpa only [sub_self] using ((tendsto_add_atTop_iff_nat 1).mpr hu).sub hu
  have hsum : Tendsto (fun k ↦ ∑ p : Fin m × Fin n, (u (k + 1) p - u k p) ^ 2) atTop (𝓝 0) := by
    simpa only [Pi.zero_apply, Pi.sub_apply, zero_pow two_ne_zero, Finset.sum_const_zero] using
      tendsto_sum_univ fun p : Fin m × Fin n ↦ (tendsto_pi_nhds.mp hdiff p).pow 2
  simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsum

/-- **Algorithm 4.1 Convergence and Finite-Step Termination**: when `ker(bccb2D kA) = {0}` and
`0 < ε`, from any initial iterate `s₀` (including `algo31InitZero f`), `algo31Iter` converges to
the unique solution `gStar` of Eq. `(3.13)` and a KKT dual triple `(bHat, cHat, dHat)`, all three
dual step residuals vanish, and the stopping criterion triggers in finitely many steps. -/
theorem tendsto_algo31Iter_and_stops {m n : ℕ} [NeZero m] [NeZero n]
    {kA f ω : Fin m × Fin n → ℝ} {α lam γ ι μ₁ μ₂ μ₃ ε : ℝ}
    (hι : 0 ≤ ι) (hα : 0 < α) (hlam : 0 ≤ lam) (hγ : 0 ≤ γ)
    (hω : ∀ p, 0 ≤ ω p ∧ ω p ≤ 1) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃)
    (hinj : Function.Injective (Matrix.bccb2D kA).mulVecLin) (hε : 0 < ε)
    (s₀ : SplitBregmanIterate m n) :
    let s := fun k ↦ algo31Iter kA f ω α lam γ ι μ₁ μ₂ μ₃ k s₀
    let g := fun k ↦ splitBregmanG (s k); let q := fun k ↦ splitBregmanQ (s k)
    let v := fun k ↦ splitBregmanV (s k); let z := fun k ↦ splitBregmanZ (s k)
    let b := fun k ↦ splitBregmanB (s k); let c := fun k ↦ splitBregmanC (s k)
    let d := fun k ↦ splitBregmanD (s k)
    ∃! gStar : Fin m × Fin n → ℝ,
      IsDiscreteSplitSolution (Matrix.bccb2D kA) f ω α lam γ ι
        gStar (discreteHess gStar) (discreteGrad gStar) gStar ∧
      Tendsto (fun k ↦ (g k, q k, v k, z k)) atTop
        (𝓝 (gStar, discreteHess gStar, discreteGrad gStar, gStar)) ∧
      (∃ bHat cHat dHat,
        IsSplitBregmanKKT (Matrix.bccb2D kA) f ω α lam γ ι μ₁ μ₂ μ₃
          gStar (discreteHess gStar) (discreteGrad gStar) gStar bHat cHat dHat ∧
        Tendsto (fun k ↦ (b k, c k, d k)) atTop (𝓝 (bHat, cHat, dHat))) ∧
      Tendsto (dualStepDiffB s) atTop (𝓝 0) ∧ Tendsto (dualStepDiffC s) atTop (𝓝 0) ∧
      Tendsto (dualStepDiffD s) atTop (𝓝 0) ∧
      (∃ k : ℕ, dualStepDiffB s k ≤ ε ∧ dualStepDiffC s k ≤ ε ∧ dualStepDiffD s k ≤ ε ∧
        ∀ Kmax : ℕ, algo31StoppingPred Kmax ε s k) := by
  intro s g q v z b c d
  obtain ⟨gStar, hsol, huniq⟩ := existsUnique_isDiscreteSplitSolution
    (A := Matrix.bccb2D kA) (f := f) (ω := ω) hι hα hlam hγ hω hinj
  have heq : ∀ k, splitBregmanIter (Matrix.bccb2D kA) f ω α lam γ ι μ₁ μ₂ μ₃ k s₀ = s k :=
    fun k ↦ (algo31Iter_eq_splitBregmanIter kA f ω (lam := lam) (γ := γ) (ι := ι)
      hα.le hμ₁.le hμ₂.le hμ₃ k s₀).symm
  have hprim := (tendsto_splitBregmanIter hι hα hlam hγ hω hμ₁ hμ₂ hμ₃ hinj hsol s₀).1
  have hdual := tendsto_dual_splitBregmanIter hι hα hlam hγ hω hμ₁ hμ₂ hμ₃ hinj hsol s₀
  dsimp only at hprim hdual
  simp_rw [heq] at hprim hdual
  obtain ⟨bHat, cHat, dHat, hkkt, hbcd_lim⟩ := hdual
  have hb_lim : Tendsto (fun k ↦ splitBregmanB (s k)) atTop (𝓝 bHat) :=
    (continuous_fst.tendsto _).comp hbcd_lim
  have hc_lim : Tendsto (fun k ↦ splitBregmanC (s k)) atTop (𝓝 cHat) :=
    (continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp hbcd_lim)
  have hd_lim : Tendsto (fun k ↦ splitBregmanD (s k)) atTop (𝓝 dHat) :=
    (continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hbcd_lim)
  have hb_diff : Tendsto (dualStepDiffB s) atTop (𝓝 0) := by
    rw [show dualStepDiffB s =
        fun k ↦ Real.sqrt (∑ p, ‖splitBregmanB (s (k + 1)) p - splitBregmanB (s k) p‖ ^ 2) from
      funext (dualStepDiffB_apply s)]
    have h := tendsto_sqrt_sum_euc_step_zero hb_lim; exact h
  have hc_diff : Tendsto (dualStepDiffC s) atTop (𝓝 0) := by
    rw [show dualStepDiffC s =
        fun k ↦ Real.sqrt (∑ p, ‖splitBregmanC (s (k + 1)) p - splitBregmanC (s k) p‖ ^ 2) from
      funext (dualStepDiffC_apply s)]
    have h := tendsto_sqrt_sum_euc_step_zero hc_lim; exact h
  have hd_diff : Tendsto (dualStepDiffD s) atTop (𝓝 0) := by
    rw [show dualStepDiffD s =
        fun k ↦ Real.sqrt (∑ p, (splitBregmanD (s (k + 1)) p - splitBregmanD (s k) p) ^ 2) from
      funext (dualStepDiffD_apply s)]
    have h := tendsto_sqrt_sum_real_step_zero hd_lim; exact h
  obtain ⟨kStop, hbk, hck, hdk, _, hstop⟩ :=
    exists_algorithmStopping_of_tendsto_zero hε hb_diff hc_diff hd_diff
  exact ⟨gStar, ⟨hsol, hprim, ⟨bHat, cHat, dHat, hkkt, hbcd_lim⟩,
      hb_diff, hc_diff, hd_diff, kStop, hbk, hck, hdk, hstop⟩,
    fun g' ⟨hsol', _⟩ ↦ huniq g' hsol'⟩

end Algorithm31

section Stage2LloydAndPipeline

/-- One Stage 2 1D $K$-means Lloyd centroid update on `S`, preserving empty cluster centers. -/
noncomputable def lloyd1DCentersStep {κ : Type*} {K : ℕ} [NeZero K]
    (S : Finset κ) (gBar : κ → ℝ) (μ : Fin K → ℝ) (c : Fin K) : ℝ :=
  let V := voronoiCluster S (fun k ↦ nearestCenterAssign μ (gBar k))
  if (V c).Nonempty then (V c).centroid ℝ gBar else μ c

@[grind =] lemma lloyd1DCentersStep_apply {κ : Type*} {K : ℕ} [NeZero K]
    (S : Finset κ) (gBar : κ → ℝ) (μ : Fin K → ℝ) (c : Fin K) :
    lloyd1DCentersStep S gBar μ c =
      let V := voronoiCluster S (fun k ↦ nearestCenterAssign μ (gBar k))
      if (V c).Nonempty then (V c).centroid ℝ gBar else μ c := by rfl

/-- One Stage 2 Lloyd step preserves `[a, b]` bounds on cluster centroids. -/
theorem lloyd1DCentersStep_mem_Icc {κ : Type*} {K : ℕ} [NeZero K]
    {S : Finset κ} {gBar : κ → ℝ} {μ : Fin K → ℝ} {a b : ℝ}
    (hg : ∀ k ∈ S, gBar k ∈ Icc a b) (hμ : ∀ c, μ c ∈ Icc a b) (c : Fin K) :
    lloyd1DCentersStep S gBar μ c ∈ Icc a b := by
  rw [lloyd1DCentersStep_apply]; dsimp only
  split_ifs with hne
  · exact centroid_mem_Icc_of_mem_Icc hne fun k hk ↦
      hg k ((mem_voronoiCluster_iff S _ c k).mp hk).1
  · exact hμ c

/-- Monotone `partitionWCSS` descent for one 1D Lloyd update `lloyd1DCentersStep`. -/
theorem lloyd1DCentersStep_wcss_le {κ : Type*} [DecidableEq κ] {K : ℕ} [NeZero K]
    {S : Finset κ} {cluster : Fin K → Finset κ} (hK : IsClusterPartition S Finset.univ cluster)
    (gBar : κ → ℝ) (μ : Fin K → ℝ) :
    let V := voronoiCluster S (fun k ↦ nearestCenterAssign μ (gBar k))
    partitionWCSS Finset.univ V gBar (lloyd1DCentersStep S gBar μ) ≤
      partitionWCSS Finset.univ cluster gBar μ := by
  intro V
  have hle := lloydStep_1d_wcss_le hK gBar μ
  have heq : partitionWCSS Finset.univ V gBar (lloyd1DCentersStep S gBar μ) =
      partitionWCSS Finset.univ V gBar (fun c ↦ (V c).centroid ℝ gBar) := by
    simp only [partitionWCSS_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [lloyd1DCentersStep_apply]; dsimp only
    split_ifs with hne
    · rfl
    · change ¬ (V c).Nonempty at hne
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, clusterWCSS_empty, clusterWCSS_empty]
  exact heq.symm ▸ hle

/-- `L`-step Stage 2 1D Lloyd iteration `(lloyd1DCentersStep S gBar)^[L] μ₀`. -/
noncomputable def lloyd1DCentersIter {κ : Type*} {K : ℕ} [NeZero K]
    (L : ℕ) (S : Finset κ) (gBar : κ → ℝ) (μ₀ : Fin K → ℝ) : Fin K → ℝ :=
  (lloyd1DCentersStep S gBar)^[L] μ₀

@[simp] lemma lloyd1DCentersIter_zero {κ : Type*} {K : ℕ} [NeZero K]
    (S : Finset κ) (gBar : κ → ℝ) (μ₀ : Fin K → ℝ) :
    lloyd1DCentersIter 0 S gBar μ₀ = μ₀ := by rfl

@[simp] lemma lloyd1DCentersIter_succ {κ : Type*} {K : ℕ} [NeZero K]
    (L : ℕ) (S : Finset κ) (gBar : κ → ℝ) (μ₀ : Fin K → ℝ) :
    lloyd1DCentersIter (L + 1) S gBar μ₀ =
      lloyd1DCentersStep S gBar (lloyd1DCentersIter L S gBar μ₀) := by
  rw [lloyd1DCentersIter, Function.iterate_succ_apply', ← lloyd1DCentersIter]

/-- Range invariance `[a, b]` along `lloyd1DCentersIter`. -/
theorem lloyd1DCentersIter_mem_Icc {κ : Type*} {K : ℕ} [NeZero K]
    (L : ℕ) {S : Finset κ} {gBar : κ → ℝ} {μ₀ : Fin K → ℝ} {a b : ℝ}
    (hg : ∀ k ∈ S, gBar k ∈ Icc a b) (hμ₀ : ∀ c, μ₀ c ∈ Icc a b) (c : Fin K) :
    lloyd1DCentersIter L S gBar μ₀ c ∈ Icc a b := by
  induction L generalizing c with
  | zero => exact hμ₀ c
  | succ L ih => rw [lloyd1DCentersIter_succ]; exact lloyd1DCentersStep_mem_Icc hg ih c

/-- Antitonicity of Voronoi `partitionWCSS` along `lloyd1DCentersIter`. -/
theorem antitone_partitionWCSS_lloyd1DCentersIter {κ : Type*} {K : ℕ} [NeZero K]
    (S : Finset κ) (gBar : κ → ℝ) (μ₀ : Fin K → ℝ) :
    Antitone fun L ↦ partitionWCSS Finset.univ
      (voronoiCluster S (fun k ↦ nearestCenterAssign (lloyd1DCentersIter L S gBar μ₀) (gBar k)))
      gBar (lloyd1DCentersIter L S gBar μ₀) := by
  classical
  refine antitone_nat_of_succ_le fun L ↦ ?_
  let μ := lloyd1DCentersIter L S gBar μ₀
  let μ' := lloyd1DCentersStep S gBar μ
  have hre : partitionWCSS Finset.univ
        (voronoiCluster S (fun k ↦ nearestCenterAssign μ' (gBar k))) gBar μ' ≤
      partitionWCSS Finset.univ
        (voronoiCluster S (fun k ↦ nearestCenterAssign μ (gBar k))) gBar μ' := by
    refine partitionWCSS_voronoiCluster_le
      (isClusterPartition_voronoiCluster fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Finset.mem_univ _) gBar μ' fun k _ c _ ↦ ?_
    simpa only [Real.norm_eq_abs, nearestCenterAssign_apply] using
      apply_argminFin_le (fun j ↦ |gBar k - μ' j|) c
  have hstep := lloyd1DCentersStep_wcss_le
    (isClusterPartition_voronoiCluster (S := S) (C := Finset.univ)
      (assign := fun k ↦ nearestCenterAssign μ (gBar k)) fun _ _ ↦ Finset.mem_univ _) gBar μ
  simpa only [lloyd1DCentersIter_succ] using hre.trans hstep

/-- Sorted Stage 2 cluster centers after `L` Lloyd steps on the contrast-stretched image. -/
noncomputable def twoStageCenters {κ : Type*} [Fintype κ] [Nonempty κ]
    {K : ℕ} [NeZero K] (g : κ → ℝ) (μ₀ : Fin K → ℝ) (L : ℕ) : Fin K → ℝ :=
  sortedCentroids
    (lloyd1DCentersIter L Finset.univ (contrastStretch Finset.univ Finset.univ_nonempty g) μ₀)

lemma twoStageCenters_def {κ : Type*} [Fintype κ] [Nonempty κ]
    {K : ℕ} [NeZero K] (g : κ → ℝ) (μ₀ : Fin K → ℝ) (L : ℕ) : twoStageCenters g μ₀ L =
      sortedCentroids (lloyd1DCentersIter L Finset.univ
        (contrastStretch Finset.univ Finset.univ_nonempty g) μ₀) := by rfl

/-- Stage 2 segmentation map combining contrast stretching, `L` Lloyd steps, and midpoint
thresholding (Algorithm 4.1, Step 3). -/
noncomputable def twoStageSegment {κ : Type*} [Fintype κ] [Nonempty κ]
    {K : ℕ} [NeZero K] (g : κ → ℝ) (μ₀ : Fin K → ℝ) (L : ℕ) (x : κ) : Fin K :=
  thresholdSegment (twoStageCenters g μ₀ L) (contrastStretch Finset.univ Finset.univ_nonempty g x)

lemma twoStageSegment_def {κ : Type*} [Fintype κ] [Nonempty κ]
    {K : ℕ} [NeZero K] (g : κ → ℝ) (μ₀ : Fin K → ℝ) (L : ℕ) : twoStageSegment g μ₀ L =
      fun x ↦ thresholdSegment (twoStageCenters g μ₀ L)
        (contrastStretch Finset.univ Finset.univ_nonempty g x) := by rfl

/-- Stage 2 segmentation applied directly to the primal component of a Split Bregman iterate. -/
noncomputable def twoStageSegmentFromIterate {m n K : ℕ} [NeZero m] [NeZero n] [NeZero K]
    (μ₀ : Fin K → ℝ) (L : ℕ) (s : SplitBregmanIterate m n) (x : Fin m × Fin n) : Fin K :=
  twoStageSegment (splitBregmanG s) μ₀ L x

/-- End-to-end Algorithm 4.1 + Stage 2 segmentation pipeline. -/
noncomputable def twoStagePipeline {m n K : ℕ} [NeZero m] [NeZero n] [NeZero K]
    (kA f ω : Fin m × Fin n → ℝ) (α lam γ ι μ₁ μ₂ μ₃ : ℝ)
    (s₀ : SplitBregmanIterate m n) (kStop : ℕ) (μ₀ : Fin K → ℝ) (L : ℕ)
    (x : Fin m × Fin n) : Fin K :=
  twoStageSegmentFromIterate μ₀ L (algo31Iter kA f ω α lam γ ι μ₁ μ₂ μ₃ kStop s₀) x

/-- Disjointness and full coverage of `voronoiCluster Finset.univ (twoStageSegment g μ₀ L)`. -/
theorem isClusterPartition_twoStageSegment {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {K : ℕ} [NeZero K] (g : κ → ℝ) (μ₀ : Fin K → ℝ) (L : ℕ) : IsClusterPartition Finset.univ
      Finset.univ (voronoiCluster Finset.univ (twoStageSegment g μ₀ L)) :=
  isClusterPartition_thresholdSegment Finset.univ _ _

/-- Threshold phase coverage on `Set.univ` for any non-constant image `g`. -/
theorem iUnion_phaseSet_twoStageSegment_eq {κ : Type*} [Fintype κ] [Nonempty κ]
    {K : ℕ} [NeZero K] {g : κ → ℝ} (hnc : imageMin (Finset.univ : Finset κ)
      Finset.univ_nonempty g < imageMax (Finset.univ : Finset κ) Finset.univ_nonempty g)
    (μ₀ : Fin K → ℝ) (L : ℕ) : (⋃ i : Fin K, phaseSet (Set.univ : Set κ)
      (contrastStretch Finset.univ Finset.univ_nonempty g) (twoStageCenters g μ₀ L) i) =
      Set.univ :=
  iUnion_phaseSet_eq Set.univ (twoStageCenters g μ₀ L)
    fun x _ ↦ contrastStretch_mem_Icc hnc (Finset.mem_univ x)

/-- Voronoi equivalence for `twoStageSegment` whenever `twoStageCenters g μ₀ L` is strictly
ordered and `g` is non-constant. -/
theorem twoStageSegment_eq_nearestCenterAssign {κ : Type*} [Fintype κ] [Nonempty κ]
    {K : ℕ} [NeZero K] {g : κ → ℝ} (hnc : imageMin (Finset.univ : Finset κ)
      Finset.univ_nonempty g < imageMax (Finset.univ : Finset κ) Finset.univ_nonempty g)
    {μ₀ : Fin K → ℝ} {L : ℕ} (hstrict : StrictMono (twoStageCenters g μ₀ L)) (x : κ) :
    twoStageSegment g μ₀ L x = nearestCenterAssign (twoStageCenters g μ₀ L)
      (contrastStretch Finset.univ Finset.univ_nonempty g x) :=
  thresholdSegment_eq_nearestCenterAssign hstrict
    (contrastStretch_mem_Icc hnc (Finset.mem_univ x))

end Stage2LloydAndPipeline

section EndToEndWitness

private lemma fin2_eq_one_of_ne_zero {i : Fin 2} (hi : i ≠ 0) : i = 1 :=
  Fin.ext (by have := i.isLt; have h0 : i.val ≠ 0 := fun hv ↦ hi (Fin.ext hv); omega)

private lemma nearestCenterAssign_fin2_eq_zero {μ : Fin 2 → ℝ} {y : ℝ}
    (hlt : |y - μ 0| < |y - μ 1|) : nearestCenterAssign μ y = 0 := by
  by_contra hne
  have hle := apply_argminFin_le (fun j ↦ |y - μ j|) 0
  rw [← nearestCenterAssign_apply μ y, fin2_eq_one_of_ne_zero hne] at hle; linarith

private lemma nearestCenterAssign_fin2_eq_one {μ : Fin 2 → ℝ} {y : ℝ}
    (hlt : |y - μ 1| < |y - μ 0|) : nearestCenterAssign μ y = 1 := by
  by_cases h0 : nearestCenterAssign μ y = 0
  · have hle := apply_argminFin_le (fun j ↦ |y - μ j|) 1
    rw [← nearestCenterAssign_apply μ y, h0] at hle; linarith
  · exact fin2_eq_one_of_ne_zero h0

private lemma thresholdSegment_fin2_lt {ρ : Fin 2 → ℝ} {y : ℝ}
    (hy : y ∈ Icc 0 1) (hlt : y < kmeansThreshold ρ 1) : thresholdSegment ρ y = 0 := by
  obtain ⟨_, hleft⟩ := mem_threshold_Icc_thresholdSegment ρ hy
  by_contra hne
  rcases hleft with h0 | hgt
  · exact hne h0
  · rw [fin2_eq_one_of_ne_zero hne, show (1 : Fin 2).castSucc = 1 from rfl] at hgt; linarith

private lemma thresholdSegment_fin2_gt {ρ : Fin 2 → ℝ} {y : ℝ}
    (hy : y ∈ Icc 0 1) (hlt : kmeansThreshold ρ 1 < y) : thresholdSegment ρ y = 1 := by
  obtain ⟨hmem, _⟩ := mem_threshold_Icc_thresholdSegment ρ hy
  by_cases h0 : thresholdSegment ρ y = 0
  · rw [h0, show (0 : Fin 2).succ = 1 from rfl] at hmem; linarith [hmem.2]
  · exact fin2_eq_one_of_ne_zero h0

/-- **End-to-End Algorithm 4.1 + Stage 2 Non-Vacuity Witness on `Fin 3 × Fin 3`**:
for `f(i, j) = if i = 0 then 0 else 1` and identity blur `A = I`, proves `0 < ω p ≤ 1`,
`ω (0, 0) < 1`, `ω (1, 0) = 1`, Algorithm 4.1 convergence and termination, exact 1-step Lloyd
centroids `![1 / 15, 14 / 15]`, midpoint `1 / 2`, and `segmentationSA = 0`. -/
theorem exists_nontrivial_algo31_end_to_end_witness :
    let kA : Fin 3 × Fin 3 → ℝ := fun p ↦ if p = (0, 0) then 1 else 0
    let truth : Fin 3 × Fin 3 → Fin 2 := fun p ↦ if p.1 = 0 then 0 else 1
    let f : Fin 3 × Fin 3 → ℝ := fun p ↦ if p.1 = 0 then 0 else 1
    let ω := smoothedEdgeIndicator 3 3 1 1 f
    let s := fun k ↦ algo31Iter kA f ω 1 1 1 1 1 1 1 k (algo31InitZero f)
    let gRestored : Fin 3 × Fin 3 → ℝ := fun p ↦
      if p.1 = 0 then (if p.2 = 0 then 0 else 1 / 10) else (if p.2 = 0 then 4 / 5 else 1)
    let μ₀ : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    (∀ p, 0 < ω p ∧ ω p ≤ 1) ∧ ω (0, 0) < 1 ∧ ω (1, 0) = 1 ∧
      (∃! gStar : Fin 3 × Fin 3 → ℝ,
        IsDiscreteSplitSolution (Matrix.bccb2D kA) f ω 1 1 1 1
          gStar (discreteHess gStar) (discreteGrad gStar) gStar ∧
        Tendsto (fun k ↦ (splitBregmanG (s k), splitBregmanQ (s k), splitBregmanV (s k),
          splitBregmanZ (s k))) atTop (𝓝 (gStar, discreteHess gStar, discreteGrad gStar, gStar)) ∧
        (∃ bHat cHat dHat,
          IsSplitBregmanKKT (Matrix.bccb2D kA) f ω 1 1 1 1 1 1 1
            gStar (discreteHess gStar) (discreteGrad gStar) gStar bHat cHat dHat ∧
          Tendsto (fun k ↦ (splitBregmanB (s k), splitBregmanC (s k), splitBregmanD (s k)))
            atTop (𝓝 (bHat, cHat, dHat))) ∧
        ∃ kStop : ℕ, dualStepDiffB s kStop ≤ 1 / 10 ∧ dualStepDiffC s kStop ≤ 1 / 10 ∧
          dualStepDiffD s kStop ≤ 1 / 10 ∧ ∀ Kmax, algo31StoppingPred Kmax (1 / 10) s kStop) ∧
      twoStageCenters gRestored μ₀ 1 = ![1 / 15, 14 / 15] ∧
      kmeansThreshold (twoStageCenters gRestored μ₀ 1) 1 = 1 / 2 ∧
      segmentationSA Finset.univ (twoStageSegment gRestored μ₀ 1) truth = 0 := by
  dsimp only
  set kA : Fin 3 × Fin 3 → ℝ := fun p ↦ if p = (0, 0) then 1 else 0
  set truth : Fin 3 × Fin 3 → Fin 2 := fun p ↦ if p.1 = 0 then 0 else 1
  set f : Fin 3 × Fin 3 → ℝ := fun p ↦ if p.1 = 0 then 0 else 1
  set ω := smoothedEdgeIndicator 3 3 1 1 f
  set fσ := gaussianSmoothedImage 3 3 1 f
  set K := periodicGaussianKernel 3 3 1
  have hω_bounds : ∀ p, 0 < ω p ∧ ω p ≤ 1 := fun p ↦
    ⟨smoothedEdgeIndicator_pos zero_le_one f p, smoothedEdgeIndicator_le_one zero_le_one f p⟩
  have hK_sym : ∀ j : Fin 3, K (1, j) = K (2, j) := fun j ↦ by
    have hc : periodicCoordSq 3 1 = periodicCoordSq 3 2 := by decide
    simp only [K, periodicGaussianKernel_apply, periodicGaussianUnnorm_apply, hc]
  have hf_sum : ∀ i j : Fin 3, fσ (i, j) = ∑ q : Fin 3 × Fin 3, K q * f (i - q.1, j - q.2) :=
    fun i j ↦ Matrix.circConv2D_apply K f (i, j)
  have hfσ_eq : ∀ j : Fin 3, fσ (1, j) = fσ (2, j) := fun j ↦ by
    rw [hf_sum, hf_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hsub : (1 : Fin 3) - 0 ≠ 0 ∧ (1 : Fin 3) - 1 = 0 ∧ (1 : Fin 3) - 2 ≠ 0 ∧
        (2 : Fin 3) - 0 ≠ 0 ∧ (2 : Fin 3) - 1 ≠ 0 ∧ (2 : Fin 3) - 2 = 0 := by decide
    simp only [Fin.sum_univ_three, f, hsub, ↓reduceIte, mul_one, mul_zero, add_zero, hK_sym]
  have hfσ_row1_const : fσ (1, 1) = fσ (1, 0) := by rw [hf_sum, hf_sum]
  have hgrad10_zero : discreteGrad fσ (1, 0) = 0 := by
    ext l; fin_cases l
    · simp [discreteGrad_apply, gradCompMat_zero, bccb2D_dxPosKernel_mulVec,
        show ((1 : Fin 3) + 1) = 2 by decide, hfσ_eq 0]
    · simp [discreteGrad_apply, gradCompMat_one, bccb2D_dyPosKernel_mulVec,
        show ((0 : Fin 3) + 1) = 1 by decide, hfσ_row1_const]
  have hω10 : ω (1, 0) = 1 := by
    dsimp only [ω]; rw [smoothedEdgeIndicator_apply]
    exact edgeIndicatorWeight_of_eq_zero 1
      (by change ‖discreteGrad fσ (1, 0)‖ ^ 2 = 0; rw [hgrad10_zero, norm_zero, sq_eq_zero_iff])
  have hK_lt : ∀ j : Fin 3, K (1, j) < K (0, j) := fun j ↦ by
    dsimp only [K]; rw [periodicGaussianKernel_apply, periodicGaussianKernel_apply,
      div_lt_div_iff_of_pos_right (sum_periodicGaussianUnnorm_pos 3 3 1),
      periodicGaussianUnnorm_apply, periodicGaussianUnnorm_apply, Real.exp_lt_exp]
    have hc : periodicCoordSq 3 0 = 0 ∧ periodicCoordSq 3 1 = 1 := by decide
    rw [hc.1, hc.2]; push_cast; linarith
  have hfσ_lt : fσ (0, 0) < fσ (1, 0) := by
    rw [hf_sum, hf_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hsub : (0 : Fin 3) - 0 = 0 ∧ (0 : Fin 3) - 1 ≠ 0 ∧ (0 : Fin 3) - 2 ≠ 0 ∧
        (1 : Fin 3) - 0 ≠ 0 ∧ (1 : Fin 3) - 1 = 0 ∧ (1 : Fin 3) - 2 ≠ 0 := by decide
    simp only [Fin.sum_univ_three, f, hsub, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add,
      hK_sym]
    linarith [hK_sym 0, hK_sym 1, hK_sym 2, hK_lt 0, hK_lt 1, hK_lt 2]
  have hgrad00_ne : discreteGrad fσ (0, 0) ≠ 0 := by
    intro h0
    have h0' := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0
    simp only [discreteGrad_apply, gradCompMat_zero, bccb2D_dxPosKernel_mulVec, zero_add,
      PiLp.zero_apply, sub_eq_zero] at h0'
    linarith
  have hω00 : ω (0, 0) < 1 := smoothedEdgeIndicator_lt_one one_pos hgrad00_ne
  have hinj : Function.Injective (Matrix.bccb2D kA).mulVecLin := fun u v huv ↦ by
    simpa [kA, bccb2D_delta_eq_one] using huv
  obtain ⟨gStar, ⟨hsol, hprim, hdual, _, _, _, kStop, hbk, hck, hdk, hstop⟩, _⟩ :=
    tendsto_algo31Iter_and_stops (kA := kA) (f := f) (ω := ω) zero_le_one one_pos
      zero_le_one zero_le_one (fun p ↦ ⟨(hω_bounds p).1.le, (hω_bounds p).2⟩)
      one_pos one_pos one_pos hinj (by norm_num : (0 : ℝ) < 1 / 10) (algo31InitZero f)
  obtain ⟨gStar', _, huniq'⟩ := existsUnique_isDiscreteSplitSolution
    (A := Matrix.bccb2D kA) (f := f) (ω := ω) zero_le_one one_pos zero_le_one zero_le_one
    (fun p ↦ ⟨(hω_bounds p).1.le, (hω_bounds p).2⟩) hinj
  set gRestored : Fin 3 × Fin 3 → ℝ := fun p ↦
    if p.1 = 0 then (if p.2 = 0 then 0 else 1 / 10) else (if p.2 = 0 then 4 / 5 else 1)
  set μ₀ : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  have hgR_mem : ∀ p, gRestored p ∈ Icc 0 1 := fun p ↦ by
    dsimp only [gRestored]; split_ifs <;> norm_num
  have hgR_min : imageMin Finset.univ Finset.univ_nonempty gRestored = 0 := by
    have hle : imageMin Finset.univ Finset.univ_nonempty gRestored ≤ 0 := by
      simpa [gRestored] using
        imageMin_le Finset.univ Finset.univ_nonempty gRestored (Finset.mem_univ (0, 0))
    refine le_antisymm hle ?_
    rw [imageMin_apply]; exact Finset.le_inf' _ _ fun p _ ↦ (hgR_mem p).1
  have hgR_max : imageMax Finset.univ Finset.univ_nonempty gRestored = 1 := by
    have hge : 1 ≤ imageMax Finset.univ Finset.univ_nonempty gRestored := by
      simpa [gRestored] using
        le_imageMax Finset.univ Finset.univ_nonempty gRestored (Finset.mem_univ (1, 1))
    refine le_antisymm ?_ hge
    rw [imageMax_apply]; exact Finset.sup'_le _ _ fun p _ ↦ (hgR_mem p).2
  have hcs_eq : contrastStretch Finset.univ Finset.univ_nonempty gRestored = gRestored := by
    ext p; simp only [contrastStretch_apply, hgR_min, hgR_max, sub_zero, div_one]
  let assign := fun p ↦ nearestCenterAssign μ₀ (gRestored p)
  have hassign0 : ∀ p : Fin 3 × Fin 3, p.1 = 0 → assign p = 0 := fun p hp ↦ by
    refine nearestCenterAssign_fin2_eq_zero ?_
    dsimp only [gRestored, μ₀]; simp only [hp, ↓reduceIte]; split_ifs <;> norm_num
  have hassign1 : ∀ p : Fin 3 × Fin 3, p.1 ≠ 0 → assign p = 1 := fun p hp ↦ by
    refine nearestCenterAssign_fin2_eq_one ?_
    dsimp only [gRestored, μ₀]; simp only [hp, ↓reduceIte]; split_ifs <;> norm_num
  let V := voronoiCluster (Finset.univ : Finset (Fin 3 × Fin 3)) assign
  have hV0 : V 0 = {(0, 0), (0, 1), (0, 2)} := by
    have hf : V 0 = Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 = 0 := by
      ext p; rw [mem_voronoiCluster_iff, Finset.mem_filter]
      by_cases hp : p.1 = 0 <;> simp [hp, hassign0, hassign1]
    rw [hf]; decide
  have hV1 : V 1 = {(1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)} := by
    have hf : V 1 = Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 ≠ 0 := by
      ext p; rw [mem_voronoiCluster_iff, Finset.mem_filter]
      by_cases hp : p.1 = 0 <;> simp [hp, hassign0, hassign1]
    rw [hf]; decide
  have hc0 : (V 0).centroid ℝ gRestored = 1 / 15 := by
    have hc := (V 0).centroid_vsub_eq_smul_sum_vsub ℝ (p := gRestored)
      ⟨(0, 0), by rw [hV0]; simp⟩ (0 : ℝ)
    simp only [vsub_eq_sub, sub_zero, smul_eq_mul, inv_mul_eq_div] at hc
    have hcard : (V 0).card = 3 := by rw [hV0]; decide
    have hsum : ∑ p ∈ V 0, gRestored p = 1 / 5 := by
      rw [hV0]; simp [Finset.sum_insert, gRestored]; norm_num
    rw [hc, hcard, hsum]; norm_num
  have hc1 : (V 1).centroid ℝ gRestored = 14 / 15 := by
    have hc := (V 1).centroid_vsub_eq_smul_sum_vsub ℝ (p := gRestored)
      ⟨(1, 0), by rw [hV1]; simp⟩ (0 : ℝ)
    simp only [vsub_eq_sub, sub_zero, smul_eq_mul, inv_mul_eq_div] at hc
    have hcard : (V 1).card = 6 := by rw [hV1]; decide
    have hsum : ∑ p ∈ V 1, gRestored p = 28 / 5 := by
      rw [hV1]; simp [Finset.sum_insert, gRestored]; norm_num
    rw [hc, hcard, hsum]; norm_num
  have hstep1 : lloyd1DCentersIter 1 Finset.univ gRestored μ₀ = ![1 / 15, 14 / 15] := by
    have hV0_ne : (V 0).Nonempty := ⟨(0, 0), by rw [hV0]; simp⟩
    have hV1_ne : (V 1).Nonempty := ⟨(1, 0), by rw [hV1]; simp⟩
    ext i; rw [lloyd1DCentersIter_succ, lloyd1DCentersIter_zero, lloyd1DCentersStep_apply]
    dsimp only; change (if (V i).Nonempty then (V i).centroid ℝ gRestored else μ₀ i) = _
    fin_cases i
    · split_ifs with h
      · simp [hc0]
      · exact absurd hV0_ne h
    · split_ifs with h
      · simp [hc1]
      · exact absurd hV1_ne h
  have hcenters : twoStageCenters gRestored μ₀ 1 = ![1 / 15, 14 / 15] := by
    rw [twoStageCenters_def, hcs_eq, hstep1]
    set ρ : Fin 2 → ℝ := ![1 / 15, 14 / 15]
    have hm := monotone_sortedCentroids ρ (by decide : (0 : Fin 2) ≤ 1)
    have hne : Tuple.sort ρ 0 ≠ Tuple.sort ρ 1 := (Tuple.sort ρ).injective.ne (by decide)
    have hs0 : Tuple.sort ρ 0 = 0 := by
      by_contra h0; have h01 := fin2_eq_one_of_ne_zero h0
      have h10 : Tuple.sort ρ 1 = 0 := by
        by_contra h1; exact hne (h01.trans (fin2_eq_one_of_ne_zero h1).symm)
      rw [sortedCentroids_apply, sortedCentroids_apply, h01, h10] at hm; norm_num [ρ] at hm
    have hs1 : Tuple.sort ρ 1 = 1 := fin2_eq_one_of_ne_zero fun h1 ↦ hne (hs0.trans h1.symm)
    ext i; fin_cases i
    · change sortedCentroids ρ 0 = ![1 / 15, 14 / 15] 0; rw [sortedCentroids_apply, hs0]
    · change sortedCentroids ρ 1 = ![1 / 15, 14 / 15] 1; rw [sortedCentroids_apply, hs1]
  have hthresh : kmeansThreshold (twoStageCenters gRestored μ₀ 1) 1 = 1 / 2 := by
    rw [hcenters, kmeansThreshold_interior _ (by decide) (by decide)]; norm_num
  have hsa : segmentationSA Finset.univ (twoStageSegment gRestored μ₀ 1) truth = 0 := by
    refine (segmentationSA_eq_zero_iff Finset.univ_nonempty _ _).mpr fun p _ ↦ ?_
    rw [twoStageSegment_def]; dsimp only; rw [hcs_eq]
    by_cases hp : p.1 = 0
    · have hlt : gRestored p < kmeansThreshold (twoStageCenters gRestored μ₀ 1) 1 := by
        rw [hthresh]; dsimp only [gRestored]; simp only [hp, ↓reduceIte]; split_ifs <;> norm_num
      rw [thresholdSegment_fin2_lt (hgR_mem p) hlt]; simp [truth, hp]
    · have hlt : kmeansThreshold (twoStageCenters gRestored μ₀ 1) 1 < gRestored p := by
        rw [hthresh]; dsimp only [gRestored]; simp only [hp, ↓reduceIte]; split_ifs <;> norm_num
      rw [thresholdSegment_fin2_gt (hgR_mem p) hlt]; simp [truth, hp]
  exact ⟨hω_bounds, hω00, hω10,
    ⟨gStar, ⟨hsol, hprim, hdual, kStop, hbk, hck, hdk, hstop⟩,
      fun g' ⟨hsol', _⟩ ↦ (huniq' g' hsol').trans (huniq' gStar hsol).symm⟩,
    hcenters, hthresh, hsa⟩

end EndToEndWitness

end Papers.arxiv_1605_09116
