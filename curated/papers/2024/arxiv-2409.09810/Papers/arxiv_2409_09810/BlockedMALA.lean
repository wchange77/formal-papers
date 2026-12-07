module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Flock, Shuigen Liu, Yiqiu Dong, Xin
   T. Tong, "Local MALA-within-Gibbs for Bayesian Image Deblurring with Total Variation Prior",
   arXiv:2409.09810, https://arxiv.org/abs/2409.09810, DOI: https://doi.org/10.1137/24m1694781.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.HMC
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2409_09810.BlockPartition
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Independence.InfinitePi
public import TauCeti.Probability.Kernel.Composition.Power

/-!
# Blocked MALA-within-Gibbs Kernels, Step Maps, and Stationarity

Single-block and full-sweep Metropolis-Adjusted Langevin-within-Gibbs (MLwG) transition kernels,
deterministic noise-driven step maps, exact bridges to `ProbabilityTheory.mhAcceptProb` and
`ProbabilityTheory.malaBoltzmannKernel`, and Boltzmann stationarity on `m × m` block partitions of
`EuclideanSpace ℝ (Fin n × Fin n)`.

## Main declarations

* `Papers.«arxiv-2409.09810».blockPotential`, `Papers.«arxiv-2409.09810».blockGrad`,
  `Papers.«arxiv-2409.09810».gradient_blockPotential`: conditional block potential `w ↦ V(x_{← w})`
  and block gradient `imageBlock hm i (∇ V x)`.
* `Papers.«arxiv-2409.09810».mlwgProposal`, `Papers.«arxiv-2409.09810».mlwgLogAcceptRatio`,
  `Papers.«arxiv-2409.09810».mlwgAcceptProb`: Langevin block proposal candidate, log-acceptance
  ratio, acceptance probability, and exact identity
  `Papers.«arxiv-2409.09810».toReal_mhAcceptProb_blockPotential_eq_mlwgAcceptProb`.
* `Papers.«arxiv-2409.09810».mlwgBlockStep`, `Papers.«arxiv-2409.09810».mlwgBlockKernel`:
  single-block deterministic step map and Markov kernel, pushforward equivalence with
  `ProbabilityTheory.malaBoltzmannKernel`, reversibility, and invariance for
  `ProbabilityTheory.normalizedDensityMeasure`.
* `Papers.«arxiv-2409.09810».mlwgListKernel`, `Papers.«arxiv-2409.09810».mlwgCycleKernel`,
  `Papers.«arxiv-2409.09810».mlwgListStep`, `Papers.«arxiv-2409.09810».mlwgCycleIter`:
  sequential multi-block and full-cycle kernels and i.i.d.-stream trajectories with Markov and
  stationarity theorems.

## Source correspondence

* `arXiv:2409.09810` (`final.tex`), Section 2.2 (`\label{sec:MLwG_not_alg}`, lines 321–400):
  cycle chain `\label{eq:mlwg_states}`, single-block Metropolis–Hastings acceptance probability
  `\label{eq:ac_rate}`, MALA block proposal density `\label{eq:MALA_prop_dens}`, Langevin block
  candidate `\label{eq:MALA_proposal}`, and sequential blocked MLwG sampler `\label{alg:MLwG}`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Gradient InnerProductSpace Matrix

namespace Papers.arxiv_2409_09810

local notation:max "GridSpace " k:max => EuclideanSpace ℝ (Fin k × Fin k)

section BlockPotentialAndProposal

variable {n m : ℕ}

/-- Conditional potential on block `i` at ambient image `x`, mapping `w` to
`V (updateImageBlock hm i x w)`. -/
noncomputable def blockPotential (hm : m ∣ n) (V : GridSpace n → ℝ)
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (w : GridSpace m) : ℝ :=
  V (updateImageBlock hm i x w)

/-- Unapplied defining formula for `blockPotential`. -/
theorem blockPotential_def (hm : m ∣ n) (V : GridSpace n → ℝ)
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) :
    blockPotential hm V i x = fun w ↦ V (updateImageBlock hm i x w) := by rfl

@[simp, grind =] theorem blockPotential_apply (hm : m ∣ n) (V : GridSpace n → ℝ)
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (w : GridSpace m) :
    blockPotential hm V i x w = V (updateImageBlock hm i x w) := by rfl

/-- Replacing block `i` of `x` does not alter `blockPotential hm V i`. -/
@[simp] theorem blockPotential_updateImageBlock_same (hm : m ∣ n) (V : GridSpace n → ℝ)
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (z : GridSpace m) :
    blockPotential hm V i (updateImageBlock hm i x z) = blockPotential hm V i x := by
  ext w; simp

private lemma continuous_uncurry_updateImageBlock (hm : m ∣ n) (i : Fin (n / m) × Fin (n / m)) :
    Continuous (fun p : GridSpace n × GridSpace m ↦ updateImageBlock hm i p.1 p.2) := by
  simp only [updateImageBlock_def]; fun_prop

/-- Measurability of `blockPotential` when `V` is measurable. -/
theorem measurable_blockPotential (hm : m ∣ n) {V : GridSpace n → ℝ} (hV : Measurable V)
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) : Measurable (blockPotential hm V i x) :=
  hV.comp ((continuous_uncurry_updateImageBlock hm i).measurable.comp
    (measurable_const.prodMk measurable_id))

/-- Block-projected Euclidean gradient `imageBlock hm i (∇ V x)` on block `i`. -/
noncomputable def blockGrad (hm : m ∣ n) (V : GridSpace n → ℝ)
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) : GridSpace m :=
  imageBlock hm i (∇ V x)

/-- Defining formula for `blockGrad`. -/
theorem blockGrad_def (hm : m ∣ n) (V : GridSpace n → ℝ)
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) :
    blockGrad hm V i x = imageBlock hm i (∇ V x) := by rfl

@[simp, grind =] theorem blockGrad_apply (hm : m ∣ n) (V : GridSpace n → ℝ)
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (u : Fin m × Fin m) :
    (blockGrad hm V i x).ofLp u = (∇ V x).ofLp (blockPixelEquiv hm (i, u)) := by
  rw [blockGrad_def, imageBlock_apply]

private lemma hasFDerivAt_updateImageBlock (hm : m ∣ n) (i : Fin (n / m) × Fin (n / m))
    (x : GridSpace n) (w : GridSpace m) :
    HasFDerivAt (updateImageBlock hm i x) (embedImageBlock hm i) w := by
  have heq : updateImageBlock hm i x =
      fun z ↦ (x - embedImageBlock hm i (imageBlock hm i x)) + embedImageBlock hm i z := by
    ext z p; simp only [updateImageBlock_def, map_sub]; abel_nf
  rw [heq]
  simpa using ((embedImageBlock hm i).hasFDerivAt (x := w)).const_add
    (x - embedImageBlock hm i (imageBlock hm i x))

/-- Pointwise gradient derivative of `blockPotential` at `w`. -/
theorem hasGradientAt_blockPotential (hm : m ∣ n) {V : GridSpace n → ℝ}
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (w : GridSpace m)
    (hV : DifferentiableAt ℝ V (updateImageBlock hm i x w)) :
    HasGradientAt (blockPotential hm V i x)
      (imageBlock hm i (∇ V (updateImageBlock hm i x w))) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasGradientAt_iff_hasFDerivAt.mp hV.hasGradientAt).comp w
    (hasFDerivAt_updateImageBlock hm i x w)).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    inner_embedImageBlock_right]

/-- Euclidean gradient of `blockPotential hm V i x` at `w`. -/
theorem gradient_blockPotential (hm : m ∣ n) {V : GridSpace n → ℝ}
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (w : GridSpace m)
    (hV : DifferentiableAt ℝ V (updateImageBlock hm i x w)) :
    ∇ (blockPotential hm V i x) w = imageBlock hm i (∇ V (updateImageBlock hm i x w)) :=
  (hasGradientAt_blockPotential hm i x w hV).gradient

/-- Langevin block proposal candidate `x_i - τ ∇_i V(x) + √(2τ) ξ` on block `i`. -/
noncomputable def mlwgProposal (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (ξ : GridSpace m) : GridSpace m :=
  imageBlock hm i x - τ • imageBlock hm i (∇ V x) + Real.sqrt (2 * τ) • ξ

/-- Defining formula for `mlwgProposal`. -/
theorem mlwgProposal_def (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (ξ : GridSpace m) :
    mlwgProposal hm V τ i x ξ =
      imageBlock hm i x - τ • imageBlock hm i (∇ V x) + Real.sqrt (2 * τ) • ξ := by rfl

/-- Identification of `mlwgProposal` with `ProbabilityTheory.malaDriftMean` at `δ = √(2τ)`. -/
theorem mlwgProposal_eq_malaDriftMean_add (hm : m ∣ n) (V : GridSpace n → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (ξ : GridSpace m) :
    mlwgProposal hm V τ i x ξ =
      malaDriftMean (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ)
        (fun w ↦ imageBlock hm i (∇ V (updateImageBlock hm i x w)))
        (Real.sqrt (2 * τ)) (imageBlock hm i x) + Real.sqrt (2 * τ) • ξ := by
  have hsq : Real.sqrt (2 * τ) ^ 2 / 2 = τ := by rw [Real.sq_sqrt (by positivity)]; ring
  rw [mlwgProposal_def, malaDriftMean_def, hsq]
  simp

/-- Joint measurability of `mlwgProposal` in `(x, ξ)` when `∇ V` is measurable. -/
theorem measurable_uncurry_mlwgProposal (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hGradV : Measurable (∇ V)) (τ : ℝ) (i : Fin (n / m) × Fin (n / m)) :
    Measurable (fun p : GridSpace n × GridSpace m ↦ mlwgProposal hm V τ i p.1 p.2) := by
  refine (((imageBlock hm i).continuous.measurable.comp measurable_fst).sub ?_).add
    (measurable_snd.const_smul (Real.sqrt (2 * τ)))
  exact (((imageBlock hm i).continuous.measurable.comp hGradV).comp measurable_fst).const_smul τ

/-- Measurability of `mlwgProposal hm V τ i x` in `ξ` at fixed `x`. -/
theorem measurable_mlwgProposal (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) : Measurable (mlwgProposal hm V τ i x) := by
  rw [funext (mlwgProposal_def hm V τ i x)]; fun_prop

/-- Pushing forward `stdGaussian` along `mlwgProposal` (`0 < τ`) yields the MALA proposal density
measure. -/
theorem map_mlwgProposal_stdGaussian_eq_withDensity (hm : m ∣ n) (V : GridSpace n → ℝ)
    {τ : ℝ} (hτ : 0 < τ) (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) :
    (stdGaussian (GridSpace m)).map (mlwgProposal hm V τ i x) =
      volume.withDensity
        (malaProposalDensity (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ)
          (fun w ↦ imageBlock hm i (∇ V (updateImageBlock hm i x w)))
          (Real.sqrt (2 * τ)) (imageBlock hm i x)) := by
  let M : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ := 1
  let g := fun w ↦ imageBlock hm i (∇ V (updateImageBlock hm i x w))
  let δ := Real.sqrt (2 * τ)
  have hδ : δ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hfun : mlwgProposal hm V τ i x =
      fun ξ ↦ malaDriftMean M g δ (imageBlock hm i x) + δ • ξ := by
    ext ξ u; exact congrArg (fun v ↦ v.ofLp u) (mlwgProposal_eq_malaDriftMean_add hm V hτ.le i x ξ)
  have hS : (δ ^ 2 • M⁻¹).PosDef := by
    simpa [M] using (Matrix.PosDef.one (n := Fin m × Fin m) (R := ℝ)).smul (sq_pos_of_ne_zero hδ)
  rw [← multivariateGaussian_zero_one, hfun,
    TauCeti.Probability.map_add_smul_multivariateGaussian 0 Matrix.PosDef.one.posSemidef
      (malaDriftMean M g δ (imageBlock hm i x)) δ,
    smul_zero, add_zero]
  have hcov : δ ^ 2 • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ) = δ ^ 2 • M⁻¹ := by simp [M]
  rw [hcov, TauCeti.Probability.multivariateGaussian_eq_withDensity hS]; rfl

/-- Log-acceptance ratio for a single-block MLwG proposal `z` from state `x` on block `i`. -/
noncomputable def mlwgLogAcceptRatio (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (z : GridSpace m) : ℝ :=
  V x - V (updateImageBlock hm i x z) -
    ‖imageBlock hm i x - z + τ • imageBlock hm i (∇ V (updateImageBlock hm i x z))‖ ^ 2 / (4 * τ) +
    ‖z - imageBlock hm i x + τ • imageBlock hm i (∇ V x)‖ ^ 2 / (4 * τ)

/-- Defining formula for `mlwgLogAcceptRatio`. -/
theorem mlwgLogAcceptRatio_def (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (z : GridSpace m) :
    mlwgLogAcceptRatio hm V τ i x z =
      V x - V (updateImageBlock hm i x z) -
        ‖imageBlock hm i x - z + τ • imageBlock hm i (∇ V (updateImageBlock hm i x z))‖ ^ 2 /
          (4 * τ) +
        ‖z - imageBlock hm i x + τ • imageBlock hm i (∇ V x)‖ ^ 2 / (4 * τ) := by rfl

/-- At `z = imageBlock hm i x`, `mlwgLogAcceptRatio` vanishes identically. -/
@[simp, grind =] theorem mlwgLogAcceptRatio_self (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) :
    mlwgLogAcceptRatio hm V τ i x (imageBlock hm i x) = 0 := by
  simp only [mlwgLogAcceptRatio_def, updateImageBlock_imageBlock_self, sub_self, zero_add]; ring

/-- Joint measurability of `mlwgLogAcceptRatio` in `(x, z)` when `V` and `∇ V` are measurable. -/
theorem measurable_uncurry_mlwgLogAcceptRatio (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) (τ : ℝ) (i : Fin (n / m) × Fin (n / m)) :
    Measurable (fun p : GridSpace n × GridSpace m ↦ mlwgLogAcceptRatio hm V τ i p.1 p.2) := by
  have hupd : Measurable (fun p : GridSpace n × GridSpace m ↦ updateImageBlock hm i p.1 p.2) :=
    (continuous_uncurry_updateImageBlock hm i).measurable
  have hxi : Measurable (fun p : GridSpace n × GridSpace m ↦ imageBlock hm i p.1) :=
    (imageBlock hm i).continuous.measurable.comp measurable_fst
  have hgx : Measurable (fun p : GridSpace n × GridSpace m ↦ imageBlock hm i (∇ V p.1)) :=
    ((imageBlock hm i).continuous.measurable.comp hGradV).comp measurable_fst
  have hgz : Measurable (fun p : GridSpace n × GridSpace m ↦
      imageBlock hm i (∇ V (updateImageBlock hm i p.1 p.2))) :=
    ((imageBlock hm i).continuous.measurable.comp hGradV).comp hupd
  exact (((hV.comp measurable_fst).sub (hV.comp hupd)).sub
    (((((hxi.sub measurable_snd).add (hgz.const_smul τ)).norm).pow_const 2).div_const (4 * τ))).add
    (((((measurable_snd.sub hxi).add (hgx.const_smul τ)).norm).pow_const 2).div_const (4 * τ))

/-- Acceptance probability `min 1 (exp (mlwgLogAcceptRatio hm V τ i x z))` for a single-block MLwG
step. -/
noncomputable def mlwgAcceptProb (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (z : GridSpace m) : ℝ :=
  min 1 (Real.exp (mlwgLogAcceptRatio hm V τ i x z))

/-- Defining formula for `mlwgAcceptProb`. -/
theorem mlwgAcceptProb_def (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (z : GridSpace m) :
    mlwgAcceptProb hm V τ i x z = min 1 (Real.exp (mlwgLogAcceptRatio hm V τ i x z)) := by rfl

/-- Strict positivity of `mlwgAcceptProb` everywhere. -/
theorem mlwgAcceptProb_pos (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (z : GridSpace m) :
    0 < mlwgAcceptProb hm V τ i x z := lt_min zero_lt_one (Real.exp_pos _)

/-- Nonnegativity of `mlwgAcceptProb` everywhere. -/
theorem mlwgAcceptProb_nonneg (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (z : GridSpace m) :
    0 ≤ mlwgAcceptProb hm V τ i x z := (mlwgAcceptProb_pos hm V τ i x z).le

/-- Upper bound `mlwgAcceptProb ≤ 1` everywhere. -/
theorem mlwgAcceptProb_le_one (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (z : GridSpace m) :
    mlwgAcceptProb hm V τ i x z ≤ 1 := min_le_left 1 _

/-- Self-proposals `z = imageBlock hm i x` have acceptance probability `1`. -/
@[simp, grind =] theorem mlwgAcceptProb_self (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) :
    mlwgAcceptProb hm V τ i x (imageBlock hm i x) = 1 := by simp [mlwgAcceptProb_def]

/-- Joint measurability of `mlwgAcceptProb` in `(x, z)` when `V` and `∇ V` are measurable. -/
theorem measurable_uncurry_mlwgAcceptProb (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) (τ : ℝ) (i : Fin (n / m) × Fin (n / m)) :
    Measurable (fun p : GridSpace n × GridSpace m ↦ mlwgAcceptProb hm V τ i p.1 p.2) :=
  measurable_const.min
    (Real.measurable_exp.comp (measurable_uncurry_mlwgLogAcceptRatio hm hV hGradV τ i))

private lemma smul_one_inv_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix ι ι ℝ))⁻¹ = c⁻¹ • (1 : Matrix ι ι ℝ) :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, Matrix.one_mul]

/-- Exact `ℝ≥0∞` identity bridging `ProbabilityTheory.mhAcceptProb` for the block Boltzmann density
and MALA proposal density at `δ = √(2τ)` (`0 < τ`) with `mlwgAcceptProb`. -/
theorem mhAcceptProb_blockPotential_eq_ofReal_mlwgAcceptProb (hm : m ∣ n) (V : GridSpace n → ℝ)
    {τ : ℝ} (hτ : 0 < τ) (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (z : GridSpace m) :
    mhAcceptProb (hmcBoltzmannDensity (blockPotential hm V i x))
        (malaProposalDensity (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ)
          (fun w ↦ imageBlock hm i (∇ V (updateImageBlock hm i x w))) (Real.sqrt (2 * τ)))
        (imageBlock hm i x) z =
      ENNReal.ofReal (mlwgAcceptProb hm V τ i x z) := by
  let M : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ := 1
  let g := fun w ↦ imageBlock hm i (∇ V (updateImageBlock hm i x w))
  let δ := Real.sqrt (2 * τ)
  have h2τ : (2 * τ : ℝ) ≠ 0 := by positivity
  have hδ2 : δ ^ 2 = 2 * τ := Real.sq_sqrt (by positivity)
  let S : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ := δ ^ 2 • M⁻¹
  have hS_eq : S = (2 * τ) • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ) := by simp [S, M, hδ2]
  have hdetS : 0 < S.det := by
    rw [hS_eq]
    exact ((Matrix.PosDef.one (n := Fin m × Fin m) (R := ℝ)).smul (by positivity)).det_pos
  let C : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin m × Fin m) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hdetS _)
  have hquad : ∀ u : GridSpace m,
      -⟪u, S⁻¹.toEuclideanLin u⟫_ℝ / 2 = -‖u‖ ^ 2 / (4 * τ) := fun u ↦ by
    rw [hS_eq, smul_one_inv_eq h2τ, map_smul Matrix.toEuclideanLin, LinearMap.smul_apply,
      Matrix.toLpLin_one, LinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [h2τ]; ring
  have hq : ∀ w w', malaProposalDensity M g δ w w' =
      ENNReal.ofReal (C * Real.exp (-‖w' - (w - τ • g w)‖ ^ 2 / (4 * τ))) := fun w w' ↦ by
    have hmean : malaDriftMean M g δ w = w - τ • g w := by
      simp [malaDriftMean_def, M, hδ2, div_eq_mul_inv]; ring_nf
    rw [malaProposalDensity_def,
      congrFun (TauCeti.Probability.multivariateGaussianPDF_def (malaDriftMean M g δ w) S) w',
      congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def (malaDriftMean M g δ w) S) w']
    change ENNReal.ofReal (C * Real.exp (-⟪w' - malaDriftMean M g δ w,
      S⁻¹.toEuclideanLin (w' - malaDriftMean M g δ w)⟫_ℝ / 2)) = _
    rw [hquad, hmean]
  let w := imageBlock hm i x
  have hpos : ∀ a b, 0 < Real.exp (-blockPotential hm V i x a) *
      (C * Real.exp (-‖b - (a - τ • g a)‖ ^ 2 / (4 * τ))) :=
    fun _ _ ↦ mul_pos (Real.exp_pos _) (mul_pos hC (Real.exp_pos _))
  have hflux : ∀ a b,
      hmcBoltzmannDensity (blockPotential hm V i x) a * malaProposalDensity M g δ a b =
        ENNReal.ofReal (Real.exp (-blockPotential hm V i x a) *
          (C * Real.exp (-‖b - (a - τ • g a)‖ ^ 2 / (4 * τ)))) := fun a b ↦ by
    rw [hmcBoltzmannDensity_def, hq a b, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hden0 :
      hmcBoltzmannDensity (blockPotential hm V i x) w * malaProposalDensity M g δ w z ≠ 0 := by
    rw [hflux w z]; exact ENNReal.ofReal_ne_zero_iff.mpr (hpos w z)
  rw [mhAcceptProb_of_mul_ne_zero hden0, hflux z w, hflux w z,
    ← ENNReal.ofReal_div_of_pos (hpos w z), ← ENNReal.ofReal_one, ← ENNReal.ofReal_min,
    mlwgAcceptProb_def]
  congr 2
  have hgw : g w = imageBlock hm i (∇ V x) := by simp [g, w]
  have hs1 : w - (z - τ • g z) = w - z + τ • imageBlock hm i (∇ V (updateImageBlock hm i x z)) := by
    simp only [g]; abel
  have hs2 : z - (w - τ • g w) = z - w + τ • imageBlock hm i (∇ V x) := by rw [hgw]; abel
  rw [hs1, hs2]
  have hC0 : C ≠ 0 := hC.ne'
  have hexp1 : Real.exp (-blockPotential hm V i x w) ≠ 0 := (Real.exp_pos _).ne'
  have hexp2 : Real.exp (-‖z - w + τ • imageBlock hm i (∇ V x)‖ ^ 2 / (4 * τ)) ≠ 0 :=
    (Real.exp_pos _).ne'
  have hratio :
      Real.exp (-blockPotential hm V i x z) *
          (C * Real.exp (-‖w - z + τ • imageBlock hm i (∇ V (updateImageBlock hm i x z))‖ ^ 2 /
            (4 * τ))) /
        (Real.exp (-blockPotential hm V i x w) *
          (C * Real.exp (-‖z - w + τ • imageBlock hm i (∇ V x)‖ ^ 2 / (4 * τ)))) =
      (Real.exp (-blockPotential hm V i x z) *
        Real.exp (-‖w - z + τ • imageBlock hm i (∇ V (updateImageBlock hm i x z))‖ ^ 2 / (4 * τ))) /
      (Real.exp (-blockPotential hm V i x w) *
        Real.exp (-‖z - w + τ • imageBlock hm i (∇ V x)‖ ^ 2 / (4 * τ))) := by
    field_simp [hC0, hexp1, hexp2]
  rw [hratio, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
  congr 1
  simp only [blockPotential_apply, w, updateImageBlock_imageBlock_self, mlwgLogAcceptRatio_def]
  ring

/-- Real-valued bridge between `ProbabilityTheory.mhAcceptProb` on `blockPotential` with MALA
proposal density (`δ = √(2τ)`, `0 < τ`) and `mlwgAcceptProb`. -/
theorem toReal_mhAcceptProb_blockPotential_eq_mlwgAcceptProb (hm : m ∣ n) (V : GridSpace n → ℝ)
    {τ : ℝ} (hτ : 0 < τ) (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (z : GridSpace m) :
    (mhAcceptProb (hmcBoltzmannDensity (blockPotential hm V i x))
        (malaProposalDensity (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ)
          (fun w ↦ imageBlock hm i (∇ V (updateImageBlock hm i x w))) (Real.sqrt (2 * τ)))
        (imageBlock hm i x) z).toReal =
      mlwgAcceptProb hm V τ i x z := by
  rw [mhAcceptProb_blockPotential_eq_ofReal_mlwgAcceptProb hm V hτ i x z,
    ENNReal.toReal_ofReal (mlwgAcceptProb_nonneg hm V τ i x z)]

end BlockPotentialAndProposal

section SingleBlockKernelAndStationarity

variable {n m : ℕ}

/-- Auxiliary noise product distribution `stdGaussian × uniformMeasure 0 1` driving a single MLwG
block step on an `m × m` block. -/
noncomputable def mlwgStepNoiseMeasure (m : ℕ) : Measure (GridSpace m × ℝ) :=
  (stdGaussian (GridSpace m)).prod (TauCeti.Probability.uniformMeasure 0 1)

/-- Defining formula for `mlwgStepNoiseMeasure`. -/
theorem mlwgStepNoiseMeasure_def (m : ℕ) :
    mlwgStepNoiseMeasure m =
      (stdGaussian (GridSpace m)).prod (TauCeti.Probability.uniformMeasure 0 1) := by rfl

/-- `mlwgStepNoiseMeasure m` is a probability measure for every `m : ℕ`. -/
instance isProbabilityMeasure_mlwgStepNoiseMeasure (m : ℕ) :
    IsProbabilityMeasure (mlwgStepNoiseMeasure m) := by
  rw [mlwgStepNoiseMeasure_def]; infer_instance

/-- Deterministic single-block MLwG transition map driven by `(ξ, u)`. -/
noncomputable def mlwgBlockStep (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (ξu : GridSpace m × ℝ) : GridSpace n :=
  if ξu.2 < mlwgAcceptProb hm V τ i x (mlwgProposal hm V τ i x ξu.1) then
    updateImageBlock hm i x (mlwgProposal hm V τ i x ξu.1)
  else x

/-- Defining formula for `mlwgBlockStep`. -/
theorem mlwgBlockStep_def (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (ξu : GridSpace m × ℝ) :
    mlwgBlockStep hm V τ i x ξu =
      if ξu.2 < mlwgAcceptProb hm V τ i x (mlwgProposal hm V τ i x ξu.1) then
        updateImageBlock hm i x (mlwgProposal hm V τ i x ξu.1)
      else x := by rfl

/-- Extracting the updated block `i` after `mlwgBlockStep hm V τ i`. -/
@[simp, grind =] theorem imageBlock_mlwgBlockStep_same (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (ξu : GridSpace m × ℝ) :
    imageBlock hm i (mlwgBlockStep hm V τ i x ξu) =
      if ξu.2 < mlwgAcceptProb hm V τ i x (mlwgProposal hm V τ i x ξu.1) then
        mlwgProposal hm V τ i x ξu.1
      else imageBlock hm i x := by
  rw [mlwgBlockStep_def]; split_ifs <;> simp

/-- Every block `j ≠ i` is left untouched by `mlwgBlockStep hm V τ i`. -/
theorem imageBlock_mlwgBlockStep_of_ne (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    {i j : Fin (n / m) × Fin (n / m)} (hji : j ≠ i) (x : GridSpace n) (ξu : GridSpace m × ℝ) :
    imageBlock hm j (mlwgBlockStep hm V τ i x ξu) = imageBlock hm j x := by
  rw [mlwgBlockStep_def]; split_ifs
  · exact imageBlock_updateImageBlock_of_ne hm hji x _
  · rfl

/-- Joint measurability of `mlwgBlockStep` in `(x, ξu)` when `V` and `∇ V` are measurable. -/
theorem measurable_uncurry_mlwgBlockStep (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) (τ : ℝ) (i : Fin (n / m) × Fin (n / m)) :
    Measurable (fun q : GridSpace n × (GridSpace m × ℝ) ↦ mlwgBlockStep hm V τ i q.1 q.2) := by
  have hξ : Measurable (fun q : GridSpace n × (GridSpace m × ℝ) ↦ q.2.1) :=
    measurable_fst.comp measurable_snd
  have hu : Measurable (fun q : GridSpace n × (GridSpace m × ℝ) ↦ q.2.2) :=
    measurable_snd.comp measurable_snd
  have hprop : Measurable (fun q : GridSpace n × (GridSpace m × ℝ) ↦
      mlwgProposal hm V τ i q.1 q.2.1) :=
    (measurable_uncurry_mlwgProposal hm hGradV τ i).comp (measurable_fst.prodMk hξ)
  have hacc : Measurable (fun q : GridSpace n × (GridSpace m × ℝ) ↦
      mlwgAcceptProb hm V τ i q.1 (mlwgProposal hm V τ i q.1 q.2.1)) :=
    (measurable_uncurry_mlwgAcceptProb hm hV hGradV τ i).comp (measurable_fst.prodMk hprop)
  have hupd : Measurable (fun q : GridSpace n × (GridSpace m × ℝ) ↦
      updateImageBlock hm i q.1 (mlwgProposal hm V τ i q.1 q.2.1)) :=
    (continuous_uncurry_updateImageBlock hm i).measurable.comp (measurable_fst.prodMk hprop)
  exact Measurable.ite (measurableSet_lt hu hacc) hupd measurable_fst

/-- Measurability of `mlwgBlockStep hm V τ i x` at fixed `x`. -/
theorem measurable_mlwgBlockStep (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) (τ : ℝ) (i : Fin (n / m) × Fin (n / m))
    (x : GridSpace n) : Measurable (mlwgBlockStep hm V τ i x) :=
  (measurable_uncurry_mlwgBlockStep hm hV hGradV τ i).comp (measurable_const.prodMk measurable_id)

/-- Single-block MALA-within-Gibbs transition kernel on `EuclideanSpace ℝ (Fin n × Fin n)`. -/
noncomputable def mlwgBlockKernel (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (i : Fin (n / m) × Fin (n / m)) : Kernel (GridSpace n) (GridSpace n) :=
  Kernel.map (Kernel.id ×ₖ Kernel.const (GridSpace n) (mlwgStepNoiseMeasure m))
    (fun q ↦ mlwgBlockStep hm V τ i q.1 q.2)

/-- Defining formula for `mlwgBlockKernel`. -/
theorem mlwgBlockKernel_def (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (i : Fin (n / m) × Fin (n / m)) :
    mlwgBlockKernel hm V τ i =
      Kernel.map (Kernel.id ×ₖ Kernel.const (GridSpace n) (mlwgStepNoiseMeasure m))
        (fun q ↦ mlwgBlockStep hm V τ i q.1 q.2) := by rfl

/-- `mlwgBlockKernel` is always an s-finite kernel. -/
instance isSFiniteKernel_mlwgBlockKernel (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (i : Fin (n / m) × Fin (n / m)) : IsSFiniteKernel (mlwgBlockKernel hm V τ i) := by
  rw [mlwgBlockKernel_def]; infer_instance

/-- For measurable `V` and `∇ V`, `mlwgBlockKernel` is a Markov kernel. -/
theorem isMarkovKernel_mlwgBlockKernel (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) (τ : ℝ) (i : Fin (n / m) × Fin (n / m)) :
    IsMarkovKernel (mlwgBlockKernel hm V τ i) := by
  rw [mlwgBlockKernel_def]
  exact Kernel.IsMarkovKernel.map _ (measurable_uncurry_mlwgBlockStep hm hV hGradV τ i)

/-- At every state `x`, `mlwgBlockKernel` equals the pushforward of `mlwgStepNoiseMeasure m` along
`mlwgBlockStep`. -/
theorem mlwgBlockKernel_apply_eq_map_mlwgBlockStep (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) (τ : ℝ) (i : Fin (n / m) × Fin (n / m))
    (x : GridSpace n) :
    mlwgBlockKernel hm V τ i x = (mlwgStepNoiseMeasure m).map (mlwgBlockStep hm V τ i x) := by
  have hm_step := measurable_uncurry_mlwgBlockStep hm hV hGradV τ i
  rw [mlwgBlockKernel_def, Kernel.map_apply _ hm_step, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hm_step measurable_prodMk_left]
  rfl

private lemma uniformMeasure_zero_one_lt_eq_ofReal_le {a : ℝ} (ha0 : 0 ≤ a) :
    ∀ᵐ u ∂TauCeti.Probability.uniformMeasure 0 1,
      (u < a ↔ ENNReal.ofReal u ≤ ENNReal.ofReal a) := by
  have h_singleton : TauCeti.Probability.uniformMeasure 0 1 {a} = 0 := by
    rw [TauCeti.Probability.uniformMeasure_apply,
      measure_mono_null inter_subset_left Real.volume_singleton, mul_zero]
  have h_ne : ∀ᵐ u ∂TauCeti.Probability.uniformMeasure 0 1, u ≠ a := by
    rw [ae_iff]; simpa only [Classical.not_not, ofPred_eq_eq_singleton] using h_singleton
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 0) (b := 1), h_ne]
    with u _ hne
  rw [ENNReal.ofReal_le_ofReal_iff ha0]
  exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle hne⟩

/-- Equivalence between `mlwgBlockKernel` at state `x` and pushing forward the block-level
`ProbabilityTheory.malaBoltzmannKernel` along `updateImageBlock hm i x` for `0 < τ`. -/
theorem mlwgBlockKernel_apply_eq_map_malaBoltzmannKernel (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) {τ : ℝ} (hτ : 0 < τ)
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) :
    mlwgBlockKernel hm V τ i x =
      (malaBoltzmannKernel (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ)
        (blockPotential hm V i x)
        (fun w ↦ imageBlock hm i (∇ V (updateImageBlock hm i x w)))
        (Real.sqrt (2 * τ)) (imageBlock hm i x)).map (updateImageBlock hm i x) := by
  let M : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ := 1
  let U := blockPotential hm V i x
  let g := fun w ↦ imageBlock hm i (∇ V (updateImageBlock hm i x w))
  let δ := Real.sqrt (2 * τ)
  have hδ : δ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hU : Measurable U := measurable_blockPotential hm hV i x
  have hg : Measurable g :=
    ((imageBlock hm i).continuous.measurable.comp hGradV).comp
      ((continuous_uncurry_updateImageBlock hm i).measurable.comp
        (measurable_const.prodMk measurable_id))
  have hπ := measurable_hmcBoltzmannDensity hU
  have hq := measurable_uncurry_malaProposalDensity M hg δ
  have hα := measurable_uncurry_mhAcceptProb hπ hq
  let P := proposalDensityKernel volume (malaProposalDensity M g δ)
  have : IsMarkovKernel P :=
    isMarkovKernel_proposalDensityKernel volume hq
      (lintegral_malaProposalDensity Matrix.PosDef.one hδ g)
  let x_i := imageBlock hm i x
  have hmap_P : (stdGaussian (GridSpace m)).map (mlwgProposal hm V τ i x) = P x_i := by
    rw [map_mlwgProposal_stdGaussian_eq_withDensity hm V hτ i x,
      proposalDensityKernel_apply volume hq x_i]
  have hupd_meas : Measurable (updateImageBlock hm i x) :=
    (continuous_uncurry_updateImageBlock hm i).measurable.comp
      (measurable_const.prodMk measurable_id)
  have har := map_acceptRejectStep_prod_eq_acceptRejectKernel P hα
    (mhAcceptProb_le_one (hmcBoltzmannDensity U) (malaProposalDensity M g δ)) x_i
  rw [mlwgBlockKernel_apply_eq_map_mlwgBlockStep hm hV hGradV τ i x,
    malaBoltzmannKernel_def, malaKernel_def, mhKernel_def, ← har,
    Measure.map_map hupd_meas (measurable_acceptRejectStep hα x_i)]
  have hprod_map : (P x_i).prod (TauCeti.Probability.uniformMeasure 0 1) =
      (mlwgStepNoiseMeasure m).map (Prod.map (mlwgProposal hm V τ i x) id) := by
    rw [mlwgStepNoiseMeasure_def, ← hmap_P,
      ← Measure.map_prod_map _ _ (measurable_mlwgProposal hm V τ i x) measurable_id, Measure.map_id]
  rw [hprod_map, Measure.map_map (hupd_meas.comp (measurable_acceptRejectStep hα x_i))
    ((measurable_mlwgProposal hm V τ i x).prodMap measurable_id)]
  refine Measure.map_congr ?_
  rw [Filter.EventuallyEq, mlwgStepNoiseMeasure_def, Measure.ae_prod_iff_ae_ae]
  · refine ae_of_all _ fun ξ ↦ ?_
    let z := mlwgProposal hm V τ i x ξ
    filter_upwards [uniformMeasure_zero_one_lt_eq_ofReal_le (mlwgAcceptProb_nonneg hm V τ i x z)]
      with u hu
    dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
    rw [mlwgBlockStep_def, acceptRejectStep_apply,
      mhAcceptProb_blockPotential_eq_ofReal_mlwgAcceptProb hm V hτ i x z]
    change (if u < mlwgAcceptProb hm V τ i x z then updateImageBlock hm i x z else x) =
      updateImageBlock hm i x
        (if ENNReal.ofReal u ≤ ENNReal.ofReal (mlwgAcceptProb hm V τ i x z) then z
         else imageBlock hm i x)
    split_ifs with hlt hle hle
    · rfl
    · exact absurd (hu.mp hlt) hle
    · exact absurd (hu.mpr hle) hlt
    · exact (updateImageBlock_imageBlock_self hm i x).symm
  · exact measurableSet_eq_fun (measurable_mlwgBlockStep hm hV hGradV τ i x)
      ((hupd_meas.comp (measurable_acceptRejectStep hα x_i)).comp
        ((measurable_mlwgProposal hm V τ i x).prodMap measurable_id))

private def blockInnerIndexEquiv (hm : m ∣ n) (i : Fin (n / m) × Fin (n / m)) :
    Fin m × Fin m ≃ {p : Fin n × Fin n // ((blockPixelEquiv hm).symm p).1 = i} where
  toFun u :=
    ⟨blockPixelEquiv hm (i, u), congrArg Prod.fst ((blockPixelEquiv hm).symm_apply_apply (i, u))⟩
  invFun p := ((blockPixelEquiv hm).symm p.1).2
  left_inv u := congrArg Prod.snd ((blockPixelEquiv hm).symm_apply_apply (i, u))
  right_inv p := by
    ext1
    calc blockPixelEquiv hm (i, ((blockPixelEquiv hm).symm p.1).2)
      _ = blockPixelEquiv hm (((blockPixelEquiv hm).symm p.1).1,
            ((blockPixelEquiv hm).symm p.1).2) := by rw [p.2]
      _ = p.1 := by rw [Prod.mk.eta, Equiv.apply_symm_apply]

private noncomputable def blockExteriorJoin (hm : m ∣ n) (i : Fin (n / m) × Fin (n / m))
    (wx : GridSpace m × ({p : Fin n × Fin n // ¬ ((blockPixelEquiv hm).symm p).1 = i} → ℝ)) :
    GridSpace n :=
  WithLp.toLp 2 fun p ↦
    if h : ((blockPixelEquiv hm).symm p).1 = i then wx.1.ofLp ((blockPixelEquiv hm).symm p).2
    else wx.2 ⟨p, h⟩

private lemma measurePreserving_blockExteriorJoin (hm : m ∣ n) (i : Fin (n / m) × Fin (n / m)) :
    MeasurePreserving (blockExteriorJoin hm i) (volume.prod volume) volume := by
  let f₁ := Prod.map
    (fun w : GridSpace m ↦ MeasurableEquiv.piCongrLeft
      (fun _ : {p // ((blockPixelEquiv hm).symm p).1 = i} ↦ ℝ) (blockInnerIndexEquiv hm i) w.ofLp)
    (id : ({p // ¬ ((blockPixelEquiv hm).symm p).1 = i} → ℝ) → _)
  let f₂ := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n × Fin n ↦ ℝ)
    (fun p ↦ ((blockPixelEquiv hm).symm p).1 = i)).symm
  let f₃ := @WithLp.toLp 2 (Fin n × Fin n → ℝ)
  have hf₁ : MeasurePreserving f₁ (volume.prod volume) (volume.prod volume) :=
    MeasurePreserving.prod
      ((volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (blockInnerIndexEquiv hm i)).comp
        (PiLp.volume_preserving_ofLp (Fin m × Fin m)))
      (MeasurePreserving.id volume)
  have hf₂ : MeasurePreserving f₂ (volume.prod volume) volume :=
    (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n × Fin n ↦ ℝ)
      (fun p ↦ ((blockPixelEquiv hm).symm p).1 = i)).symm
  have hf₃ : MeasurePreserving f₃ volume volume := PiLp.volume_preserving_toLp (Fin n × Fin n)
  have heq : f₃ ∘ f₂ ∘ f₁ = blockExteriorJoin hm i := by
    ext ⟨w, x_ext⟩ p
    dsimp only [Function.comp_apply, f₁, f₂, f₃, Prod.map_apply, id_eq, blockExteriorJoin]
    change (Equiv.piEquivPiSubtypeProd
      (fun q ↦ ((blockPixelEquiv hm).symm q).1 = i) (fun _ ↦ ℝ)).symm
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (blockInnerIndexEquiv hm i) w.ofLp, x_ext) p = _
    rw [Equiv.piEquivPiSubtypeProd_symm_apply]
    split_ifs with h
    · rcases (blockInnerIndexEquiv hm i).surjective ⟨p, h⟩ with ⟨u, hu⟩
      dsimp only [Prod.fst]
      rw [← hu]
      change Equiv.piCongrLeft (fun _ ↦ ℝ) (blockInnerIndexEquiv hm i) w.ofLp
        (blockInnerIndexEquiv hm i u) = _
      rw [Equiv.piCongrLeft_apply_apply]
      have hu' := congrArg (blockInnerIndexEquiv hm i).symm hu
      rw [Equiv.symm_apply_apply] at hu'
      rw [hu']; rfl
    · rfl
  rw [← heq]; exact (hf₃.comp hf₂).comp hf₁

private lemma blockExteriorJoin_eq_update (hm : m ∣ n) (i : Fin (n / m) × Fin (n / m))
    (w : GridSpace m) (x_ext : {p : Fin n × Fin n // ¬ ((blockPixelEquiv hm).symm p).1 = i} → ℝ) :
    blockExteriorJoin hm i (w, x_ext) =
      updateImageBlock hm i (blockExteriorJoin hm i (0, x_ext)) w := by
  ext p; rw [updateImageBlock_apply]; dsimp only [blockExteriorJoin]
  split_ifs with hp <;> rfl

private lemma isReversible_mlwgBlockKernel_withDensity (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) {τ : ℝ} (hτ : 0 < τ)
    (i : Fin (n / m) × Fin (n / m)) :
    (mlwgBlockKernel hm V τ i).IsReversible (volume.withDensity (hmcBoltzmannDensity V)) := by
  have hmp := measurePreserving_blockExteriorJoin hm i
  have hψ := measurable_hmcBoltzmannDensity hV
  let κ := mlwgBlockKernel hm V τ i
  let M : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ := 1
  let δ := Real.sqrt (2 * τ)
  let J := blockExteriorJoin hm i
  let K_ext := fun x_ext ↦ malaBoltzmannKernel M (blockPotential hm V i (J (0, x_ext)))
    (fun w' ↦ imageBlock hm i (∇ V (updateImageBlock hm i (J (0, x_ext)) w'))) δ
  have hfiber : ∀ x_ext w {S : Set (GridSpace n)}, MeasurableSet S →
      κ (J (w, x_ext)) S = K_ext x_ext w ((fun z ↦ J (z, x_ext)) ⁻¹' S) := by
    intro x_ext w S hS
    have hy : J (w, x_ext) = updateImageBlock hm i (J (0, x_ext)) w :=
      blockExteriorJoin_eq_update hm i w x_ext
    have hupd_eq : updateImageBlock hm i (J (w, x_ext)) = fun z ↦ J (z, x_ext) := by
      ext z p; rw [hy, updateImageBlock_updateImageBlock_same]
      exact congrArg (fun v ↦ v.ofLp p) (blockExteriorJoin_eq_update hm i z x_ext).symm
    have hg_eq : (fun w' ↦ imageBlock hm i (∇ V (updateImageBlock hm i (J (w, x_ext)) w'))) =
        fun w' ↦ imageBlock hm i (∇ V (updateImageBlock hm i (J (0, x_ext)) w')) := by
      ext w' u; rw [hy, updateImageBlock_updateImageBlock_same]
    have hU_eq : blockPotential hm V i (J (w, x_ext)) = blockPotential hm V i (J (0, x_ext)) := by
      rw [hy, blockPotential_updateImageBlock_same]
    have hw_eq : imageBlock hm i (J (w, x_ext)) = w := by rw [hy, imageBlock_updateImageBlock_same]
    have hmeas_emb : Measurable (fun z ↦ J (z, x_ext)) :=
      hmp.measurable.comp (measurable_id.prodMk measurable_const)
    rw [mlwgBlockKernel_apply_eq_map_malaBoltzmannKernel hm hV hGradV hτ i (J (w, x_ext)),
      hU_eq, hg_eq, hw_eq, hupd_eq, Measure.map_apply hmeas_emb hS]
  have hrect : ∀ {A B : Set (GridSpace n)}, MeasurableSet A → MeasurableSet B →
      (∫⁻ x in A, κ x B ∂volume.withDensity (hmcBoltzmannDensity V)) =
        ∫⁻ x_ext, (∫⁻ w in (fun z ↦ J (z, x_ext)) ⁻¹' A,
            K_ext x_ext w ((fun z ↦ J (z, x_ext)) ⁻¹' B)
            ∂volume.withDensity (hmcBoltzmannDensity (blockPotential hm V i (J (0, x_ext)))))
          ∂volume := by
    intro A B hA hB
    have hκB := Kernel.measurable_coe κ hB
    rw [setLIntegral_withDensity_eq_setLIntegral_mul volume hψ hκB hA, ← lintegral_indicator hA]
    have hf_meas := (hψ.mul hκB).indicator hA
    rw [← hmp.map_eq, lintegral_map hf_meas hmp.measurable,
      lintegral_prod_symm (fun a ↦ A.indicator (hmcBoltzmannDensity V * fun x ↦ κ x B) (J a))
        (hf_meas.comp hmp.measurable).aemeasurable]
    refine lintegral_congr fun x_ext ↦ ?_
    have hmeas_emb : Measurable (fun z ↦ J (z, x_ext)) :=
      hmp.measurable.comp (measurable_id.prodMk measurable_const)
    have hπ₀ := measurable_hmcBoltzmannDensity (measurable_blockPotential hm hV i (J (0, x_ext)))
    rw [setLIntegral_withDensity_eq_setLIntegral_mul volume hπ₀
      (Kernel.measurable_coe (K_ext x_ext) (hmeas_emb hB)) (hmeas_emb hA),
      ← lintegral_indicator (hmeas_emb hA)]
    refine lintegral_congr fun w ↦ ?_
    have hdens_eq : hmcBoltzmannDensity V (J (w, x_ext)) =
        hmcBoltzmannDensity (blockPotential hm V i (J (0, x_ext))) w := by
      dsimp only [J]; rw [blockExteriorJoin_eq_update hm i w x_ext]; rfl
    by_cases hw : J (w, x_ext) ∈ A
    · have hw' : w ∈ (fun z ↦ J (z, x_ext)) ⁻¹' A := hw
      rw [indicator_of_mem hw, indicator_of_mem hw', Pi.mul_apply, Pi.mul_apply, hdens_eq,
        hfiber x_ext w hB]
    · have hw' : w ∉ (fun z ↦ J (z, x_ext)) ⁻¹' A := hw
      rw [indicator_of_notMem hw, indicator_of_notMem hw']
  intro A B hA hB
  rw [hrect hA hB, hrect hB hA]
  refine lintegral_congr fun x_ext ↦ ?_
  have hmeas_emb : Measurable (fun z ↦ J (z, x_ext)) :=
    hmp.measurable.comp (measurable_id.prodMk measurable_const)
  have hg₀ : Measurable
      (fun w' ↦ imageBlock hm i (∇ V (updateImageBlock hm i (J (0, x_ext)) w'))) :=
    ((imageBlock hm i).continuous.measurable.comp hGradV).comp
      ((continuous_uncurry_updateImageBlock hm i).measurable.comp
        (measurable_const.prodMk measurable_id))
  exact isReversible_malaKernel M
    (measurable_hmcBoltzmannDensity (measurable_blockPotential hm hV i (J (0, x_ext)))) hg₀
    (hmcBoltzmannDensity_ne_top _) δ (hmeas_emb hA) (hmeas_emb hB)

/-- Detailed balance of `mlwgBlockKernel` with respect to `normalizedDensityMeasure` (`0 < τ`). -/
theorem isReversible_mlwgBlockKernel (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) {τ : ℝ} (hτ : 0 < τ)
    (i : Fin (n / m) × Fin (n / m)) :
    (mlwgBlockKernel hm V τ i).IsReversible
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))) :=
  isReversible_smul_measure (isReversible_mlwgBlockKernel_withDensity hm hV hGradV hτ i) _

/-- Stationarity of `normalizedDensityMeasure` under `mlwgBlockKernel` (`0 < τ`). -/
theorem invariant_mlwgBlockKernel (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) {τ : ℝ} (hτ : 0 < τ)
    (i : Fin (n / m) × Fin (n / m)) :
    (mlwgBlockKernel hm V τ i).Invariant
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))) := by
  have := isMarkovKernel_mlwgBlockKernel hm hV hGradV τ i
  exact (isReversible_mlwgBlockKernel hm hV hGradV hτ i).invariant

end SingleBlockKernelAndStationarity

section CycleKernelsAndTrajectories

variable {n m : ℕ}

/-- Canonical column-major sweep list of all `(n / m) × (n / m)` blocks. -/
def mlwgCanonicalBlocks (n m : ℕ) : List (Fin (n / m) × Fin (n / m)) :=
  (List.finRange (n / m)).flatMap fun c ↦ (List.finRange (n / m)).map fun r ↦ (c, r)

/-- Defining formula for `mlwgCanonicalBlocks`. -/
theorem mlwgCanonicalBlocks_def (n m : ℕ) :
    mlwgCanonicalBlocks n m =
      (List.finRange (n / m)).flatMap fun c ↦ (List.finRange (n / m)).map fun r ↦ (c, r) := by rfl

/-- `mlwgCanonicalBlocks` visits every block at most once. -/
theorem nodup_mlwgCanonicalBlocks (n m : ℕ) : (mlwgCanonicalBlocks n m).Nodup := by
  rw [mlwgCanonicalBlocks_def, List.nodup_flatMap]
  refine ⟨fun c _ ↦ (List.nodup_finRange _).map fun _ _ h ↦ (Prod.mk.inj h).2, ?_⟩
  refine (List.nodup_finRange _).pairwise_of_forall_ne fun c₁ _ c₂ _ hne ↦ ?_
  change List.Disjoint _ _; rw [List.disjoint_left]
  intro p hp₁ hp₂
  rcases List.mem_map.mp hp₁ with ⟨_, _, rfl⟩
  rcases List.mem_map.mp hp₂ with ⟨_, _, heq⟩
  exact hne (Prod.mk.inj heq).1.symm

/-- Every block in `Fin (n / m) × Fin (n / m)` appears in `mlwgCanonicalBlocks n m`. -/
theorem mem_mlwgCanonicalBlocks (i : Fin (n / m) × Fin (n / m)) : i ∈ mlwgCanonicalBlocks n m := by
  rw [mlwgCanonicalBlocks_def, List.mem_flatMap]
  exact ⟨i.1, List.mem_finRange i.1, List.mem_map.mpr ⟨i.2, List.mem_finRange i.2, Prod.mk.eta⟩⟩

/-- Length of `mlwgCanonicalBlocks n m`. -/
@[simp] theorem length_mlwgCanonicalBlocks (n m : ℕ) :
    (mlwgCanonicalBlocks n m).length = (n / m) * (n / m) := by
  rw [mlwgCanonicalBlocks_def, List.length_flatMap]
  simp [List.map_const', List.sum_replicate, smul_eq_mul]

/-- Sequential MLwG transition kernel along a finite list of blocks `blocks`. -/
noncomputable def mlwgListKernel (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (blocks : List (Fin (n / m) × Fin (n / m))) : Kernel (GridSpace n) (GridSpace n) :=
  blocks.foldl (fun κ i ↦ mlwgBlockKernel hm V τ i ∘ₖ κ) Kernel.id

/-- Defining formula for `mlwgListKernel`. -/
theorem mlwgListKernel_def (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (blocks : List (Fin (n / m) × Fin (n / m))) :
    mlwgListKernel hm V τ blocks =
      blocks.foldl (fun κ i ↦ mlwgBlockKernel hm V τ i ∘ₖ κ) Kernel.id := by rfl

@[simp] theorem mlwgListKernel_nil (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ) :
    mlwgListKernel hm V τ [] = Kernel.id := by rfl

@[simp] theorem mlwgListKernel_singleton (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (i : Fin (n / m) × Fin (n / m)) :
    mlwgListKernel hm V τ [i] = mlwgBlockKernel hm V τ i := by simp [mlwgListKernel_def]

private lemma foldl_comp_mlwgBlockKernel (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (blocks : List (Fin (n / m) × Fin (n / m)))
    (κ₀ : Kernel (GridSpace n) (GridSpace n)) [IsSFiniteKernel κ₀] :
    blocks.foldl (fun κ i ↦ mlwgBlockKernel hm V τ i ∘ₖ κ) κ₀ =
      mlwgListKernel hm V τ blocks ∘ₖ κ₀ := by
  induction blocks generalizing κ₀ with
  | nil => simp [mlwgListKernel_nil]
  | cons i rest ih =>
    simp only [List.foldl_cons, mlwgListKernel_def]
    rw [ih (mlwgBlockKernel hm V τ i ∘ₖ κ₀), ih (mlwgBlockKernel hm V τ i ∘ₖ Kernel.id),
      Kernel.comp_id, ← Kernel.comp_assoc]

/-- Appending two block schedules composes their sequential MLwG kernels in execution order. -/
theorem mlwgListKernel_append (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (l₁ l₂ : List (Fin (n / m) × Fin (n / m))) :
    mlwgListKernel hm V τ (l₁ ++ l₂) = mlwgListKernel hm V τ l₂ ∘ₖ mlwgListKernel hm V τ l₁ := by
  have hsf : ∀ l, IsSFiniteKernel (mlwgListKernel hm V τ l) := fun l ↦ by
    rw [mlwgListKernel_def]
    suffices ∀ κ₀ [IsSFiniteKernel κ₀],
        IsSFiniteKernel (l.foldl (fun κ i ↦ mlwgBlockKernel hm V τ i ∘ₖ κ) κ₀) from this Kernel.id
    induction l with
    | nil => intro κ₀ _; exact ‹_›
    | cons i rest ih => intro κ₀ _; exact ih (mlwgBlockKernel hm V τ i ∘ₖ κ₀)
  have := hsf l₁
  rw [mlwgListKernel_def, List.foldl_append, ← mlwgListKernel_def, foldl_comp_mlwgBlockKernel]

/-- Prepending block `i` runs `mlwgBlockKernel hm V τ i` first and `mlwgListKernel hm V τ blocks`
second. -/
theorem mlwgListKernel_cons (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (i : Fin (n / m) × Fin (n / m)) (blocks : List (Fin (n / m) × Fin (n / m))) :
    mlwgListKernel hm V τ (i :: blocks) =
      mlwgListKernel hm V τ blocks ∘ₖ mlwgBlockKernel hm V τ i := by
  simpa using mlwgListKernel_append hm V τ [i] blocks

/-- `mlwgListKernel` is always s-finite. -/
instance isSFiniteKernel_mlwgListKernel (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (blocks : List (Fin (n / m) × Fin (n / m))) :
    IsSFiniteKernel (mlwgListKernel hm V τ blocks) := by
  induction blocks with
  | nil => rw [mlwgListKernel_nil]; infer_instance
  | cons i rest ih => rw [mlwgListKernel_cons]; infer_instance

/-- For measurable `V` and `∇ V`, `mlwgListKernel` is a Markov kernel. -/
theorem isMarkovKernel_mlwgListKernel (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) (τ : ℝ)
    (blocks : List (Fin (n / m) × Fin (n / m))) :
    IsMarkovKernel (mlwgListKernel hm V τ blocks) := by
  induction blocks with
  | nil => rw [mlwgListKernel_nil]; infer_instance
  | cons i rest ih =>
    have := isMarkovKernel_mlwgBlockKernel hm hV hGradV τ i
    rw [mlwgListKernel_cons]; infer_instance

/-- Stationarity of `normalizedDensityMeasure` under `mlwgListKernel` (`0 < τ`). -/
theorem invariant_mlwgListKernel (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) {τ : ℝ} (hτ : 0 < τ)
    (blocks : List (Fin (n / m) × Fin (n / m))) :
    (mlwgListKernel hm V τ blocks).Invariant
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))) := by
  induction blocks with
  | nil => rw [mlwgListKernel_nil]; exact Measure.id_comp
  | cons i rest ih =>
    rw [mlwgListKernel_cons]; exact ih.comp (invariant_mlwgBlockKernel hm hV hGradV hτ i)

/-- Full-sweep MLwG cycle kernel along `mlwgCanonicalBlocks n m`. -/
noncomputable def mlwgCycleKernel (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ) :
    Kernel (GridSpace n) (GridSpace n) :=
  mlwgListKernel hm V τ (mlwgCanonicalBlocks n m)

/-- Defining formula for `mlwgCycleKernel`. -/
theorem mlwgCycleKernel_def (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ) :
    mlwgCycleKernel hm V τ = mlwgListKernel hm V τ (mlwgCanonicalBlocks n m) := by rfl

/-- `mlwgCycleKernel` is s-finite. -/
instance isSFiniteKernel_mlwgCycleKernel (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ) :
    IsSFiniteKernel (mlwgCycleKernel hm V τ) := by rw [mlwgCycleKernel_def]; infer_instance

/-- For measurable `V` and `∇ V`, `mlwgCycleKernel` is a Markov kernel. -/
theorem isMarkovKernel_mlwgCycleKernel (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) (τ : ℝ) :
    IsMarkovKernel (mlwgCycleKernel hm V τ) :=
  isMarkovKernel_mlwgListKernel hm hV hGradV τ (mlwgCanonicalBlocks n m)

/-- Stationarity of `normalizedDensityMeasure` under `mlwgCycleKernel` (`0 < τ`). -/
theorem invariant_mlwgCycleKernel (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) {τ : ℝ} (hτ : 0 < τ) :
    (mlwgCycleKernel hm V τ).Invariant
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))) :=
  invariant_mlwgListKernel hm hV hGradV hτ (mlwgCanonicalBlocks n m)

/-- Stationarity of `normalizedDensityMeasure` under `mlwgCycleKernel hm V τ ^ k` (`0 < τ`). -/
theorem invariant_pow_mlwgCycleKernel (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) {τ : ℝ} (hτ : 0 < τ) (k : ℕ) :
    (mlwgCycleKernel hm V τ ^ k).Invariant
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))) :=
  (invariant_mlwgCycleKernel hm hV hGradV hτ).pow k

/-- Infinite i.i.d. product noise measure `ℕ → mlwgStepNoiseMeasure m`. -/
noncomputable def mlwgNoiseStreamMeasure (m : ℕ) : Measure (ℕ → GridSpace m × ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ mlwgStepNoiseMeasure m

/-- Defining formula for `mlwgNoiseStreamMeasure`. -/
theorem mlwgNoiseStreamMeasure_def (m : ℕ) :
    mlwgNoiseStreamMeasure m = Measure.infinitePi fun _ : ℕ ↦ mlwgStepNoiseMeasure m := by rfl

/-- `mlwgNoiseStreamMeasure m` is a probability measure. -/
instance isProbabilityMeasure_mlwgNoiseStreamMeasure (m : ℕ) :
    IsProbabilityMeasure (mlwgNoiseStreamMeasure m) := by
  rw [mlwgNoiseStreamMeasure_def]; infer_instance

/-- Deterministic multi-step MLwG trajectory map along `blocks` driven by a noise stream `ω`. -/
noncomputable def mlwgListStep (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (blocks : List (Fin (n / m) × Fin (n / m))) (x : GridSpace n)
    (ω : ℕ → GridSpace m × ℝ) : GridSpace n :=
  match blocks with
  | [] => x
  | i :: rest => mlwgListStep hm V τ rest (mlwgBlockStep hm V τ i x (ω 0)) (fun s ↦ ω (s + 1))

@[simp] theorem mlwgListStep_nil (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ) (x : GridSpace n)
    (ω : ℕ → GridSpace m × ℝ) : mlwgListStep hm V τ [] x ω = x := by rfl

@[simp] theorem mlwgListStep_cons (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (i : Fin (n / m) × Fin (n / m)) (rest : List (Fin (n / m) × Fin (n / m)))
    (x : GridSpace n) (ω : ℕ → GridSpace m × ℝ) :
    mlwgListStep hm V τ (i :: rest) x ω =
      mlwgListStep hm V τ rest (mlwgBlockStep hm V τ i x (ω 0)) (fun s ↦ ω (s + 1)) := by rfl

/-- Concatenation formula for `mlwgListStep` along `l₁ ++ l₂`. -/
theorem mlwgListStep_append (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (l₁ l₂ : List (Fin (n / m) × Fin (n / m))) (x : GridSpace n) (ω : ℕ → GridSpace m × ℝ) :
    mlwgListStep hm V τ (l₁ ++ l₂) x ω =
      mlwgListStep hm V τ l₂ (mlwgListStep hm V τ l₁ x ω) (fun s ↦ ω (s + l₁.length)) := by
  induction l₁ generalizing x ω with
  | nil => simp
  | cons i rest ih =>
    simp only [List.cons_append, mlwgListStep_cons, List.length_cons, ih]
    exact congrArg _ (funext fun s ↦ congrArg ω (by omega))

/-- Joint measurability of `mlwgListStep` in `(x, ω)` when `V` and `∇ V` are measurable. -/
theorem measurable_uncurry_mlwgListStep (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) (τ : ℝ)
    (blocks : List (Fin (n / m) × Fin (n / m))) :
    Measurable (fun q : GridSpace n × (ℕ → GridSpace m × ℝ) ↦
      mlwgListStep hm V τ blocks q.1 q.2) := by
  induction blocks with
  | nil => exact measurable_fst
  | cons i rest ih =>
    have hω0 : Measurable (fun q : GridSpace n × (ℕ → GridSpace m × ℝ) ↦ q.2 0) :=
      (measurable_pi_apply 0).comp measurable_snd
    have h0 : Measurable (fun q : GridSpace n × (ℕ → GridSpace m × ℝ) ↦
        mlwgBlockStep hm V τ i q.1 (q.2 0)) :=
      (measurable_uncurry_mlwgBlockStep hm hV hGradV τ i).comp (measurable_fst.prodMk hω0)
    have hshift : Measurable
        (fun q : GridSpace n × (ℕ → GridSpace m × ℝ) ↦ fun s : ℕ ↦ q.2 (s + 1)) :=
      measurable_pi_iff.mpr fun s ↦ (measurable_pi_apply (s + 1)).comp measurable_snd
    exact ih.comp (h0.prodMk hshift)

private lemma map_head_tail_mlwgNoiseStreamMeasure (m : ℕ) :
    (mlwgNoiseStreamMeasure m).map (fun ω ↦ (ω 0, fun s : ℕ ↦ ω (s + 1))) =
      (mlwgStepNoiseMeasure m).prod (mlwgNoiseStreamMeasure m) := by
  let P : ℕ → Measure (GridSpace m × ℝ) := fun _ ↦ mlwgStepNoiseMeasure m
  have h0_mem : (0 : ℕ) ∈ (range Nat.succ)ᶜ := by simp
  let i₀ : ↥(range Nat.succ)ᶜ := ⟨0, h0_mem⟩
  have hφ : Measurable (fun y : ↥(range Nat.succ)ᶜ → GridSpace m × ℝ ↦ y i₀) :=
    measurable_pi_apply i₀
  have hψ : Measurable
      (fun y : ↥(range Nat.succ) → GridSpace m × ℝ ↦
        fun s : ℕ ↦ y (⟨s + 1, s, rfl⟩ : ↥(range Nat.succ))) :=
    measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (⟨s + 1, s, rfl⟩ : ↥(range Nat.succ))
  have hind : IndepFun (fun ω : ℕ → _ ↦ ω 0) (fun ω (s : ℕ) ↦ ω (s + 1)) (Measure.infinitePi P) :=
    (TauCeti.Probability.indepFun_domRestrict_infinitePi P disjoint_compl_left).comp hφ hψ
  rw [mlwgNoiseStreamMeasure_def, hind.map_prod_eq_prod_map_map
    (measurable_pi_apply 0).aemeasurable
    (measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (s + 1)).aemeasurable,
    Measure.infinitePi_map_eval, Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective]

/-- Pushing forward `mlwgNoiseStreamMeasure m` along `mlwgListStep` recovers `mlwgListKernel`. -/
theorem map_mlwgListStep_eq_mlwgListKernel (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) (τ : ℝ)
    (blocks : List (Fin (n / m) × Fin (n / m))) (x : GridSpace n) :
    (mlwgNoiseStreamMeasure m).map (mlwgListStep hm V τ blocks x) =
      mlwgListKernel hm V τ blocks x := by
  induction blocks generalizing x with
  | nil =>
    rw [mlwgListKernel_nil, Kernel.id_apply,
      show mlwgListStep hm V τ [] x = fun _ ↦ x from rfl, Measure.map_const, measure_univ,
      one_smul]
  | cons i rest ih =>
    have hrest_meas := measurable_uncurry_mlwgListStep hm hV hGradV τ rest
    have hstep_meas := measurable_mlwgBlockStep hm hV hGradV τ i x
    have hht_meas : Measurable (fun ω : ℕ → GridSpace m × ℝ ↦ (ω 0, fun s : ℕ ↦ ω (s + 1))) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (s + 1))
    have hcomb_meas : Measurable (fun p : (GridSpace m × ℝ) × (ℕ → GridSpace m × ℝ) ↦
        mlwgListStep hm V τ rest (mlwgBlockStep hm V τ i x p.1) p.2) :=
      hrest_meas.comp ((hstep_meas.comp measurable_fst).prodMk measurable_snd)
    change (mlwgNoiseStreamMeasure m).map
        ((fun p : _ × _ ↦ mlwgListStep hm V τ rest (mlwgBlockStep hm V τ i x p.1) p.2) ∘
          fun ω ↦ (ω 0, fun s : ℕ ↦ ω (s + 1))) = _
    rw [← Measure.map_map hcomb_meas hht_meas, map_head_tail_mlwgNoiseStreamMeasure m,
      mlwgListKernel_cons]
    ext s hs
    rw [Measure.map_apply hcomb_meas hs, Measure.prod_apply (hcomb_meas hs),
      Kernel.comp_apply' _ _ _ hs,
      mlwgBlockKernel_apply_eq_map_mlwgBlockStep hm hV hGradV τ i x,
      lintegral_map (Kernel.measurable_coe _ hs) hstep_meas]
    refine lintegral_congr fun ξu ↦ ?_
    have hy_meas : Measurable (mlwgListStep hm V τ rest (mlwgBlockStep hm V τ i x ξu)) :=
      hrest_meas.comp (Measurable.prodMk (measurable_const (a := mlwgBlockStep hm V τ i x ξu))
        measurable_id)
    rw [← ih (mlwgBlockStep hm V τ i x ξu), Measure.map_apply hy_meas hs]; rfl

/-- Deterministic `k`-cycle MLwG trajectory driven by `ω`. -/
noncomputable def mlwgCycleIter (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ) (k : ℕ)
    (x : GridSpace n) (ω : ℕ → GridSpace m × ℝ) : GridSpace n :=
  mlwgListStep hm V τ ((List.replicate k (mlwgCanonicalBlocks n m)).flatten) x ω

/-- Defining formula for `mlwgCycleIter`. -/
theorem mlwgCycleIter_def (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ) (k : ℕ)
    (x : GridSpace n) (ω : ℕ → GridSpace m × ℝ) :
    mlwgCycleIter hm V τ k x ω =
      mlwgListStep hm V τ ((List.replicate k (mlwgCanonicalBlocks n m)).flatten) x ω := by rfl

@[simp] theorem mlwgCycleIter_zero (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ) (x : GridSpace n)
    (ω : ℕ → GridSpace m × ℝ) : mlwgCycleIter hm V τ 0 x ω = x := by rfl

/-- Joint measurability of `mlwgCycleIter` in `(x, ω)` when `V` and `∇ V` are measurable. -/
theorem measurable_uncurry_mlwgCycleIter (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) (τ : ℝ) (k : ℕ) :
    Measurable (fun q : GridSpace n × (ℕ → GridSpace m × ℝ) ↦ mlwgCycleIter hm V τ k q.1 q.2) :=
  measurable_uncurry_mlwgListStep hm hV hGradV τ _

private lemma mlwgListKernel_replicate_flatten (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ) (k : ℕ) :
    mlwgListKernel hm V τ ((List.replicate k (mlwgCanonicalBlocks n m)).flatten) =
      mlwgCycleKernel hm V τ ^ k := by
  induction k with
  | zero => simp [Kernel.one_def]
  | succ k ih =>
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, mlwgListKernel_append,
      ih, ← mlwgCycleKernel_def]
    exact (pow_succ' (mlwgCycleKernel hm V τ) k).symm

/-- Pushing forward `mlwgNoiseStreamMeasure m` along `mlwgCycleIter` yields
`(mlwgCycleKernel hm V τ ^ k) x`. -/
theorem map_mlwgCycleIter_eq_pow_mlwgCycleKernel (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) (τ : ℝ) (k : ℕ) (x : GridSpace n) :
    (mlwgNoiseStreamMeasure m).map (mlwgCycleIter hm V τ k x) =
      (mlwgCycleKernel hm V τ ^ k) x := by
  have hdef : mlwgCycleIter hm V τ k x =
      mlwgListStep hm V τ ((List.replicate k (mlwgCanonicalBlocks n m)).flatten) x :=
    funext (mlwgCycleIter_def hm V τ k x)
  rw [hdef, map_mlwgListStep_eq_mlwgListKernel hm hV hGradV τ _ x,
    mlwgListKernel_replicate_flatten]

/-- Pushing forward an initial distribution `μ₀` paired independently with `mlwgNoiseStreamMeasure`
along `mlwgCycleIter` yields `(mlwgCycleKernel hm V τ ^ k) ∘ₘ μ₀`. -/
theorem map_mlwgCycleIter_prod_eq_comp (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) (τ : ℝ) (k : ℕ)
    (μ₀ : Measure (GridSpace n)) :
    (μ₀.prod (mlwgNoiseStreamMeasure m)).map (fun q ↦ mlwgCycleIter hm V τ k q.1 q.2) =
      (mlwgCycleKernel hm V τ ^ k) ∘ₘ μ₀ := by
  have hm_iter := measurable_uncurry_mlwgCycleIter hm hV hGradV τ k
  ext s hs
  rw [Measure.map_apply hm_iter hs, Measure.prod_apply (hm_iter hs),
    Measure.bind_apply hs (Kernel.aemeasurable _)]
  refine lintegral_congr fun x ↦ ?_
  have hx_meas : Measurable (mlwgCycleIter hm V τ k x) :=
    hm_iter.comp (Measurable.prodMk (measurable_const (a := x)) measurable_id)
  rw [← map_mlwgCycleIter_eq_pow_mlwgCycleKernel hm hV hGradV τ k x, Measure.map_apply hx_meas hs]
  rfl

end CycleKernelsAndTrajectories

end Papers.arxiv_2409_09810
