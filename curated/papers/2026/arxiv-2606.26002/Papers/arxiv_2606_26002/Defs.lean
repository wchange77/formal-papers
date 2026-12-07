module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamar Hibatallah Baghdadi, Kawther Guoual
   Belhamidi, Sara Belhadj, Aissa Boulmerka, Nadir Farhi, "Hierarchical Reinforcement Learning
   for Neural Network Compression (HiReLC): Pruning and Quantization", arXiv:2606.26002 (v1),
   https://arxiv.org/abs/2606.26002v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Set.ProjIcc

/-!
# HiReLC Core Compression, Sensitivity, Action Decoding, and Surrogate Definitions

This module defines the architectural compression assignments, parameter-weighted retained-size
fractions, multi-objective constraints, empirical Fisher sensitivity scores, discrete action
decoders, ensemble consensus voting, and surrogate/logit-MSE proxies of `arXiv:2606.26002v1`
(*Hierarchical Reinforcement Learning for Neural Network Compression (HiReLC): Pruning and
Quantization*), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_26002.QuantType`, `Granularity`, `HLAStrategy`, `AgentTier`: discrete
  compression types, granularity modes, high-level strategies, and hierarchy tiers.
* `Papers.arxiv_2606_26002.BlockArchitecture`, `KernelAssignment`, `NetworkAssignment`:
  block-kernel network decomposition and per-kernel compression assignments.
* `Papers.arxiv_2606_26002.kernelRetainedFraction`, `blockRetainedFraction`,
  `globalRetainedFraction`, `compressionRatio`, `modelSizeReduction`: parameter-weighted
  retained-size fractions, effective compression ratio, and model-size reduction.
* `Papers.arxiv_2606_26002.empiricalFisher`, `blockFisherSum`, `maxBlockFisher`,
  `blockSensitivityScore`: empirical Fisher information and max-normalized block sensitivity.
* `Papers.arxiv_2606_26002.decodeBitwidth`, `decodeKeepRatio`, `decodeKernelAction`,
  `consensusCoord`, `softmaxAgentWeight`, `logitMSE`, `encodeKernelFeatures`, `surrogateLoss`:
  discrete action decoding, ensemble voting, online softmax weights, and surrogate proxies.

## Source correspondence

* Section 3.1 (`sec:compression_function`, `eq:optimization_objective`, `eq:constraints`,
  `eq:lla_action`, `eq:bits_decode`, `eq:prune_decode`): `main.tex:261-516`.
* Section 3.3 (`eq:fisher`, `eq:sensitivity_score`): `main.tex:668-695`.
* Section 3.4 (`eq:voting`, `eq:weight_update`): `main.tex:712-755`.
* Section 3.5 (`eq:compression_ratio`, `eq:global_cr`): `main.tex:869-893`.
* Section 3.6 (`eq:logit_mse`, `eq:surrogate_loss`): `main.tex:906-973`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_26002

/-- Reference FP32 bitwidth $b_0 = 32$ used to normalize retained storage fractions. -/
def fp32Bitwidth : ℕ := 32

@[simp]
theorem fp32Bitwidth_eq : fp32Bitwidth = 32 := by rfl

/-- Shared discretization resolution $D = 14$ ($15$ discrete levels $\{0, \dots, 14\}$) for
low-level bitwidth and pruning action coordinates. -/
def defaultActionResolution : ℕ := 14

@[simp]
theorem defaultActionResolution_eq : defaultActionResolution = 14 := by rfl

/-- Numeric representation format $\tau_{i,k} \in \{\mathrm{INT}, \mathrm{FLOAT}\}$ for a
compressed kernel. -/
inductive QuantType where
  /-- Symmetric signed integer quantization. -/
  | int
  /-- Asymmetric floating-point range quantization. -/
  | float
  deriving DecidableEq, Repr

/-- Numeric indicator of `QuantType` (`0` for `int`, `1` for `float`) used in surrogate input
feature vectors. -/
def QuantType.surrogateCode : QuantType → ℝ
  | .int => 0
  | .float => 1

@[simp]
theorem QuantType.surrogateCode_int : QuantType.int.surrogateCode = 0 := by rfl

@[simp]
theorem QuantType.surrogateCode_float : QuantType.float.surrogateCode = 1 := by rfl

/-- Scale granularity mode $\mu_{i,k}$ for mixed-precision kernel quantization. -/
inductive Granularity where
  /-- Single per-tensor maximum-absolute-value scale. -/
  | uniform
  /-- Logarithmic-domain quantization with sign restoration. -/
  | log
  /-- Independent scale per output channel. -/
  | perChannel
  /-- Per-channel sign-magnitude quantization with $(b - 1)$ magnitude bits. -/
  | learned
  deriving DecidableEq, Repr

/-- Numeric encoding $\{0, 0.33, 0.67, 1.0\}$ of `Granularity` used by the surrogate MLP. -/
noncomputable def Granularity.surrogateCode : Granularity → ℝ
  | .uniform => 0
  | .log => 33 / 100
  | .perChannel => 67 / 100
  | .learned => 1

@[simp]
theorem Granularity.surrogateCode_uniform : Granularity.uniform.surrogateCode = 0 := by rfl

@[simp]
theorem Granularity.surrogateCode_log : Granularity.log.surrogateCode = 33 / 100 := by rfl

@[simp]
theorem Granularity.surrogateCode_perChannel :
    Granularity.perChannel.surrogateCode = 67 / 100 := by rfl

@[simp]
theorem Granularity.surrogateCode_learned : Granularity.learned.surrogateCode = 1 := by rfl

/-- High-level compression strategy preference $\sigma_i$ assigned to a compressible block. -/
inductive HLAStrategy where
  /-- Quantization-focused block compression preference. -/
  | quantization
  /-- Structured-pruning-focused block compression preference. -/
  | pruning
  /-- Joint unconstrained pruning and quantization preference. -/
  | auto
  deriving DecidableEq, Repr

/-- Scalar strategy code $p_i$ encoding an `HLAStrategy` inside low-level observations. -/
def HLAStrategy.code : HLAStrategy → ℝ
  | .quantization => 0
  | .pruning => 1
  | .auto => 2

@[simp]
theorem HLAStrategy.code_quantization : HLAStrategy.quantization.code = 0 := by rfl

@[simp]
theorem HLAStrategy.code_pruning : HLAStrategy.pruning.code = 1 := by rfl

@[simp]
theorem HLAStrategy.code_auto : HLAStrategy.auto.code = 2 := by rfl

/-- Hierarchy tier index $\ell \in \{\mathrm{LLA}, \mathrm{HLA}\}$ in the discounted return
objective. -/
inductive AgentTier where
  /-- Per-block low-level compression controller tier. -/
  | lla
  /-- Network-level high-level budget controller tier. -/
  | hla
  deriving DecidableEq, Repr

/-- Decomposition of a parametric neural network into $N$ compressible blocks $\{B_i\}_{i=1}^N$,
each containing $K_i$ kernels with FP32 parameter counts $P_{i,k}$. -/
@[ext]
structure BlockArchitecture where
  /-- Number $N$ of compressible blocks in the parsed network. -/
  numBlocks : ℕ
  /-- Number $K_i$ of parametric kernels inside block $B_i$. -/
  numKernels : Fin numBlocks → ℕ
  /-- Uncompressed FP32 parameter count $P_{i,k}$ of kernel $k$ in block $B_i$. -/
  paramCount : ∀ i : Fin numBlocks, Fin (numKernels i) → ℕ

/-- Total kernel count $K_{\mathrm{tot}} = \sum_{i=1}^N K_i$ across all blocks. -/
def BlockArchitecture.totalKernels (arch : BlockArchitecture) : ℕ :=
  ∑ i : Fin arch.numBlocks, arch.numKernels i

@[simp]
theorem BlockArchitecture.totalKernels_apply (arch : BlockArchitecture) :
    arch.totalKernels = ∑ i : Fin arch.numBlocks, arch.numKernels i := by rfl

/-- Block FP32 parameter count $P_i = \sum_{k=1}^{K_i} P_{i,k}$. -/
def BlockArchitecture.blockParamCount (arch : BlockArchitecture)
    (i : Fin arch.numBlocks) : ℕ :=
  ∑ k : Fin (arch.numKernels i), arch.paramCount i k

theorem BlockArchitecture.blockParamCount_def (arch : BlockArchitecture) :
    arch.blockParamCount = fun i ↦ ∑ k : Fin (arch.numKernels i), arch.paramCount i k := by rfl

@[simp]
theorem BlockArchitecture.blockParamCount_apply (arch : BlockArchitecture)
    (i : Fin arch.numBlocks) :
    arch.blockParamCount i = ∑ k : Fin (arch.numKernels i), arch.paramCount i k := by rfl

/-- Global FP32 parameter count $P = \sum_{i=1}^N P_i$ across the network. -/
def BlockArchitecture.totalParamCount (arch : BlockArchitecture) : ℕ :=
  ∑ i : Fin arch.numBlocks, arch.blockParamCount i

@[simp]
theorem BlockArchitecture.totalParamCount_apply (arch : BlockArchitecture) :
    arch.totalParamCount = ∑ i : Fin arch.numBlocks, arch.blockParamCount i := by rfl

/-- Compression decision tuple $c_{i,k} = (b_{i,k}, \rho_{i,k}, \tau_{i,k}, \mu_{i,k})$
assigned to an individual parametric kernel. -/
@[ext]
structure KernelAssignment where
  /-- Quantization bitwidth $b_{i,k}$. -/
  bitwidth : ℕ
  /-- Fraction $\rho_{i,k} \in (0, 1]$ of output channels retained after structured pruning. -/
  keepRatio : ℝ
  /-- Numeric quantization format $\tau_{i,k}$. -/
  quantType : QuantType
  /-- Quantization scale granularity $\mu_{i,k}$. -/
  granularity : Granularity

/-- Full network compression assignment $\mathbf{c} = \{c_{i,k}\}$ across all blocks and
kernels of `arch`. -/
abbrev NetworkAssignment (arch : BlockArchitecture) : Type :=
  ∀ i : Fin arch.numBlocks, Fin (arch.numKernels i) → KernelAssignment

/-- Effective retained-storage fraction $\nu_{i,k} = (b_{i,k} / 32) \cdot \rho_{i,k}$ of a
single compressed kernel relative to FP32. -/
noncomputable def kernelRetainedFraction (c : KernelAssignment) : ℝ :=
  (c.bitwidth : ℝ) / (fp32Bitwidth : ℝ) * c.keepRatio

theorem kernelRetainedFraction_def :
    kernelRetainedFraction = fun c ↦
      (c.bitwidth : ℝ) / (fp32Bitwidth : ℝ) * c.keepRatio := by rfl

@[simp]
theorem kernelRetainedFraction_apply (c : KernelAssignment) :
    kernelRetainedFraction c = (c.bitwidth : ℝ) / 32 * c.keepRatio := by
  simp [kernelRetainedFraction]

/-- Parameter-weighted block retained-size fraction
$\bar{\nu}_i = P_i^{-1} \sum_{k=1}^{K_i} P_{i,k} \nu_{i,k}$. -/
noncomputable def blockRetainedFraction (arch : BlockArchitecture) (i : Fin arch.numBlocks)
    (c : Fin (arch.numKernels i) → KernelAssignment) : ℝ :=
  (∑ k : Fin (arch.numKernels i),
    (arch.paramCount i k : ℝ) * kernelRetainedFraction (c k)) /
    (arch.blockParamCount i : ℝ)

theorem blockRetainedFraction_def (arch : BlockArchitecture) (i : Fin arch.numBlocks) :
    blockRetainedFraction arch i = fun c ↦
      (∑ k : Fin (arch.numKernels i),
        (arch.paramCount i k : ℝ) * kernelRetainedFraction (c k)) /
        (arch.blockParamCount i : ℝ) := by rfl

@[simp]
theorem blockRetainedFraction_apply (arch : BlockArchitecture) (i : Fin arch.numBlocks)
    (c : Fin (arch.numKernels i) → KernelAssignment) :
    blockRetainedFraction arch i c =
      (∑ k : Fin (arch.numKernels i),
        (arch.paramCount i k : ℝ) * kernelRetainedFraction (c k)) /
        (arch.blockParamCount i : ℝ) := by rfl

/-- Parameter-weighted global retained-size fraction
$\bar{\nu} = P^{-1} \sum_{i=1}^N P_i \bar{\nu}_i$. -/
noncomputable def globalRetainedFraction (arch : BlockArchitecture)
    (c : NetworkAssignment arch) : ℝ :=
  (∑ i : Fin arch.numBlocks,
    (arch.blockParamCount i : ℝ) * blockRetainedFraction arch i (c i)) /
    (arch.totalParamCount : ℝ)

theorem globalRetainedFraction_def (arch : BlockArchitecture) :
    globalRetainedFraction arch = fun c ↦
      (∑ i : Fin arch.numBlocks,
        (arch.blockParamCount i : ℝ) * blockRetainedFraction arch i (c i)) /
        (arch.totalParamCount : ℝ) := by rfl

@[simp]
theorem globalRetainedFraction_apply (arch : BlockArchitecture)
    (c : NetworkAssignment arch) :
    globalRetainedFraction arch c =
      (∑ i : Fin arch.numBlocks,
        (arch.blockParamCount i : ℝ) * blockRetainedFraction arch i (c i)) /
        (arch.totalParamCount : ℝ) := by rfl

/-- Parameter-weighted mean $\bar{R} = P^{-1} \sum_{i=1}^N P_i R_i$ of per-block target
retained-size fractions. -/
noncomputable def blockTargetMean (arch : BlockArchitecture)
    (R : Fin arch.numBlocks → ℝ) : ℝ :=
  (∑ i : Fin arch.numBlocks, (arch.blockParamCount i : ℝ) * R i) /
    (arch.totalParamCount : ℝ)

theorem blockTargetMean_def (arch : BlockArchitecture) :
    blockTargetMean arch = fun R ↦
      (∑ i : Fin arch.numBlocks, (arch.blockParamCount i : ℝ) * R i) /
        (arch.totalParamCount : ℝ) := by rfl

@[simp]
theorem blockTargetMean_apply (arch : BlockArchitecture) (R : Fin arch.numBlocks → ℝ) :
    blockTargetMean arch R =
      (∑ i : Fin arch.numBlocks, (arch.blockParamCount i : ℝ) * R i) /
        (arch.totalParamCount : ℝ) := by rfl

/-- Effective global parameter-storage compression ratio $\mathrm{CR} = 1 / \bar{\nu}$. -/
noncomputable def compressionRatio (arch : BlockArchitecture)
    (c : NetworkAssignment arch) : ℝ :=
  1 / globalRetainedFraction arch c

theorem compressionRatio_def (arch : BlockArchitecture) :
    compressionRatio arch = fun c ↦ 1 / globalRetainedFraction arch c := by rfl

@[simp]
theorem compressionRatio_apply (arch : BlockArchitecture) (c : NetworkAssignment arch) :
    compressionRatio arch c = 1 / globalRetainedFraction arch c := by rfl

/-- Model-size reduction $\mathrm{MSR} = 1 - \bar{\nu}$ associated with a network compression
assignment. -/
noncomputable def modelSizeReduction (arch : BlockArchitecture)
    (c : NetworkAssignment arch) : ℝ :=
  1 - globalRetainedFraction arch c

theorem modelSizeReduction_def (arch : BlockArchitecture) :
    modelSizeReduction arch = fun c ↦ 1 - globalRetainedFraction arch c := by rfl

@[simp]
theorem modelSizeReduction_apply (arch : BlockArchitecture) (c : NetworkAssignment arch) :
    modelSizeReduction arch c = 1 - globalRetainedFraction arch c := by rfl

/-- Minimum per-kernel retained-size fraction
$\nu^{\min} = (b_{\min} / 32) \cdot (1 - \rho_{\max}^{\mathrm{prune}})$ under configured
bitwidth and pruning bounds. -/
noncomputable def configuredNuMin (bMin : ℕ) (ρMaxPrune : ℝ) : ℝ :=
  (bMin : ℝ) / (fp32Bitwidth : ℝ) * (1 - ρMaxPrune)

@[simp]
theorem configuredNuMin_apply (bMin : ℕ) (ρMaxPrune : ℝ) :
    configuredNuMin bMin ρMaxPrune = (bMin : ℝ) / 32 * (1 - ρMaxPrune) := by
  simp [configuredNuMin]

/-- Maximum per-kernel retained-size fraction
$\nu^{\max} = (b_{\max} / 32) \cdot (1 - \rho_{\min}^{\mathrm{prune}})$ under configured
bitwidth and pruning bounds. -/
noncomputable def configuredNuMax (bMax : ℕ) (ρMinPrune : ℝ) : ℝ :=
  (bMax : ℝ) / (fp32Bitwidth : ℝ) * (1 - ρMinPrune)

@[simp]
theorem configuredNuMax_apply (bMax : ℕ) (ρMinPrune : ℝ) :
    configuredNuMax bMax ρMinPrune = (bMax : ℝ) / 32 * (1 - ρMinPrune) := by
  simp [configuredNuMax]

/-- Multi-objective compression score
$\mathcal{F}(\mathbf{c}) = \alpha \mathcal{A} + \beta \mathcal{R} - \gamma \mathcal{V}$
combining post-compression validation accuracy, compression ratio, and reward-window
instability. -/
def multiObjectiveValue (α β γ compAcc cr stab : ℝ) : ℝ :=
  α * compAcc + β * cr - γ * stab

@[simp]
theorem multiObjectiveValue_apply (α β γ compAcc cr stab : ℝ) :
    multiObjectiveValue α β γ compAcc cr stab = α * compAcc + β * cr - γ * stab := by rfl

/-- Feasibility predicate requiring accuracy degradation at most $\Delta_{\mathrm{acc}}$ and
effective compression ratio at least $R_{\mathrm{target}}$. -/
def MeetsCompressionConstraints (baseAcc compAcc maxDrop cr targetCR : ℝ) : Prop :=
  baseAcc - compAcc ≤ maxDrop ∧ targetCR ≤ cr

@[simp]
theorem meetsCompressionConstraints_iff (baseAcc compAcc maxDrop cr targetCR : ℝ) :
    MeetsCompressionConstraints baseAcc compAcc maxDrop cr targetCR ↔
      baseAcc - compAcc ≤ maxDrop ∧ targetCR ≤ cr := by rfl

/-- Equivalent global target retained-size fraction $\bar{\nu}^* = 1 / R_{\mathrm{target}}$. -/
noncomputable def targetRetainedFraction (targetCR : ℝ) : ℝ :=
  1 / targetCR

@[simp]
theorem targetRetainedFraction_apply (targetCR : ℝ) :
    targetRetainedFraction targetCR = 1 / targetCR := by rfl

/-- Empirical Fisher information score
$\hat{F}(\theta_j) = n_s^{-1} \sum_{u=1}^{n_s} (\partial \mathcal{L}_u / \partial \theta_j)^2$
of a scalar parameter across $n_s$ calibration samples. -/
noncomputable def empiricalFisher {nSamples : ℕ} (grad : Fin nSamples → ℝ) : ℝ :=
  (∑ u : Fin nSamples, (grad u) ^ 2) / (nSamples : ℝ)

theorem empiricalFisher_def {nSamples : ℕ} :
    empiricalFisher (nSamples := nSamples) =
      fun grad ↦ (∑ u : Fin nSamples, (grad u) ^ 2) / (nSamples : ℝ) := by rfl

@[simp]
theorem empiricalFisher_apply {nSamples : ℕ} (grad : Fin nSamples → ℝ) :
    empiricalFisher grad = (∑ u : Fin nSamples, (grad u) ^ 2) / (nSamples : ℝ) := by rfl

/-- Aggregate empirical Fisher information $\sum_{\theta_j \in B_i} \hat{F}(\theta_j)$ summed
over all scalar parameters of a block. -/
noncomputable def blockFisherSum {numParams nSamples : ℕ}
    (grad : Fin numParams → Fin nSamples → ℝ) : ℝ :=
  ∑ j : Fin numParams, empiricalFisher (grad j)

@[simp]
theorem blockFisherSum_apply {numParams nSamples : ℕ}
    (grad : Fin numParams → Fin nSamples → ℝ) :
    blockFisherSum grad = ∑ j : Fin numParams, empiricalFisher (grad j) := by rfl

/-- Maximum block-level empirical Fisher score $\max_{i'} \sum_{\theta_j \in B_{i'}} \hat{F}$
over a nonempty collection of $N$ blocks. -/
noncomputable def maxBlockFisher {N : ℕ} [NeZero N] (blockFisher : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty blockFisher

theorem maxBlockFisher_def {N : ℕ} [NeZero N] :
    maxBlockFisher (N := N) = fun blockFisher ↦
      Finset.univ.sup' Finset.univ_nonempty blockFisher := by rfl

@[simp]
theorem maxBlockFisher_apply {N : ℕ} [NeZero N] (blockFisher : Fin N → ℝ) :
    maxBlockFisher blockFisher = Finset.univ.sup' Finset.univ_nonempty blockFisher := by rfl

/-- Max-normalized Fisher sensitivity score
$s_i = (\sum_{\theta_j \in B_i} \hat{F}(\theta_j)) /
\max_{i'} (\sum_{\theta_j \in B_{i'}} \hat{F}(\theta_j))$ of block $B_i$. -/
noncomputable def blockSensitivityScore {N : ℕ} [NeZero N]
    (blockFisher : Fin N → ℝ) (i : Fin N) : ℝ :=
  blockFisher i / maxBlockFisher blockFisher

theorem blockSensitivityScore_def {N : ℕ} [NeZero N] :
    blockSensitivityScore (N := N) = fun blockFisher i ↦
      blockFisher i / maxBlockFisher blockFisher := by rfl

@[simp]
theorem blockSensitivityScore_apply {N : ℕ} [NeZero N]
    (blockFisher : Fin N → ℝ) (i : Fin N) :
    blockSensitivityScore blockFisher i = blockFisher i / maxBlockFisher blockFisher := by rfl

/-- Real interval clipping operator $\mathrm{clip}(x, a, b) = \max(a, \min(b, x))$, agreeing
with `Set.projIcc a b h x` whenever $a \le b$. -/
def clipReal (lo hi x : ℝ) : ℝ :=
  max lo (min hi x)

theorem clipReal_def : clipReal = fun lo hi x ↦ max lo (min hi x) := by rfl

@[simp]
theorem clipReal_apply (lo hi x : ℝ) : clipReal lo hi x = max lo (min hi x) := by rfl

/-- Agreement between `clipReal` and Mathlib's canonical interval projection `Set.projIcc`. -/
theorem clipReal_eq_projIcc {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) :
    clipReal lo hi x = (Set.projIcc lo hi h x : ℝ) := by
  simp [clipReal, Set.coe_projIcc]

/-- Four-coordinate discrete low-level action
$\mathbf{a}_{i,k} = (\delta_b, \delta_\rho, \delta_\tau, \delta_\mu)$ for a single kernel at
discretization resolution $D$. -/
@[ext]
structure LLAKernelAction (D : ℕ) where
  /-- Discrete bitwidth action index $\delta_b \in \{0, \dots, D\}$. -/
  bitIdx : Fin (D + 1)
  /-- Discrete pruning action index $\delta_\rho \in \{0, \dots, D\}$. -/
  pruneIdx : Fin (D + 1)
  /-- Discrete quantization-type index $\delta_\tau \in \{0, 1\}$. -/
  typeIdx : Fin 2
  /-- Discrete scale-granularity index $\delta_\mu \in \{0, 1, 2, 3\}$. -/
  granIdx : Fin 4
  deriving DecidableEq, Repr

/-- Decoded integer bitwidth
$b_{i,k} = \mathrm{clip}(b_{\min,i} + \lfloor \delta_b (b_{\max} - b_{\min,i}) / D \rfloor,
b_{\min,i}, b_{\max})$. -/
noncomputable def decodeBitwidth (D bMinBlock bMax δb : ℕ) : ℕ :=
  (max (bMinBlock : ℤ)
    (min (bMax : ℤ)
      ((bMinBlock : ℤ) +
        ⌊(δb : ℝ) * ((bMax : ℝ) - (bMinBlock : ℝ)) / (D : ℝ)⌋))).toNat

theorem decodeBitwidth_def :
    decodeBitwidth = fun (D bMinBlock bMax δb : ℕ) ↦
      (max (bMinBlock : ℤ)
        (min (bMax : ℤ)
          ((bMinBlock : ℤ) +
            ⌊(δb : ℝ) * ((bMax : ℝ) - (bMinBlock : ℝ)) / (D : ℝ)⌋))).toNat := by rfl

@[simp]
theorem decodeBitwidth_apply (D bMinBlock bMax δb : ℕ) :
    decodeBitwidth D bMinBlock bMax δb =
      (max (bMinBlock : ℤ)
        (min (bMax : ℤ)
          ((bMinBlock : ℤ) +
            ⌊(δb : ℝ) * ((bMax : ℝ) - (bMinBlock : ℝ)) / (D : ℝ)⌋))).toNat := by rfl

/-- Decoded channel keep-ratio
$\rho_{i,k} = \mathrm{clip}(1 - [\rho_{\min}^{\mathrm{prune}} + (\delta_\rho / D)
(\rho_{\max,i} - \rho_{\min}^{\mathrm{prune}})], 1 - \rho_{\max,i},
1 - \rho_{\min}^{\mathrm{prune}})$. -/
noncomputable def decodeKeepRatio (D : ℕ) (ρMinPrune ρMaxBlock : ℝ) (δρ : ℕ) : ℝ :=
  clipReal (1 - ρMaxBlock) (1 - ρMinPrune)
    (1 - (ρMinPrune + (δρ : ℝ) / (D : ℝ) * (ρMaxBlock - ρMinPrune)))

theorem decodeKeepRatio_def :
    decodeKeepRatio = fun (D : ℕ) (ρMinPrune ρMaxBlock : ℝ) (δρ : ℕ) ↦
      clipReal (1 - ρMaxBlock) (1 - ρMinPrune)
        (1 - (ρMinPrune + (δρ : ℝ) / (D : ℝ) * (ρMaxBlock - ρMinPrune))) := by rfl

@[simp]
theorem decodeKeepRatio_apply (D : ℕ) (ρMinPrune ρMaxBlock : ℝ) (δρ : ℕ) :
    decodeKeepRatio D ρMinPrune ρMaxBlock δρ =
      clipReal (1 - ρMaxBlock) (1 - ρMinPrune)
        (1 - (ρMinPrune + (δρ : ℝ) / (D : ℝ) * (ρMaxBlock - ρMinPrune))) := by rfl

/-- Decoded quantization type with optional global override $\tau^*$. -/
def decodeQuantType (override : Option QuantType) (δτ : Fin 2) : QuantType :=
  match override with
  | some τ => τ
  | none => if δτ.val = 0 then .int else .float

@[simp]
theorem decodeQuantType_some (τ : QuantType) (δτ : Fin 2) :
    decodeQuantType (some τ) δτ = τ := by rfl

@[simp]
theorem decodeQuantType_none (δτ : Fin 2) :
    decodeQuantType none δτ = if δτ.val = 0 then .int else .float := by rfl

/-- Decoded scale granularity with optional global override $\mu^*$. -/
def decodeGranularity (override : Option Granularity) (δμ : Fin 4) : Granularity :=
  match override with
  | some μ => μ
  | none =>
    match δμ.val with
    | 0 => .uniform
    | 1 => .log
    | 2 => .perChannel
    | _ => .learned

@[simp]
theorem decodeGranularity_some (μ : Granularity) (δμ : Fin 4) :
    decodeGranularity (some μ) δμ = μ := by rfl

@[simp]
theorem decodeGranularity_none (δμ : Fin 4) :
    decodeGranularity none δμ =
      match δμ.val with
      | 0 => .uniform
      | 1 => .log
      | 2 => .perChannel
      | _ => .learned := by rfl

/-- Block-level compression budget $\mathcal{B}_i$ emitted by the high-level controller to
constrain downstream per-kernel action decoding and observations. -/
@[ext]
structure BlockBudget where
  /-- Target retained-size fraction $R_i \in (0, 1]$. -/
  targetRetained : ℝ
  /-- Block-level maximum channel-pruning fraction $\rho_{\max,i}$. -/
  maxPrune : ℝ
  /-- Block-level minimum quantization bitwidth $b_{\min,i}$. -/
  minBitwidth : ℕ
  /-- Preferred compression strategy $\sigma_i$. -/
  strategy : HLAStrategy
  /-- Block-level allowed accuracy drop $\Delta_{\mathrm{acc},i}$. -/
  allowedDrop : ℝ

/-- Full per-kernel action decoder mapping an `LLAKernelAction` and active bounds/overrides to
a `KernelAssignment`. -/
noncomputable def decodeKernelAction (D bMinBlock bMax : ℕ) (ρMinPrune ρMaxBlock : ℝ)
    (typeOverride : Option QuantType) (granOverride : Option Granularity)
    (a : LLAKernelAction D) : KernelAssignment where
  bitwidth := decodeBitwidth D bMinBlock bMax a.bitIdx.val
  keepRatio := decodeKeepRatio D ρMinPrune ρMaxBlock a.pruneIdx.val
  quantType := decodeQuantType typeOverride a.typeIdx
  granularity := decodeGranularity granOverride a.granIdx

@[simp]
theorem decodeKernelAction_bitwidth (D bMinBlock bMax : ℕ) (ρMinPrune ρMaxBlock : ℝ)
    (typeOverride : Option QuantType) (granOverride : Option Granularity)
    (a : LLAKernelAction D) :
    (decodeKernelAction D bMinBlock bMax ρMinPrune ρMaxBlock
      typeOverride granOverride a).bitwidth =
      decodeBitwidth D bMinBlock bMax a.bitIdx.val := by rfl

@[simp]
theorem decodeKernelAction_keepRatio (D bMinBlock bMax : ℕ) (ρMinPrune ρMaxBlock : ℝ)
    (typeOverride : Option QuantType) (granOverride : Option Granularity)
    (a : LLAKernelAction D) :
    (decodeKernelAction D bMinBlock bMax ρMinPrune ρMaxBlock
      typeOverride granOverride a).keepRatio =
      decodeKeepRatio D ρMinPrune ρMaxBlock a.pruneIdx.val := by rfl

@[simp]
theorem decodeKernelAction_quantType (D bMinBlock bMax : ℕ) (ρMinPrune ρMaxBlock : ℝ)
    (typeOverride : Option QuantType) (granOverride : Option Granularity)
    (a : LLAKernelAction D) :
    (decodeKernelAction D bMinBlock bMax ρMinPrune ρMaxBlock
      typeOverride granOverride a).quantType =
      decodeQuantType typeOverride a.typeIdx := by rfl

@[simp]
theorem decodeKernelAction_granularity (D bMinBlock bMax : ℕ) (ρMinPrune ρMaxBlock : ℝ)
    (typeOverride : Option QuantType) (granOverride : Option Granularity)
    (a : LLAKernelAction D) :
    (decodeKernelAction D bMinBlock bMax ρMinPrune ρMaxBlock
      typeOverride granOverride a).granularity =
      decodeGranularity granOverride a.granIdx := by rfl

/-- Per-kernel action decoder restricted by the active `BlockBudget` bounds $(b_{\min,i},
\rho_{\max,i})$ emitted by the high-level controller. -/
noncomputable def decodeKernelActionWithBudget (D bMax : ℕ) (ρMinPrune : ℝ)
    (budget : BlockBudget) (typeOverride : Option QuantType)
    (granOverride : Option Granularity) (a : LLAKernelAction D) : KernelAssignment :=
  decodeKernelAction D budget.minBitwidth bMax ρMinPrune budget.maxPrune
    typeOverride granOverride a

@[simp]
theorem decodeKernelActionWithBudget_apply (D bMax : ℕ) (ρMinPrune : ℝ)
    (budget : BlockBudget) (typeOverride : Option QuantType)
    (granOverride : Option Granularity) (a : LLAKernelAction D) :
    decodeKernelActionWithBudget D bMax ρMinPrune budget typeOverride granOverride a =
      decodeKernelAction D budget.minBitwidth bMax ρMinPrune budget.maxPrune
        typeOverride granOverride a := by rfl

/-- Weighted consensus vote $\mathrm{round}(\sum_{j=1}^{n_a} w_j a^{(j)})$ on a discrete action
coordinate across an ensemble of $n_a$ policies. -/
noncomputable def consensusCoord {nAgents : ℕ} (w : Fin nAgents → ℝ)
    (a : Fin nAgents → ℕ) : ℤ :=
  round (∑ j : Fin nAgents, w j * (a j : ℝ))

theorem consensusCoord_def {nAgents : ℕ} :
    consensusCoord (nAgents := nAgents) = fun w a ↦
      round (∑ j : Fin nAgents, w j * (a j : ℝ)) := by rfl

@[simp]
theorem consensusCoord_apply {nAgents : ℕ} (w : Fin nAgents → ℝ) (a : Fin nAgents → ℕ) :
    consensusCoord w a = round (∑ j : Fin nAgents, w j * (a j : ℝ)) := by rfl

/-- Confidence-based online softmax ensemble weight
$w_j^{(t+1)} = \exp(\lambda \bar{r}_j^{(t)}) / \sum_{j'} \exp(\lambda \bar{r}_{j'}^{(t)})$. -/
noncomputable def softmaxAgentWeight {nAgents : ℕ} (temp : ℝ)
    (avgReward : Fin nAgents → ℝ) (j : Fin nAgents) : ℝ :=
  Real.exp (temp * avgReward j) / ∑ j' : Fin nAgents, Real.exp (temp * avgReward j')

theorem softmaxAgentWeight_def {nAgents : ℕ} :
    softmaxAgentWeight (nAgents := nAgents) = fun temp avgReward j ↦
      Real.exp (temp * avgReward j) /
        ∑ j' : Fin nAgents, Real.exp (temp * avgReward j') := by rfl

@[simp]
theorem softmaxAgentWeight_apply {nAgents : ℕ} (temp : ℝ) (avgReward : Fin nAgents → ℝ)
    (j : Fin nAgents) :
    softmaxAgentWeight temp avgReward j =
      Real.exp (temp * avgReward j) /
        ∑ j' : Fin nAgents, Real.exp (temp * avgReward j') := by rfl

/-- Cold-start logit mean-squared error proxy
$\mathrm{MSE}_{\mathrm{logit}} = |\mathcal{X}_c|^{-1} \sum_{\mathbf{x} \in \mathcal{X}_c}
\|f_{\boldsymbol{\theta}'}(\mathbf{x}) - f_{\boldsymbol{\theta}_0}(\mathbf{x})\|_2^2$ on
calibration logit vectors. -/
noncomputable def logitMSE {numSamples numClasses : ℕ}
    (compLogits baseLogits : Fin numSamples → EuclideanSpace ℝ (Fin numClasses)) : ℝ :=
  (∑ x : Fin numSamples, ‖compLogits x - baseLogits x‖ ^ 2) / (numSamples : ℝ)

@[simp]
theorem logitMSE_apply {numSamples numClasses : ℕ}
    (compLogits baseLogits : Fin numSamples → EuclideanSpace ℝ (Fin numClasses)) :
    logitMSE compLogits baseLogits =
      (∑ x : Fin numSamples, ‖compLogits x - baseLogits x‖ ^ 2) / (numSamples : ℝ) := by rfl

/-- Five-dimensional surrogate input encoding of a single `KernelAssignment`:
$(b_{i,k} / 10, \rho_{i,k}, \tau_{i,k}, \mu_{i,k}, \text{joint indicator})$. -/
noncomputable def encodeKernelFeatures (c : KernelAssignment) : Fin 5 → ℝ
  | ⟨0, _⟩ => (c.bitwidth : ℝ) / 10
  | ⟨1, _⟩ => c.keepRatio
  | ⟨2, _⟩ => c.quantType.surrogateCode
  | ⟨3, _⟩ => c.granularity.surrogateCode
  | ⟨_, _⟩ => if c.keepRatio < 1 ∧ c.bitwidth < 8 then 1 else 1 / 2

@[simp]
theorem encodeKernelFeatures_zero (c : KernelAssignment) :
    encodeKernelFeatures c 0 = (c.bitwidth : ℝ) / 10 := by rfl

@[simp]
theorem encodeKernelFeatures_one (c : KernelAssignment) :
    encodeKernelFeatures c 1 = c.keepRatio := by rfl

@[simp]
theorem encodeKernelFeatures_two (c : KernelAssignment) :
    encodeKernelFeatures c 2 = c.quantType.surrogateCode := by rfl

@[simp]
theorem encodeKernelFeatures_three (c : KernelAssignment) :
    encodeKernelFeatures c 3 = c.granularity.surrogateCode := by rfl

@[simp]
theorem encodeKernelFeatures_four (c : KernelAssignment) :
    encodeKernelFeatures c 4 =
      if c.keepRatio < 1 ∧ c.bitwidth < 8 then 1 else 1 / 2 := by rfl

/-- Surrogate mean-squared regression loss
$\mathcal{L}_{\mathrm{surr}} = |\mathcal{B}_{\mathrm{rep}}|^{-1}
\sum_{(\mathbf{c}, a) \in \mathcal{B}_{\mathrm{rep}}} (\hat{f}(\mathbf{c}) - a)^2$. -/
noncomputable def surrogateLoss {bufSize : ℕ} (pred actual : Fin bufSize → ℝ) : ℝ :=
  (∑ u : Fin bufSize, (pred u - actual u) ^ 2) / (bufSize : ℝ)

@[simp]
theorem surrogateLoss_apply {bufSize : ℕ} (pred actual : Fin bufSize → ℝ) :
    surrogateLoss pred actual =
      (∑ u : Fin bufSize, (pred u - actual u) ^ 2) / (bufSize : ℝ) := by rfl

end Papers.arxiv_2606_26002
