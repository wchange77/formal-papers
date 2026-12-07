module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Becker, Konstantinos Panagiotou,
   "Limit Laws for Consensus Protocols on the Complete Graph", arXiv:2605.19131 (v2),
   https://arxiv.org/abs/2605.19131v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.MonotoneCoupling
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Process.MarkovChain

/-!
# Consensus Protocols on the Complete Graph: Core Definitions

This module formalizes the stochastic consensus model, majority-type update functions, auxiliary
periodic/injective limit functions `g` and `h`, runtime and dominating-opinion observables, and
asymptotic/stochastic-dominance notions from Section 1 (`ssec:model`, `sec: proof overview`, and
`subsec: technical preliminaries`) of Julian Becker and Konstantinos Panagiotou,
*Limit Laws for Consensus Protocols on the Complete Graph* (`arXiv:2605.19131v2`).

## Main declarations

* `Papers.arxiv_2605_19131.Opinion`: the two competing vertex opinions `X` and `Y`.
* `Papers.arxiv_2605_19131.IsMajorityTypeWith` and `IsMajorityType`: majority-type update
  functions `f : ℝ → ℝ` on `[0, 1]`.
* `Papers.arxiv_2605_19131.auxG` and `auxH`: the auxiliary iterated-limit functions `g` and
  `h(x) = g(x) + x` governing runtime fluctuations.
* `Papers.arxiv_2605_19131.consensusLaw` and `IsConsensusProcess`: canonical Markov-chain law and
  process predicate for `X_{t+1} ~ Bin(n, f(X_t / n))` starting from `X_0 = x₀`.
* `Papers.arxiv_2605_19131.consensusTimeENat`, `consensusTime`, and `dominatingOpinion`: the
  consensus runtime `R_n(X_0)` and eventually dominating opinion `D_n(X_0)`.
* `Papers.arxiv_2605_19131.StochasticallyBounded`, `IsLittleOStar`, and `StochLe`: stochastic
  boundedness `O_P`, the four-parameter `o⋆(1)` asymptotic regime, and tail stochastic dominance
  `≲`.

## Source correspondence

* Section 1 (`main.tex:104`) and Section 1.1 (`\label{ssec:model}`, lines 131–177, 262–266):
  `StochasticallyBounded`, `IsInitialConfig`, `consensusLaw`, `IsConsensusProcess`, `consensusTime`,
  `dominatingOpinion`, `IsMajorityTypeWith`, and `auxG`.
* Section 1.2 (`\label{sec: proof overview}`, lines 378–513): `cltMean`, `cltVar`, `middleConst`,
  `IsLittleOStar`, and `StochLe`.
* Section 1.3 (`\label{subsec: technical preliminaries}`, lines 533–549): `auxGInner`, `auxG`, and
  `auxH`.

## Formalization notes

None in this module; see `Papers/arxiv_2605_19131/README.md` for downstream statement notes.
-/

public section

namespace Papers.arxiv_2605_19131

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal Topology unitInterval

/-! ### Opinions and Majority-Type Update Functions -/

/-- The two competing opinions `X` and `Y` in the binary consensus protocol. -/
inductive Opinion : Type
  /-- First opinion (`X`), tracked by the count `X_t`. -/
  | X
  /-- Second opinion (`Y`), tracked by the complementary count `Y_t = n - X_t`. -/
  | Y
  deriving DecidableEq, Repr

/-- Finite enumeration of the two opinions `X` and `Y`. -/
instance instFintypeOpinion : Fintype Opinion where
  elems := {Opinion.X, Opinion.Y}
  complete x := by cases x <;> simp

/-- `Opinion` has two distinct inhabitants. -/
instance instNontrivialOpinion : Nontrivial Opinion :=
  ⟨⟨Opinion.X, Opinion.Y, by decide⟩⟩

/-- A function `f : ℝ → ℝ` is a majority-type update function with parameters `(m, β, γ)` if `m
≥ 2`, `β > 0`, `γ > 1`, `f` maps `[0, 1]` into `[0, 1]`,
`f` is `C^{m + 1}` on `[0, 1]`, convex on `[0, 1/2]`, symmetric around `1/2` (`1 - f(1 - x) = f(x)`
on `[0, 1]`), and satisfies `f(x) = β x^m + O(x^{m+1})` as `x → 0⁺` inside `[0, 1]` together with
`f(1/2 + x) = 1/2 + γ x + O(x^2)` as `x → 0`. -/
structure IsMajorityTypeWith (f : ℝ → ℝ) (m : ℕ) (β γ : ℝ) : Prop where
  /-- Smoothness order parameter and boundary-decay order `m ≥ 2`. -/
  two_le_m : 2 ≤ m
  /-- Positive leading monomial coefficient `β > 0` at `0`. -/
  beta_pos : 0 < β
  /-- Instability slope `γ > 1` at the symmetric point `1/2`. -/
  gamma_gt_one : 1 < γ
  /-- Invariance of the unit interval `[0, 1]` under `f`. -/
  mapsTo : MapsTo f (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)
  /-- `(m + 1)`-times continuous differentiability of `f` on `[0, 1]`. -/
  contDiffOn : ContDiffOn ℝ (m + 1 : ℕ) f (Icc (0 : ℝ) 1)
  /-- Convexity of `f` on `[0, 1/2]`. -/
  convexOn : ConvexOn ℝ (Icc (0 : ℝ) (1 / 2)) f
  /-- Symmetry `1 - f(1 - x) = f(x)` around `1/2` on `[0, 1]`. -/
  symm : ∀ x ∈ Icc (0 : ℝ) 1, 1 - f (1 - x) = f x
  /-- Polynomial behavior `f(x) = β x^m + O(x^{m+1})` near `0` in `[0, 1]`. -/
  isBigO_zero :
    (fun x : ℝ ↦ f x - β * x ^ m) =O[𝓝[Icc (0 : ℝ) 1] 0] (fun x : ℝ ↦ x ^ (m + 1))
  /-- Linear expansion `f(1/2 + x) = 1/2 + γ x + O(x^2)` near `x = 0`. -/
  isBigO_half :
    (fun x : ℝ ↦ f (1 / 2 + x) - (1 / 2 + γ * x)) =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ 2)

/-- Existential predicate that `f` is a majority-type update function for some parameters
`(m, β, γ)`. -/
def IsMajorityType (f : ℝ → ℝ) : Prop :=
  ∃ m β γ, IsMajorityTypeWith f m β γ

/-- Unfolding characterization of `IsMajorityType`. -/
theorem isMajorityType_def (f : ℝ → ℝ) :
    IsMajorityType f = ∃ m β γ, IsMajorityTypeWith f m β γ := by rfl

@[simp]
theorem isMajorityType_iff {f : ℝ → ℝ} :
    IsMajorityType f ↔ ∃ m β γ, IsMajorityTypeWith f m β γ := by rfl

/-- Witness introduction for `IsMajorityType`. -/
theorem IsMajorityTypeWith.isMajorityType {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) : IsMajorityType f :=
  ⟨m, β, γ, hf⟩

/-! ### Auxiliary Iterated-Limit Functions `g` and `h` -/

/-- The `(a, b)`-approximant `b - a - log_m |ln f^{(b)}(1/2 - γ^{-a - x})|` appearing inside the
double limit defining `g(x)`. -/
noncomputable def auxGInnerTerm (f : ℝ → ℝ) (m : ℕ) (γ : ℝ) (a : ℕ) (x : ℝ) (b : ℕ) : ℝ :=
  (b : ℝ) - (a : ℝ) - Real.logb (m : ℝ) |Real.log (f^[b] (1 / 2 - γ ^ (-(a : ℝ) - x)))|

/-- Definitional unfolding of `auxGInnerTerm`. -/
theorem auxGInnerTerm_def (f : ℝ → ℝ) (m : ℕ) (γ : ℝ) (a : ℕ) (x : ℝ) (b : ℕ) :
    auxGInnerTerm f m γ a x b =
      (b : ℝ) - (a : ℝ) - Real.logb (m : ℝ) |Real.log (f^[b] (1 / 2 - γ ^ (-(a : ℝ) - x)))| := by
  rfl

@[simp]
theorem auxGInnerTerm_apply (f : ℝ → ℝ) (m : ℕ) (γ : ℝ) (a : ℕ) (x : ℝ) (b : ℕ) :
    auxGInnerTerm f m γ a x b =
      (b : ℝ) - (a : ℝ) - Real.logb (m : ℝ) |Real.log (f^[b] (1 / 2 - γ ^ (-(a : ℝ) - x)))| := by
  rfl

/-- The inner limit `lim_{b → ∞} (b - a - log_m |ln f^{(b)}(1/2 - γ^{-a - x})|)`. Convergence of
this limit for majority-type `f` is proved in `SchroderLimit.lean`. -/
noncomputable def auxGInner (f : ℝ → ℝ) (m : ℕ) (γ : ℝ) (a : ℕ) (x : ℝ) : ℝ :=
  limUnder atTop (auxGInnerTerm f m γ a x)

/-- Definitional unfolding of `auxGInner`. -/
theorem auxGInner_def (f : ℝ → ℝ) (m : ℕ) (γ : ℝ) (a : ℕ) (x : ℝ) :
    auxGInner f m γ a x = limUnder atTop (auxGInnerTerm f m γ a x) := by rfl

/-- The auxiliary function
`g(x) = 1 - x + lim_{a → ∞} lim_{b → ∞} (b - a - log_m |ln f^{(b)}(1/2 - γ^{-a-x})|)`
governing the periodic fluctuations of the runtime. -/
noncomputable def auxG (f : ℝ → ℝ) (m : ℕ) (γ : ℝ) (x : ℝ) : ℝ :=
  1 - x + limUnder atTop (fun a : ℕ ↦ auxGInner f m γ a x)

/-- Definitional unfolding of `auxG`. -/
theorem auxG_def (f : ℝ → ℝ) (m : ℕ) (γ : ℝ) (x : ℝ) :
    auxG f m γ x = 1 - x + limUnder atTop (fun a : ℕ ↦ auxGInner f m γ a x) := by rfl

/-- The companion function `h(x) = g(x) + x`. -/
noncomputable def auxH (f : ℝ → ℝ) (m : ℕ) (γ : ℝ) (x : ℝ) : ℝ :=
  auxG f m γ x + x

/-- Definitional unfolding of `auxH`. -/
theorem auxH_def (f : ℝ → ℝ) (m : ℕ) (γ : ℝ) (x : ℝ) :
    auxH f m γ x = auxG f m γ x + x := by rfl

@[simp]
theorem auxH_sub_self (f : ℝ → ℝ) (m : ℕ) (γ : ℝ) (x : ℝ) :
    auxH f m γ x - x = auxG f m γ x := by
  simp [auxH]

/-! ### Consensus Protocol Markov Chain and Observables -/

/-- Clamped single-vertex adoption probability `f(x / n) ∈ [0, 1]` used to make the binomial
transition kernel total for arbitrary `(f, n, x)`. When `1 ≤ n`, `x ∈ [0, n]`, and `f` maps
`[0, 1]` into `[0, 1]`, this equals `f(x / n)` on the nose. -/
noncomputable def clampedUpdateProb (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : unitInterval :=
  projIcc (0 : ℝ) 1 zero_le_one
    (f (if n = 0 then 0 else (projIcc (0 : ℝ) 1 zero_le_one (x / (n : ℝ)) : ℝ)))

/-- Definitional unfolding of `clampedUpdateProb`. -/
theorem clampedUpdateProb_def (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    clampedUpdateProb f n x =
      projIcc (0 : ℝ) 1 zero_le_one
        (f (if n = 0 then 0 else (projIcc (0 : ℝ) 1 zero_le_one (x / (n : ℝ)) : ℝ))) := by rfl

@[simp]
theorem coe_clampedUpdateProb_of_mem_Icc {f : ℝ → ℝ} (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1))
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (n : ℝ)) :
    (clampedUpdateProb f n x : ℝ) = f (x / (n : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hdiv : x / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx.1 hnpos.le, (div_le_one hnpos).2 hx.2⟩
  simp only [clampedUpdateProb, hn0, ↓reduceIte, projIcc_of_mem zero_le_one hdiv]
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one (hf hdiv))

/-- Discrete Markov transition kernel `k ↦ Bin(n, f(k / n))` on `ℕ` for round `t ≥ 1` counts. -/
noncomputable def natConsensusKernel (f : ℝ → ℝ) (n : ℕ) : Kernel ℕ ℕ where
  toFun k := binomial n (clampedUpdateProb f n (k : ℝ))
  measurable' := Measurable.of_discrete

@[simp]
theorem natConsensusKernel_apply (f : ℝ → ℝ) (n k : ℕ) :
    natConsensusKernel f n k = binomial n (clampedUpdateProb f n (k : ℝ)) := by rfl

/-- `natConsensusKernel f n` is a Markov kernel for every `f` and `n`. -/
instance instIsMarkovKernelNatConsensusKernel (f : ℝ → ℝ) (n : ℕ) :
    IsMarkovKernel (natConsensusKernel f n) :=
  ⟨fun k ↦ by rw [natConsensusKernel_apply]; infer_instance⟩

/-- Trajectory map prepending a real initial state `x₀` at `t = 0` to an `ℕ`-valued round-`≥ 1`
sample path. -/
def prependInit (x₀ : ℝ) (w : ℕ → ℕ) : ℕ → ℝ
  | 0 => x₀
  | t + 1 => (w t : ℝ)

@[simp]
theorem prependInit_zero (x₀ : ℝ) (w : ℕ → ℕ) : prependInit x₀ w 0 = x₀ := by rfl

@[simp]
theorem prependInit_succ (x₀ : ℝ) (w : ℕ → ℕ) (t : ℕ) :
    prependInit x₀ w (t + 1) = (w t : ℝ) := by rfl

/-- `prependInit x₀` is measurable with respect to product σ-algebras. -/
@[fun_prop]
theorem measurable_prependInit (x₀ : ℝ) : Measurable (prependInit x₀) := by
  rw [measurable_pi_iff]
  intro t
  cases t with
  | zero => exact measurable_const
  | succ t =>
    change Measurable fun w : ℕ → ℕ ↦ (w t : ℝ)
    fun_prop

/-- Canonical path law on `ℕ → ℝ` of the consensus protocol with update function `f`, network size
`n`, and deterministic initial `X`-count `x₀ ∈ ℝ`: `X_0 = x₀`, `X_1 ~ Bin(n, f(x₀ / n))`, and
`X_{t+1} | X_0, …, X_t ~ Bin(n, f(X_t / n))`. -/
noncomputable def consensusLaw (f : ℝ → ℝ) (n : ℕ) (x₀ : ℝ) : Measure (ℕ → ℝ) :=
  (TauCeti.Probability.markovChainLaw
    (binomial n (clampedUpdateProb f n x₀)) (natConsensusKernel f n)).map (prependInit x₀)

/-- Definitional unfolding of `consensusLaw`. -/
theorem consensusLaw_def (f : ℝ → ℝ) (n : ℕ) (x₀ : ℝ) :
    consensusLaw f n x₀ =
      (TauCeti.Probability.markovChainLaw
        (binomial n (clampedUpdateProb f n x₀)) (natConsensusKernel f n)).map (prependInit x₀) := by
  rfl

/-- `consensusLaw f n x₀` is a probability measure on `ℕ → ℝ`. -/
instance instIsProbabilityMeasureConsensusLaw (f : ℝ → ℝ) (n : ℕ) (x₀ : ℝ) :
    IsProbabilityMeasure (consensusLaw f n x₀) :=
  ⟨by rw [consensusLaw, Measure.map_apply (measurable_prependInit x₀) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- Canonical coordinate process `t ↦ ω t` on path space `ℕ → ℝ`. -/
def coordProcess (t : ℕ) (ω : ℕ → ℝ) : ℝ := ω t

@[simp]
theorem coordProcess_apply (t : ℕ) (ω : ℕ → ℝ) : coordProcess t ω = ω t := by rfl

/-- Measurability of `coordProcess t`. -/
@[fun_prop]
theorem measurable_coordProcess (t : ℕ) : Measurable (coordProcess t) :=
  measurable_pi_apply t

/-- A real-valued discrete-time stochastic process `X : ℕ → Ω → ℝ` under `P` is a consensus
protocol with update function `f`, network size `n`, and initial configuration `x₀` if its path
distribution is `consensusLaw f n x₀`. -/
def IsConsensusProcess (f : ℝ → ℝ) (n : ℕ) (x₀ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) : Prop :=
  HasLaw (fun ω t ↦ X t ω) (consensusLaw f n x₀) P

/-- Definitional unfolding of `IsConsensusProcess`. -/
theorem isConsensusProcess_def (f : ℝ → ℝ) (n : ℕ) (x₀ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    IsConsensusProcess f n x₀ X P = HasLaw (fun ω t ↦ X t ω) (consensusLaw f n x₀) P := by rfl

@[simp]
theorem isConsensusProcess_iff {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} :
    IsConsensusProcess f n x₀ X P ↔ HasLaw (fun ω t ↦ X t ω) (consensusLaw f n x₀) P := by rfl

/-- The canonical coordinate process on `ℕ → ℝ` realizes `consensusLaw f n x₀`. -/
theorem isConsensusProcess_coordProcess (f : ℝ → ℝ) (n : ℕ) (x₀ : ℝ) :
    IsConsensusProcess f n x₀ coordProcess (consensusLaw f n x₀) :=
  ⟨aemeasurable_id, Measure.map_id⟩

/-- Number of vertices `Y_t = n - X_t` holding opinion `Y` at round `t`. -/
def minorityCount {Ω : Type*} (n : ℕ) (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ) - X t ω

@[simp]
theorem minorityCount_apply {Ω : Type*} (n : ℕ) (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    minorityCount n X t ω = (n : ℝ) - X t ω := by rfl

/-- Number of vertices `M_t = max(X_t, Y_t)` holding the majority opinion at round `t`. -/
def majorityCount {Ω : Type*} (n : ℕ) (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  max (X t ω) (minorityCount n X t ω)

@[simp]
theorem majorityCount_apply {Ω : Type*} (n : ℕ) (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    majorityCount n X t ω = max (X t ω) ((n : ℝ) - X t ω) := by rfl

/-- Extended-natural consensus runtime
`inf {t ∈ ℕ : X_t = n ∨ Y_t = n} ∈ ℕ∞`, taking value `⊤` if consensus is never reached. -/
noncomputable def consensusTimeENat {Ω : Type*} (n : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) : ℕ∞ :=
  ⨅ t ∈ {t : ℕ | X t ω = (n : ℝ) ∨ minorityCount n X t ω = (n : ℝ)}, (t : ℕ∞)

/-- Definitional unfolding of `consensusTimeENat`. -/
theorem consensusTimeENat_def {Ω : Type*} (n : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    consensusTimeENat n X ω =
      ⨅ t ∈ {t : ℕ | X t ω = (n : ℝ) ∨ minorityCount n X t ω = (n : ℝ)}, (t : ℕ∞) := by rfl

/-- Natural-valued consensus runtime `R_n(X_0)` (`ssec:model`, line 147). For majority-type `f` and
`n ≥ 1`, `consensusTimeENat n X ω < ⊤` holds almost surely (`MarkovCoupling.lean`), so
`(consensusTime n X ω : ℕ∞) = consensusTimeENat n X ω` almost surely. -/
noncomputable def consensusTime {Ω : Type*} (n : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) : ℕ :=
  (consensusTimeENat n X ω).toNat

/-- Definitional unfolding of `consensusTime`. -/
theorem consensusTime_def {Ω : Type*} (n : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    consensusTime n X ω = (consensusTimeENat n X ω).toNat := by rfl

/-- Canonical runtime observable `R_n(x₀)` on path space `ℕ → ℝ` under `consensusLaw f n x₀`. -/
noncomputable abbrev canonicalRuntime (n : ℕ) : (ℕ → ℝ) → ℕ :=
  consensusTime n coordProcess

/-- Eventually dominating opinion `D_n(X_0) : Option Opinion` (`ssec:model`, lines 149–152),
returning `some Opinion.X` when `X` uniquely reaches unanimity, `some Opinion.Y` when `Y` uniquely
reaches unanimity, and `none` on the null event where neither or both occur. -/
noncomputable def dominatingOpinion {Ω : Type*} (n : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    Option Opinion := by
  classical
  exact
    if (∃ t : ℕ, X t ω = (n : ℝ)) ∧ ¬ (∃ t : ℕ, minorityCount n X t ω = (n : ℝ)) then
      some Opinion.X
    else if (∃ t : ℕ, minorityCount n X t ω = (n : ℝ)) ∧ ¬ (∃ t : ℕ, X t ω = (n : ℝ)) then
      some Opinion.Y
    else
      none

/-- Definitional characterization of `dominatingOpinion = some Opinion.X`. -/
@[simp]
theorem dominatingOpinion_eq_some_X_iff {Ω : Type*} {n : ℕ} {X : ℕ → Ω → ℝ} {ω : Ω} :
    dominatingOpinion n X ω = some Opinion.X ↔
      (∃ t : ℕ, X t ω = (n : ℝ)) ∧ ¬ (∃ t : ℕ, minorityCount n X t ω = (n : ℝ)) := by
  classical
  unfold dominatingOpinion
  split_ifs with hX hY
  · exact iff_of_true rfl hX
  · exact iff_of_false (by decide) hX
  · exact iff_of_false (by decide) hX

/-- Definitional characterization of `dominatingOpinion = some Opinion.Y`. -/
@[simp]
theorem dominatingOpinion_eq_some_Y_iff {Ω : Type*} {n : ℕ} {X : ℕ → Ω → ℝ} {ω : Ω} :
    dominatingOpinion n X ω = some Opinion.Y ↔
      (∃ t : ℕ, minorityCount n X t ω = (n : ℝ)) ∧ ¬ (∃ t : ℕ, X t ω = (n : ℝ)) := by
  classical
  unfold dominatingOpinion
  split_ifs with hX hY
  · refine iff_of_false (by decide) ?_
    rintro ⟨_, hnotX⟩
    exact hnotX hX.1
  · exact iff_of_true rfl hY
  · exact iff_of_false (by decide) hY

/-! ### CLT Parameters, Asymptotic Notations, and Stochastic Dominance -/

/-- Rescaled CLT mean `μ_t = γ^t d` after `t` rounds. -/
def cltMean (γ d : ℝ) (t : ℕ) : ℝ :=
  γ ^ t * d

@[simp]
theorem cltMean_apply (γ d : ℝ) (t : ℕ) : cltMean γ d t = γ ^ t * d := by rfl

/-- Rescaled CLT variance `σ_t^2 = (γ^{2t} - 1) / (4(γ^2 - 1))` as a nonnegative real. -/
noncomputable def cltVar (γ : ℝ) (t : ℕ) : ℝ≥0 :=
  Real.toNNReal ((γ ^ (2 * t) - 1) / (4 * (γ ^ 2 - 1)))

@[simp]
theorem coe_cltVar_of_gt_one {γ : ℝ} (hγ : 1 < γ) (t : ℕ) :
    (cltVar γ t : ℝ) = (γ ^ (2 * t) - 1) / (4 * (γ ^ 2 - 1)) := by
  rw [cltVar, Real.coe_toNNReal]
  refine div_nonneg ?_ ?_
  · linarith [one_le_pow₀ hγ.le (n := 2 * t)]
  · nlinarith

/-- Limiting Gaussian variance `1 / (4(γ^2 - 1))` of `Z` in Theorems 1.2 and 1.3. -/
noncomputable def asympVar (γ : ℝ) : ℝ≥0 :=
  Real.toNNReal (1 / (4 * (γ ^ 2 - 1)))

@[simp]
theorem coe_asympVar_of_gt_one {γ : ℝ} (hγ : 1 < γ) :
    (asympVar γ : ℝ) = 1 / (4 * (γ ^ 2 - 1)) := by
  rw [asympVar, Real.coe_toNNReal]
  exact div_nonneg zero_le_one (by nlinarith)

/-- Concentration constant `c_γ = 1 + γ / (γ - 1)^2` in Lemma 1.9. -/
noncomputable def middleConst (γ : ℝ) : ℝ :=
  1 + γ / (γ - 1) ^ 2

@[simp]
theorem middleConst_apply (γ : ℝ) : middleConst γ = 1 + γ / (γ - 1) ^ 2 := by rfl

/-- Initial configuration condition `X_0(n) = n / 2 + d √n + o(√n)` as `n → ∞`
(`ssec:model`, line 137). -/
def IsInitialConfig (d : ℝ) (x₀ : ℕ → ℝ) : Prop :=
  (fun n : ℕ ↦ x₀ n - ((n : ℝ) / 2 + d * √(n : ℝ))) =o[atTop] (fun n : ℕ ↦ √(n : ℝ))

/-- Definitional unfolding of `IsInitialConfig`. -/
theorem isInitialConfig_def (d : ℝ) (x₀ : ℕ → ℝ) :
    IsInitialConfig d x₀ =
      ((fun n : ℕ ↦ x₀ n - ((n : ℝ) / 2 + d * √(n : ℝ))) =o[atTop] (fun n : ℕ ↦ √(n : ℝ))) := by
  rfl

@[simp]
theorem isInitialConfig_iff {d : ℝ} {x₀ : ℕ → ℝ} :
    IsInitialConfig d x₀ ↔
      (fun n : ℕ ↦ x₀ n - ((n : ℝ) / 2 + d * √(n : ℝ))) =o[atTop] (fun n : ℕ ↦ √(n : ℝ)) := by
  rfl

/-- Stochastic boundedness `W_n = O_P(a_n)` (Section 1, line 104): for every `ε > 0` there exist
`C_ε` and `n_ε` such that `P(|W_n| ≥ C_ε a_n) ≤ ε` for all `n ≥ n_ε`. -/
def StochasticallyBounded {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (W : ∀ n, Ω n → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (P n).real {ω | C * a n ≤ |W n ω|} ≤ ε

/-- Definitional unfolding of `StochasticallyBounded`. -/
theorem stochasticallyBounded_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (W : ∀ n, Ω n → ℝ) (a : ℕ → ℝ) :
    StochasticallyBounded P W a =
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        (P n).real {ω | C * a n ≤ |W n ω|} ≤ ε) := by rfl

@[simp]
theorem stochasticallyBounded_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → ℝ} {a : ℕ → ℝ} :
    StochasticallyBounded P W a ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        (P n).real {ω | C * a n ≤ |W n ω|} ≤ ε := by rfl

/-- Iterated four-parameter asymptotic `F(a, b, C, n) = o⋆(1)` as `n → ∞`, `C → ∞`, `b → ∞`,
`a → ∞` (Section 1.2, lines 475–483). -/
def IsLittleOStar (F : ℕ → ℕ → ℝ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ a₀ : ℕ, ∀ a ≥ a₀,
      ∃ b₀ : ℕ, ∀ b ≥ b₀,
        ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀,
          ∃ n₀ : ℕ, ∀ n ≥ n₀, |F a b C n| ≤ ε

/-- Definitional unfolding of `IsLittleOStar`. -/
theorem isLittleOStar_def (F : ℕ → ℕ → ℝ → ℕ → ℝ) :
    IsLittleOStar F =
      (∀ ε : ℝ, 0 < ε →
        ∃ a₀ : ℕ, ∀ a ≥ a₀,
          ∃ b₀ : ℕ, ∀ b ≥ b₀,
            ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀,
              ∃ n₀ : ℕ, ∀ n ≥ n₀, |F a b C n| ≤ ε) := by rfl

@[simp]
theorem isLittleOStar_iff {F : ℕ → ℕ → ℝ → ℕ → ℝ} :
    IsLittleOStar F ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ a₀ : ℕ, ∀ a ≥ a₀,
          ∃ b₀ : ℕ, ∀ b ≥ b₀,
            ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀,
              ∃ n₀ : ℕ, ∀ n ≥ n₀, |F a b C n| ≤ ε := by rfl

/-- An event family `E_{a, b, C, n}` holds with probability `1 - o⋆(1)` (Section 1.2, line 483). -/
def HoldsWithProbOneSubOStar {Ω : ℕ → ℕ → ℝ → ℕ → Type*}
    [∀ a b C n, MeasurableSpace (Ω a b C n)]
    (P : ∀ a b C n, Measure (Ω a b C n)) (E : ∀ a b C n, Set (Ω a b C n)) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ a₀ : ℕ, ∀ a ≥ a₀,
      ∃ b₀ : ℕ, ∀ b ≥ b₀,
        ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀,
          ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 - ε ≤ (P a b C n).real (E a b C n)

/-- Definitional unfolding of `HoldsWithProbOneSubOStar`. -/
theorem holdsWithProbOneSubOStar_def {Ω : ℕ → ℕ → ℝ → ℕ → Type*}
    [∀ a b C n, MeasurableSpace (Ω a b C n)]
    (P : ∀ a b C n, Measure (Ω a b C n)) (E : ∀ a b C n, Set (Ω a b C n)) :
    HoldsWithProbOneSubOStar P E =
      (∀ ε : ℝ, 0 < ε →
        ∃ a₀ : ℕ, ∀ a ≥ a₀,
          ∃ b₀ : ℕ, ∀ b ≥ b₀,
            ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀,
              ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 - ε ≤ (P a b C n).real (E a b C n)) := by rfl

@[simp]
theorem holdsWithProbOneSubOStar_iff {Ω : ℕ → ℕ → ℝ → ℕ → Type*}
    [∀ a b C n, MeasurableSpace (Ω a b C n)]
    {P : ∀ a b C n, Measure (Ω a b C n)} {E : ∀ a b C n, Set (Ω a b C n)} :
    HoldsWithProbOneSubOStar P E ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ a₀ : ℕ, ∀ a ≥ a₀,
          ∃ b₀ : ℕ, ∀ b ≥ b₀,
            ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀,
              ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 - ε ≤ (P a b C n).real (E a b C n) := by rfl

/-- Upper-tail stochastic dominance `Z₁ ≲ Z₂` (`P₁(Z₁ ≥ x) ≤ P₂(Z₂ ≥ x)` for all `x ∈ ℝ`,
Section 1.2, line 512). -/
def StochLe {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (Z₁ : Ω₁ → ℝ) (P₁ : Measure Ω₁) (Z₂ : Ω₂ → ℝ) (P₂ : Measure Ω₂) : Prop :=
  ∀ x : ℝ, P₁.real {ω | x ≤ Z₁ ω} ≤ P₂.real {ω | x ≤ Z₂ ω}

/-- Definitional unfolding of `StochLe`. -/
theorem stochLe_def {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (Z₁ : Ω₁ → ℝ) (P₁ : Measure Ω₁) (Z₂ : Ω₂ → ℝ) (P₂ : Measure Ω₂) :
    StochLe Z₁ P₁ Z₂ P₂ = ∀ x : ℝ, P₁.real {ω | x ≤ Z₁ ω} ≤ P₂.real {ω | x ≤ Z₂ ω} := by rfl

@[simp]
theorem stochLe_iff {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {Z₁ : Ω₁ → ℝ} {P₁ : Measure Ω₁} {Z₂ : Ω₂ → ℝ} {P₂ : Measure Ω₂} :
    StochLe Z₁ P₁ Z₂ P₂ ↔ ∀ x : ℝ, P₁.real {ω | x ≤ Z₁ ω} ≤ P₂.real {ω | x ≤ Z₂ ω} := by rfl

/-- First-order `IsStochasticallyDominated` between pushforward laws implies `StochLe`. -/
theorem stochLe_of_isStochasticallyDominated {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {Z₁ : Ω₁ → ℝ} {P₁ : Measure Ω₁}
    {Z₂ : Ω₂ → ℝ} {P₂ : Measure Ω₂} [IsFiniteMeasure P₂]
    (hZ₁ : AEMeasurable Z₁ P₁) (hZ₂ : AEMeasurable Z₂ P₂)
    (hdom : IsStochasticallyDominated (P₁.map Z₁) (P₂.map Z₂)) :
    StochLe Z₁ P₁ Z₂ P₂ := by
  intro x
  simp only [measureReal_def]
  change (P₁ (Z₁ ⁻¹' Ici x)).toReal ≤ (P₂ (Z₂ ⁻¹' Ici x)).toReal
  rw [← Measure.map_apply_of_aemeasurable hZ₁ measurableSet_Ici,
    ← Measure.map_apply_of_aemeasurable hZ₂ measurableSet_Ici]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (hdom.measure_upperSet_le measurableSet_Ici (IsUpperSet.Ici x))

end Papers.arxiv_2605_19131
