module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Makki, Mohamed-Slim Alouini,
   "Coded-Caching using Adaptive Transmission", arXiv:2103.07234 (v1),
   https://arxiv.org/abs/2103.07234. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# System Model and Rate/Power Allocation for Adaptive Coded-Caching

This module formalizes the two-cache wireless coded-caching system model (Section II) and the
rate-splitting, power-partitioning, and Rayleigh-fading channel-gain setup (Section III) of
Behrooz Makki and Mohamed-Slim Alouini, *"Coded-Caching using Adaptive Transmission"*
(`arXiv:2103.07234v1`), under standard Lean axioms.

During the low-traffic (LT) placement phase, a server transmits sub-packets `[X₁, X̃₁]` and
`[X₂, X̃₂]` of length `L` to cache nodes `C₁` and `C₂` over independent links with power `P` and
Rayleigh fading parameters `λ₁, λ₂ > 0`. During the high-traffic (HT) delivery phase, when `C₁`
and `C₂` request distinct packets `X` and `X̃`, the server broadcasts a single superimposed
sub-packet `S(t) = α X₂(t) + √(1 - α²) X̃₁(t)` of length `L`, halving the HT backhaul load.

## Main declarations

- `Papers.arxiv_2103_07234.CodedCachingParams`: system parameters `(λ₁, λ₂, P, R, R̃)` with
  positivity and nonnegativity invariants, nonzero helper lemmas, and `paperBenchmark`.
- `Papers.arxiv_2103_07234.ResourceAllocation`: power-splitting parameter `α ∈ [0, 1]` and
  sub-packet rates `(R₁, R₂, R̃₁, R̃₂)` with quadratic power-weight bounds.
- `Papers.arxiv_2103_07234.IsFeasibleAllocation`: rate-sum feasibility `R₁ + R₂ = 2R` and
  `R̃₁ + R̃₂ = 2R̃`, together with `equalRateSplit`, `uniformPowerEqualRateSplit`, and
  `cornerRateSplit`.
- `Papers.arxiv_2103_07234.superimposedSignal`,
  `Papers.arxiv_2103_07234.superimposedSignal_power_weights`,
  `Papers.arxiv_2103_07234.ltReceivedSignal`, `Papers.arxiv_2103_07234.htReceivedSignal`,
  `Papers.arxiv_2103_07234.sicResidualSignal`, `Papers.arxiv_2103_07234.sicResidualSignal_eq`,
  `Papers.arxiv_2103_07234.htBackhaulLoadRatio`,
  `Papers.arxiv_2103_07234.rate_sum_of_natPartition`: physical signal relations, peak backhaul
  load ratio, and nat-partition rate conservation.
- `Papers.arxiv_2103_07234.RayleighFadingNetwork`: probability space carrying independent
  exponential channel gains `g₁ᴸᵀ, g₁ᴴᵀ ~ Exp(λ₁)` and `g₂ᴸᵀ, g₂ᴴᵀ ~ Exp(λ₂)`, independence
  and almost-sure positivity lemmas, and the explicit product-measure realization
  `Papers.arxiv_2103_07234.canonicalRayleighNetwork`.

## Source correspondence

- Section II (Eqs. (1)–(2), `main.tex:503–519`): `CodedCachingParams`, `ResourceAllocation`,
  `superimposedSignal`, `superimposedSignal_power_weights`, `ltReceivedSignal`,
  `htReceivedSignal`, `htBackhaulLoadRatio`, `RayleighFadingNetwork`, `canonicalRayleighNetwork`.
- Section III (Eqs. (3)–(4) and (6), `main.tex:528–541, 551–553`): `IsFeasibleAllocation`,
  `equalRateSplit`, `uniformPowerEqualRateSplit`, `cornerRateSplit`, `sicResidualSignal`,
  `sicResidualSignal_eq`, `rate_sum_of_natPartition`.
- Section IV (`main.tex:653–663`): `paperBenchmark` (`λ₁ = 1`, `λ₂ = 1 / 10`, `P = 10`,
  `R = R̃ = 1`).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2103_07234

/-! ### System parameters -/

/-- System parameters for the two-cache Rayleigh-fading coded-caching network: fading rate
parameters `λ₁, λ₂ > 0`, maximum transmit power `P > 0`, and packet rates `R, R̃ ≥ 0`. -/
@[ext]
structure CodedCachingParams where
  /-- Rayleigh fading rate parameter `λ₁ > 0` for the server-to-cache-1 link. -/
  lambda1 : ℝ
  /-- Rayleigh fading rate parameter `λ₂ > 0` for the server-to-cache-2 link. -/
  lambda2 : ℝ
  /-- Server maximum transmit power `P > 0`. -/
  power : ℝ
  /-- Target code rate `R ≥ 0` (in nats per channel use) for the first packet. -/
  rate1 : ℝ
  /-- Target code rate `R̃ ≥ 0` (in nats per channel use) for the second packet. -/
  rate2 : ℝ
  /-- Positivity of the first link fading rate `λ₁ > 0`. -/
  lambda1_pos : 0 < lambda1
  /-- Positivity of the second link fading rate `λ₂ > 0`. -/
  lambda2_pos : 0 < lambda2
  /-- Positivity of the server transmit power `P > 0`. -/
  power_pos : 0 < power
  /-- Nonnegativity of the first packet rate `R ≥ 0`. -/
  rate1_nonneg : 0 ≤ rate1
  /-- Nonnegativity of the second packet rate `R̃ ≥ 0`. -/
  rate2_nonneg : 0 ≤ rate2

namespace CodedCachingParams

/-- Nonzero witness for the first link fading rate `λ₁`. -/
theorem lambda1_ne_zero (params : CodedCachingParams) : params.lambda1 ≠ 0 :=
  params.lambda1_pos.ne'

/-- Nonzero witness for the second link fading rate `λ₂`. -/
theorem lambda2_ne_zero (params : CodedCachingParams) : params.lambda2 ≠ 0 :=
  params.lambda2_pos.ne'

/-- Nonzero witness for the server transmit power `P`. -/
theorem power_ne_zero (params : CodedCachingParams) : params.power ≠ 0 :=
  params.power_pos.ne'

end CodedCachingParams

export CodedCachingParams (lambda1_ne_zero lambda2_ne_zero power_ne_zero)

/-- Benchmark parameter configuration (`λ₁ = 1`, `λ₂ = 1 / 10`, `P = 10`, `R = R̃ = 1` npcu). -/
@[expose] def paperBenchmark : CodedCachingParams where
  lambda1 := 1
  lambda2 := 1 / 10
  power := 10
  rate1 := 1
  rate2 := 1
  lambda1_pos := by norm_num
  lambda2_pos := by norm_num
  power_pos := by norm_num
  rate1_nonneg := by norm_num
  rate2_nonneg := by norm_num

/-! ### Resource allocation and feasibility -/

/-- Adaptive power-partitioning parameter `α ∈ [0, 1]` and nonnegative sub-packet code rates
`(R₁, R₂, R̃₁, R̃₂)`. -/
@[ext]
structure ResourceAllocation where
  /-- Superposition amplitude coefficient `α ∈ [0, 1]` during the high-traffic phase. -/
  alpha : ℝ
  /-- Code rate `R₁ ≥ 0` assigned to the first sub-packet of packet `X`. -/
  r11 : ℝ
  /-- Code rate `R₂ ≥ 0` assigned to the second sub-packet of packet `X`. -/
  r12 : ℝ
  /-- Code rate `R̃₁ ≥ 0` assigned to the first sub-packet of packet `X̃`. -/
  r21 : ℝ
  /-- Code rate `R̃₂ ≥ 0` assigned to the second sub-packet of packet `X̃`. -/
  r22 : ℝ
  /-- Lower bound `0 ≤ α`. -/
  alpha_nonneg : 0 ≤ alpha
  /-- Upper bound `α ≤ 1`. -/
  alpha_le_one : alpha ≤ 1
  /-- Nonnegativity `0 ≤ R₁`. -/
  r11_nonneg : 0 ≤ r11
  /-- Nonnegativity `0 ≤ R₂`. -/
  r12_nonneg : 0 ≤ r12
  /-- Nonnegativity `0 ≤ R̃₁`. -/
  r21_nonneg : 0 ≤ r21
  /-- Nonnegativity `0 ≤ R̃₂`. -/
  r22_nonneg : 0 ≤ r22

namespace ResourceAllocation

/-- Nonnegativity of the high-traffic power fraction `α²`. -/
theorem alpha_sq_nonneg (alloc : ResourceAllocation) : 0 ≤ alloc.alpha ^ 2 :=
  sq_nonneg alloc.alpha

/-- Upper bound `α² ≤ 1` on the high-traffic power fraction. -/
theorem alpha_sq_le_one (alloc : ResourceAllocation) : alloc.alpha ^ 2 ≤ 1 := by
  nlinarith [alloc.alpha_nonneg, alloc.alpha_le_one]

/-- Nonnegativity of the complementary power fraction `1 - α²`. -/
theorem one_sub_alpha_sq_nonneg (alloc : ResourceAllocation) : 0 ≤ 1 - alloc.alpha ^ 2 :=
  sub_nonneg.mpr alloc.alpha_sq_le_one

/-- Upper bound `1 - α² ≤ 1` on the complementary power fraction. -/
theorem one_sub_alpha_sq_le_one (alloc : ResourceAllocation) : 1 - alloc.alpha ^ 2 ≤ 1 :=
  sub_le_self 1 alloc.alpha_sq_nonneg

end ResourceAllocation

export ResourceAllocation
  (alpha_sq_nonneg alpha_sq_le_one one_sub_alpha_sq_nonneg one_sub_alpha_sq_le_one)

/-- Feasibility predicate for a resource allocation `alloc` relative to `params`: the sub-packet
rates satisfy `R₁ + R₂ = 2R` and `R̃₁ + R̃₂ = 2R̃`. -/
@[expose] def IsFeasibleAllocation
    (params : CodedCachingParams) (alloc : ResourceAllocation) : Prop :=
  alloc.r11 + alloc.r12 = 2 * params.rate1 ∧ alloc.r21 + alloc.r22 = 2 * params.rate2

/-- Definitional unfolding of `IsFeasibleAllocation`. -/
lemma isFeasibleAllocation_def (params : CodedCachingParams) (alloc : ResourceAllocation) :
    IsFeasibleAllocation params alloc =
      (alloc.r11 + alloc.r12 = 2 * params.rate1 ∧ alloc.r21 + alloc.r22 = 2 * params.rate2) :=
  rfl

/-- Characterization of feasible rate-and-power allocations. -/
@[grind =]
theorem isFeasibleAllocation_iff (params : CodedCachingParams) (alloc : ResourceAllocation) :
    IsFeasibleAllocation params alloc ↔
      alloc.r11 + alloc.r12 = 2 * params.rate1 ∧ alloc.r21 + alloc.r22 = 2 * params.rate2 :=
  Iff.of_eq (isFeasibleAllocation_def params alloc)

/-- Equal sub-packet rate split `(R, R, R̃, R̃)` paired with an arbitrary power coefficient
`α ∈ [0, 1]`. -/
@[expose] def equalRateSplit (params : CodedCachingParams) (alpha : ℝ)
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) : ResourceAllocation where
  alpha := alpha
  r11 := params.rate1
  r12 := params.rate1
  r21 := params.rate2
  r22 := params.rate2
  alpha_nonneg := h0
  alpha_le_one := h1
  r11_nonneg := params.rate1_nonneg
  r12_nonneg := params.rate1_nonneg
  r21_nonneg := params.rate2_nonneg
  r22_nonneg := params.rate2_nonneg

/-- Every equal rate split is feasible. -/
theorem isFeasibleAllocation_equalRateSplit (params : CodedCachingParams) (alpha : ℝ)
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    IsFeasibleAllocation params (equalRateSplit params alpha h0 h1) := by
  rw [isFeasibleAllocation_iff]
  dsimp [equalRateSplit]
  exact ⟨(two_mul params.rate1).symm, (two_mul params.rate2).symm⟩

/-- Non-adaptive baseline combining uniform power allocation `α = √2 / 2` with equal rate
splitting `(R, R, R̃, R̃)`. -/
@[expose] def uniformPowerEqualRateSplit (params : CodedCachingParams) : ResourceAllocation :=
  equalRateSplit params (Real.sqrt 2 / 2) (by positivity)
    (by
      rw [div_le_one (by norm_num)]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)

/-- The uniform-power equal-rate baseline allocation is feasible. -/
theorem isFeasibleAllocation_uniformPowerEqualRateSplit (params : CodedCachingParams) :
    IsFeasibleAllocation params (uniformPowerEqualRateSplit params) :=
  isFeasibleAllocation_equalRateSplit params _ _ _

/-- Corner rate allocation `(2R, 0, 0, 2R̃)` concentrating all rate on the low-traffic phase,
paired with an arbitrary power coefficient `α ∈ [0, 1]`. -/
@[expose] def cornerRateSplit (params : CodedCachingParams) (alpha : ℝ)
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) : ResourceAllocation where
  alpha := alpha
  r11 := 2 * params.rate1
  r12 := 0
  r21 := 0
  r22 := 2 * params.rate2
  alpha_nonneg := h0
  alpha_le_one := h1
  r11_nonneg := by linarith [params.rate1_nonneg]
  r12_nonneg := le_rfl
  r21_nonneg := le_rfl
  r22_nonneg := by linarith [params.rate2_nonneg]

/-- Every corner rate split `(2R, 0, 0, 2R̃)` is feasible. -/
theorem isFeasibleAllocation_cornerRateSplit (params : CodedCachingParams) (alpha : ℝ)
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    IsFeasibleAllocation params (cornerRateSplit params alpha h0 h1) := by
  rw [isFeasibleAllocation_iff]
  dsimp [cornerRateSplit]
  exact ⟨add_zero (2 * params.rate1), zero_add (2 * params.rate2)⟩

/-! ### Physical signal model and rate conservation -/

/-- Superimposed broadcast signal `S(t) = α X₂(t) + √(1 - α²) X̃₁(t)` transmitted during the
high-traffic delivery phase. -/
@[expose] def superimposedSignal (alloc : ResourceAllocation) (x2 x1Tilde : ℝ) : ℝ :=
  alloc.alpha * x2 + Real.sqrt (1 - alloc.alpha ^ 2) * x1Tilde

/-- Definitional unfolding of `superimposedSignal`. -/
lemma superimposedSignal_def (alloc : ResourceAllocation) (x2 x1Tilde : ℝ) :
    superimposedSignal alloc x2 x1Tilde =
      alloc.alpha * x2 + Real.sqrt (1 - alloc.alpha ^ 2) * x1Tilde :=
  rfl

/-- The squared amplitude weights of the superimposed signal sum to `1` for any valid resource
allocation `alloc`. -/
theorem superimposedSignal_power_weights (alloc : ResourceAllocation) :
    alloc.alpha ^ 2 + Real.sqrt (1 - alloc.alpha ^ 2) ^ 2 = 1 := by
  rw [Real.sq_sqrt alloc.one_sub_alpha_sq_nonneg]
  ring

/-- Received signal `Yᴸᵀ(t) = √P h x(t) + z(t)` on a single sub-packet link during the
low-traffic placement phase. -/
@[expose] def ltReceivedSignal (params : CodedCachingParams) (h x z : ℝ) : ℝ :=
  Real.sqrt params.power * h * x + z

/-- Definitional unfolding of `ltReceivedSignal`. -/
lemma ltReceivedSignal_def (params : CodedCachingParams) (h x z : ℝ) :
    ltReceivedSignal params h x z = Real.sqrt params.power * h * x + z :=
  rfl

/-- Received signal `Yᴴᵀ(t) = √P h S(t) + z(t)` during the high-traffic delivery phase. -/
@[expose] def htReceivedSignal (params : CodedCachingParams) (alloc : ResourceAllocation)
    (h x2 x1Tilde z : ℝ) : ℝ :=
  Real.sqrt params.power * h * superimposedSignal alloc x2 x1Tilde + z

/-- Definitional unfolding of `htReceivedSignal`. -/
lemma htReceivedSignal_def (params : CodedCachingParams) (alloc : ResourceAllocation)
    (h x2 x1Tilde z : ℝ) :
    htReceivedSignal params alloc h x2 x1Tilde z =
      Real.sqrt params.power * h * superimposedSignal alloc x2 x1Tilde + z :=
  rfl

/-- Post-SIC residual signal obtained by subtracting the decoded interference contribution
`√P h √(1 - α²) X̃₁(t)` from the high-traffic received signal `Yᴴᵀ(t)`. -/
@[expose] def sicResidualSignal (params : CodedCachingParams) (alloc : ResourceAllocation)
    (h yHT x1Tilde : ℝ) : ℝ :=
  yHT - Real.sqrt params.power * h * Real.sqrt (1 - alloc.alpha ^ 2) * x1Tilde

/-- Definitional unfolding of `sicResidualSignal`. -/
lemma sicResidualSignal_def (params : CodedCachingParams) (alloc : ResourceAllocation)
    (h yHT x1Tilde : ℝ) :
    sicResidualSignal params alloc h yHT x1Tilde =
      yHT - Real.sqrt params.power * h * Real.sqrt (1 - alloc.alpha ^ 2) * x1Tilde :=
  rfl

/-- Exact interference cancellation identity: applying SIC to the high-traffic received signal
yields the interference-free signal `√P h α X₂(t) + z(t)`. -/
theorem sicResidualSignal_eq (params : CodedCachingParams) (alloc : ResourceAllocation)
    (h x2 x1Tilde z : ℝ) :
    sicResidualSignal params alloc h (htReceivedSignal params alloc h x2 x1Tilde z) x1Tilde =
      Real.sqrt params.power * h * alloc.alpha * x2 + z := by
  rw [sicResidualSignal_def params alloc, htReceivedSignal_def params alloc,
    superimposedSignal_def alloc]
  ring

/-- Ratio `L / (2L) = 1 / 2` of high-traffic backhaul transmissions under coded-caching (one
superimposed sub-packet of length `L`) to uncoded delivery (two sub-packets of total length
`2L`). -/
@[expose] def htBackhaulLoadRatio : ℝ := 1 / 2

/-- Definitional unfolding of `htBackhaulLoadRatio`. -/
lemma htBackhaulLoadRatio_def : htBackhaulLoadRatio = 1 / 2 :=
  rfl

/-- Nat-partition rate conservation: dividing `K = K₁ + K₂` information nats across two
sub-packets of positive block length `L` yields sub-packet rates `R₁ = K₁ / L` and
`R₂ = K₂ / L` summing to `2R = 2 (K / (2L))`. -/
theorem rate_sum_of_natPartition (K K₁ K₂ L : ℕ) (hL : 0 < L) (hK : K = K₁ + K₂) :
    (K₁ : ℝ) / L + (K₂ : ℝ) / L = 2 * ((K : ℝ) / (2 * L)) := by
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  subst hK
  push_cast
  field_simp

/-! ### Rayleigh-fading channel-gain probability space -/

/-- Probability space carrying four mutually independent Rayleigh-fading channel power gains:
`g₁ᴸᵀ, g₁ᴴᵀ ~ Exp(λ₁)` on the server-to-cache-1 link and `g₂ᴸᵀ, g₂ᴴᵀ ~ Exp(λ₂)` on the
server-to-cache-2 link. -/
@[ext]
structure RayleighFadingNetwork (params : CodedCachingParams) (Ω : Type*)
    [MeasurableSpace Ω] where
  /-- Ambient probability measure on the sample space `Ω`. -/
  prob : Measure Ω
  /-- Proof that `prob` is a probability measure. -/
  isProbability : IsProbabilityMeasure prob
  /-- Channel power gain `g₁ᴸᵀ` on the server-to-cache-1 link during the LT phase. -/
  g1LT : Ω → ℝ
  /-- Channel power gain `g₁ᴴᵀ` on the server-to-cache-1 link during the HT phase. -/
  g1HT : Ω → ℝ
  /-- Channel power gain `g₂ᴸᵀ` on the server-to-cache-2 link during the LT phase. -/
  g2LT : Ω → ℝ
  /-- Channel power gain `g₂ᴴᵀ` on the server-to-cache-2 link during the HT phase. -/
  g2HT : Ω → ℝ
  /-- Measurability of `g₁ᴸᵀ`. -/
  measurable_g1LT : Measurable g1LT
  /-- Measurability of `g₁ᴴᵀ`. -/
  measurable_g1HT : Measurable g1HT
  /-- Measurability of `g₂ᴸᵀ`. -/
  measurable_g2LT : Measurable g2LT
  /-- Measurability of `g₂ᴴᵀ`. -/
  measurable_g2HT : Measurable g2HT
  /-- Exponential law `Exp(λ₁)` of `g₁ᴸᵀ`. -/
  law_g1LT : ProbabilityTheory.HasLaw g1LT (ProbabilityTheory.expMeasure params.lambda1) prob
  /-- Exponential law `Exp(λ₁)` of `g₁ᴴᵀ`. -/
  law_g1HT : ProbabilityTheory.HasLaw g1HT (ProbabilityTheory.expMeasure params.lambda1) prob
  /-- Exponential law `Exp(λ₂)` of `g₂ᴸᵀ`. -/
  law_g2LT : ProbabilityTheory.HasLaw g2LT (ProbabilityTheory.expMeasure params.lambda2) prob
  /-- Exponential law `Exp(λ₂)` of `g₂ᴴᵀ`. -/
  law_g2HT : ProbabilityTheory.HasLaw g2HT (ProbabilityTheory.expMeasure params.lambda2) prob
  /-- Mutual independence of the four channel power gains `(g₁ᴸᵀ, g₁ᴴᵀ, g₂ᴸᵀ, g₂ᴴᵀ)`. -/
  indep : ProbabilityTheory.iIndepFun (![g1LT, g1HT, g2LT, g2HT] : Fin 4 → Ω → ℝ) prob

scoped instance instIsProbabilityMeasure (params : CodedCachingParams) (Ω : Type*)
    [MeasurableSpace Ω] (net : RayleighFadingNetwork params Ω) :
    IsProbabilityMeasure net.prob :=
  net.isProbability

namespace RayleighFadingNetwork

section

open TauCeti.Probability (ae_pos_of_hasLaw_expMeasure)

variable {params : CodedCachingParams} {Ω : Type*} [MeasurableSpace Ω]

/-- Independence of the LT and HT channel power gains `g₁ᴸᵀ` and `g₁ᴴᵀ` on link 1. -/
theorem indepFun_g1 (net : RayleighFadingNetwork params Ω) :
    ProbabilityTheory.IndepFun net.g1LT net.g1HT net.prob :=
  net.indep.indepFun (by decide : (0 : Fin 4) ≠ 1)

/-- Independence of the LT and HT channel power gains `g₂ᴸᵀ` and `g₂ᴴᵀ` on link 2. -/
theorem indepFun_g2 (net : RayleighFadingNetwork params Ω) :
    ProbabilityTheory.IndepFun net.g2LT net.g2HT net.prob :=
  net.indep.indepFun (by decide : (2 : Fin 4) ≠ 3)

/-- Independence between the link-1 channel pair `(g₁ᴸᵀ, g₁ᴴᵀ)` and the link-2 channel pair
`(g₂ᴸᵀ, g₂ᴴᵀ)`. -/
theorem indepFun_cache1_cache2 (net : RayleighFadingNetwork params Ω) :
    ProbabilityTheory.IndepFun
      (fun ω ↦ (net.g1LT ω, net.g1HT ω))
      (fun ω ↦ (net.g2LT ω, net.g2HT ω))
      net.prob := by
  have hmeas : ∀ i : Fin 4,
      Measurable ((![net.g1LT, net.g1HT, net.g2LT, net.g2HT] : Fin 4 → Ω → ℝ) i) := by
    intro i
    fin_cases i
    · exact net.measurable_g1LT
    · exact net.measurable_g1HT
    · exact net.measurable_g2LT
    · exact net.measurable_g2HT
  exact net.indep.indepFun_prodMk_prodMk hmeas 0 1 2 3
    (by decide) (by decide) (by decide) (by decide)

/-- Factorization of the real-valued probability of an intersection of measurable link-1 and
link-2 events. -/
theorem probReal_inter_cache1_cache2 (net : RayleighFadingNetwork params Ω)
    (s₁ s₂ : Set (ℝ × ℝ)) (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂) :
    net.prob.real
        ((fun ω ↦ (net.g1LT ω, net.g1HT ω)) ⁻¹' s₁ ∩
          (fun ω ↦ (net.g2LT ω, net.g2HT ω)) ⁻¹' s₂) =
      net.prob.real ((fun ω ↦ (net.g1LT ω, net.g1HT ω)) ⁻¹' s₁) *
        net.prob.real ((fun ω ↦ (net.g2LT ω, net.g2HT ω)) ⁻¹' s₂) := by
  have h := net.indepFun_cache1_cache2.measure_inter_preimage_eq_mul s₁ s₂ hs₁ hs₂
  simp only [Measure.real, h, ENNReal.toReal_mul]

/-- Almost-sure positivity of `g₁ᴸᵀ`. -/
theorem ae_pos_g1LT (net : RayleighFadingNetwork params Ω) :
    ∀ᵐ ω ∂net.prob, 0 < net.g1LT ω :=
  ae_pos_of_hasLaw_expMeasure net.law_g1LT

/-- Almost-sure positivity of `g₁ᴴᵀ`. -/
theorem ae_pos_g1HT (net : RayleighFadingNetwork params Ω) :
    ∀ᵐ ω ∂net.prob, 0 < net.g1HT ω :=
  ae_pos_of_hasLaw_expMeasure net.law_g1HT

/-- Almost-sure positivity of `g₂ᴸᵀ`. -/
theorem ae_pos_g2LT (net : RayleighFadingNetwork params Ω) :
    ∀ᵐ ω ∂net.prob, 0 < net.g2LT ω :=
  ae_pos_of_hasLaw_expMeasure net.law_g2LT

/-- Almost-sure positivity of `g₂ᴴᵀ`. -/
theorem ae_pos_g2HT (net : RayleighFadingNetwork params Ω) :
    ∀ᵐ ω ∂net.prob, 0 < net.g2HT ω :=
  ae_pos_of_hasLaw_expMeasure net.law_g2HT

end

end RayleighFadingNetwork

export RayleighFadingNetwork
  (indepFun_g1 indepFun_g2 indepFun_cache1_cache2 probReal_inter_cache1_cache2
    ae_pos_g1LT ae_pos_g1HT ae_pos_g2LT ae_pos_g2HT)

private abbrev canonicalRayleighMeasures (params : CodedCachingParams) : Fin 4 → Measure ℝ :=
  ![ProbabilityTheory.expMeasure params.lambda1,
    ProbabilityTheory.expMeasure params.lambda1,
    ProbabilityTheory.expMeasure params.lambda2,
    ProbabilityTheory.expMeasure params.lambda2]

private lemma isProbabilityMeasure_canonicalRayleighMeasures
    (params : CodedCachingParams) (i : Fin 4) :
    IsProbabilityMeasure (canonicalRayleighMeasures params i) := by
  fin_cases i
  · exact ProbabilityTheory.isProbabilityMeasure_expMeasure params.lambda1_pos
  · exact ProbabilityTheory.isProbabilityMeasure_expMeasure params.lambda1_pos
  · exact ProbabilityTheory.isProbabilityMeasure_expMeasure params.lambda2_pos
  · exact ProbabilityTheory.isProbabilityMeasure_expMeasure params.lambda2_pos

/-- Canonical product-measure construction of a `RayleighFadingNetwork` on `Fin 4 → ℝ` for any
system parameters `params`, establishing joint non-vacuity of the channel model. -/
@[expose] def canonicalRayleighNetwork (params : CodedCachingParams) :
    RayleighFadingNetwork params (Fin 4 → ℝ) where
  prob := MeasureTheory.Measure.pi
    ![ProbabilityTheory.expMeasure params.lambda1,
      ProbabilityTheory.expMeasure params.lambda1,
      ProbabilityTheory.expMeasure params.lambda2,
      ProbabilityTheory.expMeasure params.lambda2]
  isProbability := by
    have hprob := isProbabilityMeasure_canonicalRayleighMeasures params
    exact MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  g1LT := fun ω ↦ ω 0
  g1HT := fun ω ↦ ω 1
  g2LT := fun ω ↦ ω 2
  g2HT := fun ω ↦ ω 3
  measurable_g1LT := by fun_prop
  measurable_g1HT := by fun_prop
  measurable_g2LT := by fun_prop
  measurable_g2HT := by fun_prop
  law_g1LT := by
    have hprob := isProbabilityMeasure_canonicalRayleighMeasures params
    simpa using (MeasureTheory.measurePreserving_eval (canonicalRayleighMeasures params) 0).hasLaw
  law_g1HT := by
    have hprob := isProbabilityMeasure_canonicalRayleighMeasures params
    simpa using (MeasureTheory.measurePreserving_eval (canonicalRayleighMeasures params) 1).hasLaw
  law_g2LT := by
    have hprob := isProbabilityMeasure_canonicalRayleighMeasures params
    simpa using (MeasureTheory.measurePreserving_eval (canonicalRayleighMeasures params) 2).hasLaw
  law_g2HT := by
    have hprob := isProbabilityMeasure_canonicalRayleighMeasures params
    simpa using (MeasureTheory.measurePreserving_eval (canonicalRayleighMeasures params) 3).hasLaw
  indep := by
    have hprob := isProbabilityMeasure_canonicalRayleighMeasures params
    have hpi := ProbabilityTheory.iIndepFun_pi
      (X := fun (_ : Fin 4) (x : ℝ) ↦ x)
      (μ := canonicalRayleighMeasures params)
      (fun _ ↦ aemeasurable_id)
    have hfam : (fun (i : Fin 4) (ω : Fin 4 → ℝ) ↦ ω i) =
        (![fun ω ↦ ω 0, fun ω ↦ ω 1, fun ω ↦ ω 2, fun ω ↦ ω 3] :
          Fin 4 → (Fin 4 → ℝ) → ℝ) := by
      ext i ω
      fin_cases i <;> rfl
    exact hfam ▸ hpi

end Papers.arxiv_2103_07234

end
