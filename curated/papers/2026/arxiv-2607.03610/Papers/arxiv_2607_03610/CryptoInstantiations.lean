module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Observer-Quotient Security: Composable Leakage Bounds for Hidden State Continuations",
   arXiv:2607.03610 (v1), https://arxiv.org/abs/2607.03610. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Divergence
public import PaperLib.InformationTheory.Renyi.Entropy
public import Papers.arxiv_2607_03610.InteractiveEmulation

import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Observer-Quotient Security: Primitive-Level Cryptographic Instantiations

Formalizes the three primitive-level instantiations of `main.tex`
(`arXiv:2607.03610v1`) on canonical `Mathlib`, `TauCeti`, `PaperLib`, and paper-local
carriers:
1. **IND-CPA encryption with adaptive timing observers**: `TimingQueryState`, `timingCtObserver`,
   `timingObsChannel`, `timingBoundary`, Gaussian TV linear bound, `timingRho`,
   `indCpaTimingReduction`, `ind_cpa_with_adaptive_timing`,
   `ind_cpa_with_adaptive_timing_gaussian`.
2. **Deterministic encryption with entropy leakage**: conditional min-entropy, TV-ball smoothing,
   alphabet-size and smooth max-information ledgers, and `entropy_spending_boundary_functional`
   via `ErrataEntropyAndISS.entropySpending_repaired`.
3. **Nonce-refreshing AE state machines**: `AEState`, `AETranscript`, `aeTranscriptObserver`,
   `aeNonceRefresh` as a hidden continuation, and real/ideal advantage composition.
-/

public section

open Computability Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2607_03610

universe u v w r

/-! ### 1. IND-CPA Encryption with Adaptive Timing Observers -/

section AdaptiveTimingINDCPA

private lemma kid_prod_map {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel α β) [IsMarkovKernel κ] {f : α × β → γ} (hf : Measurable f)
    (x : α) : ((Kernel.id ×ₖ κ).map f) x = (κ x).map fun b ↦ f (x, b) := by
  rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map hf measurable_prodMk_left]; rfl

private lemma meas_const_map {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (ν : Measure β) [IsProbabilityMeasure ν] {f : α × β → γ}
    (hf : Measurable f) : Measurable fun a ↦ ν.map fun b ↦ f (a, b) := by
  have _ := Kernel.IsMarkovKernel.map (Kernel.id ×ₖ Kernel.const α ν) hf
  simpa only [show ((Kernel.id ×ₖ Kernel.const α ν).map f : α → Measure γ) =
    fun a ↦ ν.map fun b ↦ f (a, b) from funext fun a ↦ kid_prod_map _ hf a] using
      Kernel.measurable ((Kernel.id ×ₖ Kernel.const α ν).map f)

private lemma isProb_initPair {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (b₀ : β) :
    IsProbabilityMeasure (μ.map fun a : α ↦ (a, b₀)) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

private lemma integrable_unit {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) (h01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Integrable f μ := Integrable.of_bound hf 1 (Eventually.of_forall fun x ↦ by
  rw [Real.norm_eq_abs, abs_of_nonneg (h01 x).1]; exact (h01 x).2)

private lemma map_prod_eq_bind {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [SFinite ν] {f : α × β → γ}
    (hf : Measurable f) : (μ.prod ν).map f = μ.bind fun a ↦ ν.map fun b ↦ f (a, b) := by
  rw [Measure.prod_eq_of_sfinite, Measure.map_bind Measurable.map_prodMk_left.aemeasurable
    hf.aemeasurable]
  exact Measure.bind_congr_right (Eventually.of_forall fun _ ↦
    Measure.map_map hf measurable_prodMk_left)

private lemma bind_map_comm {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] {f : α × β → γ}
    (hf : Measurable f) :
    μ.bind (fun a ↦ ν.map fun b ↦ f (a, b)) = ν.bind (fun b ↦ μ.map fun a ↦ f (a, b)) := by
  rw [← map_prod_eq_bind μ ν hf, ← Measure.prod_swap (μ := ν) (ν := μ),
    Measure.map_map hf measurable_swap]; exact map_prod_eq_bind ν μ (hf.comp measurable_swap)

private lemma isProb_unifQ {Q : ℕ} (hQ : 0 < Q) :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin Q))) :=
  ⟨by rw [Measure.uniformOfFinset_apply]; simp [ENNReal.div_self (Nat.cast_ne_zero.mpr hQ.ne')
    (ENNReal.natCast_ne_top Q)]⟩

/-- Implementation state `(K, r_i, m_{0,i}, m_{1,i}, C_i, θ_i, sid_i)` at a query. -/
@[ext] structure TimingQueryState (Key Rand Msg Ct Theta SID : Type*) where
  /-- Long-term symmetric key. -/ key : Key
  /-- Per-query randomness. -/ rand : Rand
  /-- Left plaintext message. -/ msg0 : Msg
  /-- Right plaintext message. -/ msg1 : Msg
  /-- Output ciphertext. -/ ct : Ct
  /-- Microarchitectural timing state. -/ theta : Theta
  /-- Session identifier. -/ sid : SID

/-- Equivalence identifying `TimingQueryState` with a nested Cartesian product. -/
def timingQueryStateEquiv (Key Rand Msg Ct Theta SID : Type*) :
    TimingQueryState Key Rand Msg Ct Theta SID ≃ Key × Rand × Msg × Msg × Ct × Theta × SID where
  toFun s := (s.key, s.rand, s.msg0, s.msg1, s.ct, s.theta, s.sid)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩
  left_inv _ := rfl; right_inv _ := rfl

/-- Ciphertext-only projection `π_ct(x) = (sid, C)` on `TimingQueryState`. -/
def timingCtObsMap {Key Rand Msg Ct Theta SID : Type*}
    (x : TimingQueryState Key Rand Msg Ct Theta SID) : SID × Ct := (x.sid, x.ct)
/-- Definitional unfolding of `timingCtObsMap`. -/
theorem timingCtObsMap_def {Key Rand Msg Ct Theta SID : Type*} :
    (timingCtObsMap : TimingQueryState Key Rand Msg Ct Theta SID → SID × Ct) =
      fun x ↦ (x.sid, x.ct) := by rfl
/-- Pointwise evaluation of `timingCtObsMap`. -/
@[simp, grind =] theorem timingCtObsMap_apply {Key Rand Msg Ct Theta SID : Type*}
    (x : TimingQueryState Key Rand Msg Ct Theta SID) :
    timingCtObsMap x = (x.sid, x.ct) := by rfl

section TimingQueryObservers
variable {Key Rand Msg Ct Theta SID : Type*} [MeasurableSpace Key] [MeasurableSpace Rand]
  [MeasurableSpace Msg] [MeasurableSpace Ct] [MeasurableSpace Theta] [MeasurableSpace SID]
instance instMeasurableSpaceTimingQueryState :
    MeasurableSpace (TimingQueryState Key Rand Msg Ct Theta SID) :=
  MeasurableSpace.comap (timingQueryStateEquiv Key Rand Msg Ct Theta SID) inferInstance
/-- Measurability of `TimingQueryState.ct`. -/
@[fun_prop] theorem measurable_timingQueryState_ct :
    Measurable (TimingQueryState.ct : TimingQueryState Key Rand Msg Ct Theta SID → Ct) :=
  (measurable_iff_comap_le.2 le_rfl).snd.snd.snd.snd.fst
/-- Measurability of `TimingQueryState.sid`. -/
@[fun_prop] theorem measurable_timingQueryState_sid :
    Measurable (TimingQueryState.sid : TimingQueryState Key Rand Msg Ct Theta SID → SID) :=
  (measurable_iff_comap_le.2 le_rfl).snd.snd.snd.snd.snd.snd
/-- Measurability of `timingCtObsMap`. -/
@[fun_prop] theorem measurable_timingCtObsMap :
    Measurable (timingCtObsMap : TimingQueryState Key Rand Msg Ct Theta SID → SID × Ct) :=
  measurable_timingQueryState_sid.prodMk measurable_timingQueryState_ct
/-- Ciphertext-only observer `Π_ct` outputting `(sid, C)`. -/
@[expose] noncomputable def timingCtObserver :
    ObserverChannel (TimingQueryState Key Rand Msg Ct Theta SID) :=
  detObserver timingCtObsMap measurable_timingCtObsMap
private lemma meas_timingObsOut (b : Bool) (τ : Key → Rand → Msg → Theta → ℝ)
    (hτ : Measurable (fun x : TimingQueryState Key Rand Msg Ct Theta SID ↦
      τ x.key x.rand (if b then x.msg1 else x.msg0) x.theta)) :
    Measurable (fun p : TimingQueryState Key Rand Msg Ct Theta SID × ℝ ↦ (p.1.sid, p.1.ct,
      τ p.1.key p.1.rand (if b then p.1.msg1 else p.1.msg0) p.1.theta + p.2)) :=
  (measurable_timingQueryState_sid.comp measurable_fst).prodMk
    ((measurable_timingQueryState_ct.comp measurable_fst).prodMk
      ((hτ.comp measurable_fst).add measurable_snd))
/-- Timing-refined observer kernel emitting `(sid, C, τ(K, r, m_b, θ) + N)` from `noiseK`. -/
noncomputable def timingObsKernel (b : Bool) (τ : Key → Rand → Msg → Theta → ℝ)
    (noiseK : Kernel (TimingQueryState Key Rand Msg Ct Theta SID) ℝ) :
    Kernel (TimingQueryState Key Rand Msg Ct Theta SID) (SID × Ct × ℝ) :=
  (Kernel.id ×ₖ noiseK).map fun p ↦ (p.1.sid, p.1.ct,
    τ p.1.key p.1.rand (if b then p.1.msg1 else p.1.msg0) p.1.theta + p.2)
/-- Timing-refined observer channel `Π_{ct+time}` at a measurement site. -/
@[expose] noncomputable def timingObsChannel (b : Bool) (τ : Key → Rand → Msg → Theta → ℝ)
    (noiseK : Kernel (TimingQueryState Key Rand Msg Ct Theta SID) ℝ) :
    ObserverChannel (TimingQueryState Key Rand Msg Ct Theta SID) :=
  ⟨SID × Ct × ℝ, timingObsKernel b τ noiseK⟩
/-- `timingObsKernel` is a Markov kernel whenever `τ` and `noiseK` are measurable/Markov. -/
theorem isMarkovKernel_timingObsKernel (b : Bool) (τ : Key → Rand → Msg → Theta → ℝ)
    (hτ : Measurable (fun x : TimingQueryState Key Rand Msg Ct Theta SID ↦
      τ x.key x.rand (if b then x.msg1 else x.msg0) x.theta))
    (noiseK : Kernel (TimingQueryState Key Rand Msg Ct Theta SID) ℝ) [IsMarkovKernel noiseK] :
    IsMarkovKernel (timingObsKernel b τ noiseK) :=
  Kernel.IsMarkovKernel.map _ (meas_timingObsOut b τ hτ)
/-- Pointwise evaluation of `timingObsKernel`. -/
@[simp, grind =] theorem timingObsKernel_apply (b : Bool) (τ : Key → Rand → Msg → Theta → ℝ)
    (hτ : Measurable (fun x : TimingQueryState Key Rand Msg Ct Theta SID ↦
      τ x.key x.rand (if b then x.msg1 else x.msg0) x.theta))
    (noiseK : Kernel (TimingQueryState Key Rand Msg Ct Theta SID) ℝ) [IsMarkovKernel noiseK]
    (x : TimingQueryState Key Rand Msg Ct Theta SID) : timingObsKernel b τ noiseK x =
      (noiseK x).map (fun n ↦ (x.sid, x.ct, τ x.key x.rand
        (if b then x.msg1 else x.msg0) x.theta + n)) :=
  kid_prod_map noiseK (meas_timingObsOut b τ hτ) x
/-- Every Markov timing-refined observer is Blackwell-more-informative than `timingCtObserver`. -/
theorem blackwellMoreInformative_timingObsChannel_ct (b : Bool) (τ : Key → Rand → Msg → Theta → ℝ)
    (hτ : Measurable (fun x : TimingQueryState Key Rand Msg Ct Theta SID ↦
      τ x.key x.rand (if b then x.msg1 else x.msg0) x.theta))
    (noiseK : Kernel (TimingQueryState Key Rand Msg Ct Theta SID) ℝ) [IsMarkovKernel noiseK] :
    BlackwellMoreInformative (timingObsChannel b τ noiseK) timingCtObserver := by
  have _ := isMarkovKernel_timingObsKernel b τ hτ noiseK; rw [blackwellMoreInformative_iff]
  have hR : Measurable (fun p : SID × Ct × ℝ ↦ (p.1, p.2.1)) := by fun_prop
  refine ⟨Kernel.deterministic _ hR, Kernel.isMarkovKernel_deterministic hR, ?_⟩
  change Kernel.deterministic timingCtObsMap measurable_timingCtObsMap =
    Kernel.deterministic (fun p : SID × Ct × ℝ ↦ (p.1, p.2.1)) hR ∘ₖ timingObsKernel b τ noiseK
  rw [Kernel.deterministic_comp_eq_map]; ext x : 1
  rw [Kernel.deterministic_apply, timingCtObsMap_apply, Kernel.map_apply _ hR,
    timingObsKernel_apply b τ hτ, Measure.map_map hR (by fun_prop)]
  change Measure.dirac (x.sid, x.ct) = (noiseK x).map (fun _ ↦ (x.sid, x.ct))
  rw [Measure.map_const, measure_univ, one_smul]
end TimingQueryObservers

/-- Timing boundary `B_{time,i} = sup_{j ∈ J} |μ₀(j) - μ₁(j)|` over scheduled sites `J`. -/
noncomputable def timingBoundary {Site : Type*} (J : Set Site) (μ₀ μ₁ : Site → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ j ∈ J, r = |μ₀ j - μ₁ j|}
/-- Definitional unfolding of `timingBoundary`. -/
theorem timingBoundary_def {Site : Type*} (J : Set Site) (μ₀ μ₁ : Site → ℝ) :
    timingBoundary J μ₀ μ₁ = sSup {r : ℝ | ∃ j ∈ J, r = |μ₀ j - μ₁ j|} := by rfl
/-- Nonnegativity of `timingBoundary`. -/
theorem timingBoundary_nonneg {Site : Type*} (J : Set Site) (μ₀ μ₁ : Site → ℝ) :
    0 ≤ timingBoundary J μ₀ μ₁ := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
/-- Pointwise site bound by `timingBoundary` under `BddAbove`. -/
theorem abs_sub_le_timingBoundary {Site : Type*} {J : Set Site} {μ₀ μ₁ : Site → ℝ}
    (hbdd : BddAbove {r : ℝ | ∃ j ∈ J, r = |μ₀ j - μ₁ j|}) {j : Site} (hj : j ∈ J) :
    |μ₀ j - μ₁ j| ≤ timingBoundary J μ₀ μ₁ := le_csSup hbdd ⟨j, hj, rfl⟩
/-- Pointwise site bound by `timingBoundary` when `J` is finite. -/
theorem abs_sub_le_timingBoundary_of_finite {Site : Type*} {J : Set Site} (hfin : J.Finite)
    {μ₀ μ₁ : Site → ℝ} {j : Site} (hj : j ∈ J) : |μ₀ j - μ₁ j| ≤ timingBoundary J μ₀ μ₁ :=
  abs_sub_le_timingBoundary ((hfin.image fun k ↦ |μ₀ k - μ₁ k|).bddAbove.mono
    fun _ ⟨k, hk, hr⟩ ↦ hr ▸ ⟨k, hk, rfl⟩) hj

/-- Mean-value linear upper bound `2 * Φ(t) - 1 ≤ t` for `t ≥ 0` on the standard Gaussian CDF. -/
theorem two_mul_cdf_gaussianReal_sub_one_le {t : ℝ} (ht : 0 ≤ t) :
    2 * cdf (gaussianReal 0 1) t - 1 ≤ t := by
  rcases ht.eq_or_lt with rfl | htpos; · simp [TauCeti.Probability.cdf_gaussianReal_self]
  let f : ℝ → ℝ := fun x ↦ 2 * cdf (gaussianReal 0 1) x - 1
  have hd (x : ℝ) : HasDerivAt f (2 * gaussianPDFReal 0 1 x) x :=
    ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).const_mul 2).sub_const 1
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f _ htpos
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) fun x _ ↦ hd x
  have hinv : (√(2 * Real.pi))⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div, one_div_le_one_div (by positivity) (by positivity)]
    exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm.le.trans
      (Real.sqrt_le_sqrt (by linarith [Real.two_le_pi]))
  have hpdf : 2 * gaussianPDFReal 0 1 c ≤ 1 := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    nlinarith [mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (by positivity : 0 ≤ c ^ 2 / 2))) (by positivity : 0 ≤ (√(2 * Real.pi))⁻¹)]
  rw [show f 0 = 0 by simp [f, TauCeti.Probability.cdf_gaussianReal_self], sub_zero, sub_zero,
    eq_div_iff htpos.ne'] at hc; nlinarith

/-- Exact Gaussian total-variation identity:
`probTvDist N(μ₀, σ²) N(μ₁, σ²) = 2 * Φ(|μ₁ - μ₀| / (2 * σ)) - 1` for `σ > 0`. -/
theorem probTvDist_gaussianReal_eq_cdf {μ₀ μ₁ σ : ℝ} (hσ : 0 < σ) :
    probTvDist (gaussianReal μ₀ ⟨σ ^ 2, sq_nonneg σ⟩) (gaussianReal μ₁ ⟨σ ^ 2, sq_nonneg σ⟩) =
      2 * cdf (gaussianReal 0 1) (|μ₁ - μ₀| / (2 * σ)) - 1 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩; let s_s := (μ₁ - μ₀) / σ; let s := |s_s|
  let e₁ : ℝ ≃ᵐ ℝ := ⟨⟨fun x ↦ (x - μ₀) / σ, fun y ↦ μ₀ + σ * y, fun _ ↦ by
    field_simp [hσ.ne']; ring, fun _ ↦ by field_simp [hσ.ne']; ring⟩,
    (measurable_id.sub_const μ₀).div_const σ,
    measurable_const.add (measurable_const.mul measurable_id)⟩
  have hmap (μ : ℝ) : (gaussianReal μ v).map e₁ = gaussianReal ((μ - μ₀) / σ) 1 := by
    rw [show (⇑e₁ : ℝ → ℝ) = (fun x ↦ x / σ) ∘ (fun x ↦ x - μ₀) from rfl, ← Measure.map_map
      (by fun_prop) (by fun_prop), gaussianReal_map_sub_const μ₀, gaussianReal_map_div_const]
    exact congr_arg₂ gaussianReal rfl (by ext; exact div_self (pow_ne_zero 2 hσ.ne'))
  have htv_eq : probTvDist (gaussianReal μ₀ v) (gaussianReal μ₁ v) =
      probTvDist (gaussianReal 0 1) (gaussianReal s 1) := by
    rw [← probTvDist_map_eq_of_measurableEquiv e₁, hmap μ₀, hmap μ₁, sub_self, zero_div]
    rcases le_total 0 s_s with hs | hs
    · rw [show s = s_s from abs_of_nonneg hs]
    · rw [show s = -s_s from abs_of_nonpos hs, ← probTvDist_map_eq_of_measurableEquiv
        (Homeomorph.neg ℝ).toMeasurableEquiv]
      simpa using congr_arg₂ probTvDist (gaussianReal_map_neg (μ := 0) (v := 1))
        (gaussianReal_map_neg (μ := s_s) (v := 1))
  rw [htv_eq, show |μ₁ - μ₀| / (2 * σ) = s / 2 by simp only [s, s_s, abs_div, abs_of_pos hσ]; ring,
    ← integral_max_zero_one_sub_exp_gaussianReal (abs_nonneg _),
    integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) one_ne_zero,
    gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianReal_of_var_ne_zero s one_ne_zero,
    gaussianPDF_def, gaussianPDF_def, probTvDist_withDensity_eq_integral_posPart volume
      (measurable_gaussianPDFReal 0 1) (measurable_gaussianPDFReal s 1)
      (gaussianPDFReal_nonneg 0 1) (gaussianPDFReal_nonneg s 1) (integrable_gaussianPDFReal 0 1)
      (integrable_gaussianPDFReal s 1) (integral_gaussianPDFReal_eq_one 0 one_ne_zero)
      (integral_gaussianPDFReal_eq_one s one_ne_zero)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hpdf : gaussianPDFReal s 1 x = gaussianPDFReal 0 1 x * Real.exp (s * x - s ^ 2 / 2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_assoc, ← Real.exp_add]
    congr 2; ring
  dsimp only; rw [hpdf, smul_eq_mul, max_comm (gaussianPDFReal 0 1 x - _) 0,
    ← mul_one_sub (gaussianPDFReal 0 1 x) (Real.exp (s * x - s ^ 2 / 2)),
    mul_max_of_nonneg _ _ (gaussianPDFReal_nonneg 0 1 x), mul_zero]

/-- Linear upper bound on Gaussian timing total-variation distance:
`probTvDist N(μ₀, σ²) N(μ₁, σ²) ≤ min 1 (|μ₀ - μ₁| / (2 * σ))`. -/
theorem probTvDist_gaussianReal_le {μ₀ μ₁ σ : ℝ} (hσ : 0 < σ) :
    probTvDist (gaussianReal μ₀ ⟨σ ^ 2, sq_nonneg σ⟩) (gaussianReal μ₁ ⟨σ ^ 2, sq_nonneg σ⟩) ≤
      min 1 (|μ₀ - μ₁| / (2 * σ)) := by
  have _ := instIsProbabilityMeasureGaussianReal μ₀ ⟨σ ^ 2, sq_nonneg σ⟩
  have _ := instIsProbabilityMeasureGaussianReal μ₁ ⟨σ ^ 2, sq_nonneg σ⟩
  refine le_min (probTvDist_le_one _ _) ?_; rw [probTvDist_gaussianReal_eq_cdf hσ, abs_sub_comm]
  exact two_mul_cdf_gaussianReal_sub_one_le (div_nonneg (abs_nonneg _) (by positivity))

/-- Boundary-to-advantage map `ρ_i(z) = min 1 (z / (2 * σ_min)) + Δ_profile i`. -/
noncomputable def timingRho (σ_min : ℝ) (Δ_profile : ℕ → ℝ) (i : ℕ) (z : ℝ) : ℝ :=
  min 1 (z / (2 * σ_min)) + Δ_profile i
/-- Definitional unfolding of `timingRho`. -/
theorem timingRho_def (σ_min : ℝ) (Δ_profile : ℕ → ℝ) (i : ℕ) :
    timingRho σ_min Δ_profile i = fun z ↦ min 1 (z / (2 * σ_min)) + Δ_profile i := by rfl
/-- Pointwise evaluation of `timingRho`. -/
@[simp, grind =] theorem timingRho_apply (σ_min : ℝ) (Δ_profile : ℕ → ℝ) (i : ℕ) (z : ℝ) :
    timingRho σ_min Δ_profile i z = min 1 (z / (2 * σ_min)) + Δ_profile i := by rfl
/-- Monotonicity of `timingRho σ_min Δ_profile i` whenever `0 < σ_min`. -/
theorem timingRho_monotone {σ_min : ℝ} (hσ : 0 < σ_min) (Δ_profile : ℕ → ℝ) (i : ℕ) :
    Monotone (timingRho σ_min Δ_profile i) := fun _ _ hxy ↦
  add_le_add (min_le_min_left 1 (div_le_div_of_nonneg_right hxy (by positivity))) le_rfl

private lemma integral_min_one_div_le {Ω : Type*} [MeasurableSpace Ω] (prob : Measure Ω)
    [IsProbabilityMeasure prob] {g : Ω → ℝ} (hg : Integrable g prob) (c : ℝ) :
    ∫ ω, min 1 (g ω / c) ∂prob ≤ min 1 ((∫ ω, g ω ∂prob) / c) :=
  have h := (integrable_const 1).inf (hg.div_const c)
  le_min ((integral_mono h (integrable_const 1) fun _ ↦ min_le_left 1 _).trans_eq (by simp))
    ((integral_mono h (hg.div_const c) fun _ ↦ min_le_right 1 _).trans_eq (integral_div c g))

private lemma meas_int_unit_ker {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] {f : α × β → ℝ} (hf : Measurable f)
    (h01 : ∀ p, 0 ≤ f p ∧ f p ≤ 1) (μ : Measure α) [IsFiniteMeasure μ] :
    Measurable (fun a ↦ ∫ b, f (a, b) ∂(κ a)) ∧ Integrable (fun a ↦ ∫ b, f (a, b) ∂(κ a)) μ :=
  have hm : Measurable fun a ↦ ∫ b, f (a, b) ∂(κ a) := by
    rw [show (fun a ↦ ∫ b, f (a, b) ∂(κ a)) = fun a ↦ (∫⁻ b, ENNReal.ofReal (f (a, b))
      ∂(κ a)).toReal from funext fun a ↦ integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall
        fun b ↦ (h01 (a, b)).1) (hf.comp measurable_prodMk_left).aestronglyMeasurable]
    exact ENNReal.measurable_toReal.comp
      ((ENNReal.measurable_ofReal.comp hf).lintegral_kernel_prod_right')
  ⟨hm, integrable_unit μ hm.aestronglyMeasurable fun a ↦ ⟨integral_nonneg fun b ↦ (h01 (a, b)).1,
    (integral_mono_of_nonneg (Eventually.of_forall fun b ↦ (h01 (a, b)).1) (integrable_const 1)
      (Eventually.of_forall fun b ↦ (h01 (a, b)).2)).trans_eq (by simp)⟩⟩

/-- Adaptive `Q`-query left-or-right IND-CPA adversary sharing random tape `Tape`. -/
structure MultiQueryIndCpaAdversary (E : IndCpaScheme.{u, v}) (Advice : Type u)
    [MeasurableSpace Advice] (Q : ℕ) where
  /-- Random-tape space. -/
  Tape : Type r
  /-- Measurable space structure on `Tape`. -/
  [instMeasTape : MeasurableSpace Tape]
  /-- Probability distribution on the adversary's random tape. -/ tapeLaw : Measure Tape
  [instProbTape : IsProbabilityMeasure tapeLaw]
  /-- Adaptive `(m_{0,i}, m_{1,i})` query generator. -/
  queryPair : (i : ℕ) → Advice → Tape → (Fin i → E.Ct) → E.Msg × E.Msg
  measurable_queryPair : ∀ i,
    Measurable (fun p : (Advice × Tape) × (Fin i → E.Ct) ↦ queryPair i p.1.1 p.1.2 p.2)
  /-- Boolean decision map on `(advice, tape, ct_{<Q})`. -/
  decide : Advice → Tape → (Fin Q → E.Ct) → Bool
  measurable_decide :
    Measurable (fun p : (Advice × Tape) × (Fin Q → E.Ct) ↦ decide p.1.1 p.1.2 p.2)
  /-- Nonuniform circuit-size bound of the adversary. -/ circuitSize : ℕ
scoped[Papers.arxiv_2607_03610] attribute [instance]
  MultiQueryIndCpaAdversary.instMeasTape MultiQueryIndCpaAdversary.instProbTape

private lemma measurable_finSnoc {n : ℕ} {α : Type*} [MeasurableSpace α] :
    Measurable (fun p : (Fin n → α) × α ↦ (Fin.snoc p.1 p.2 : Fin (n + 1) → α)) :=
  measurable_pi_iff.2 <| Fin.lastCases (by simp [measurable_snd]) fun j ↦ by
    simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst

private lemma measurable_finInit {n : ℕ} {α : Type*} [MeasurableSpace α] :
    Measurable (fun f : Fin (n + 1) → α ↦ (fun j : Fin n ↦ f j.castSucc)) :=
  measurable_pi_iff.2 fun j ↦ measurable_pi_apply j.castSucc

private lemma probTvDist_bind_right_le_integral {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] (κ₀ κ₁ : Kernel α β)
    [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] {g : α → ℝ} (hg_int : Integrable g μ)
    (hbound : ∀ x : α, probTvDist (κ₀ x) (κ₁ x) ≤ g x) :
    probTvDist (μ.bind κ₀) (μ.bind κ₁) ≤ ∫ x, g x ∂μ := by
  have _ : IsProbabilityMeasure (μ.bind κ₀) := inferInstance
  have _ : IsProbabilityMeasure (μ.bind κ₁) := inferInstance
  rw [probTvDist_eq_iSup_abs_measureReal_sub]; refine ciSup_le fun B ↦ ?_
  by_cases hB : MeasurableSet B
  · rw [ciSup_pos hB]
    have hi (κ : Kernel α β) [IsMarkovKernel κ] : Integrable (fun x ↦ (κ x).real B) μ :=
      integrable_unit μ (κ.measurable_coe hB).ennreal_toReal.aestronglyMeasurable
        fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩
    have hb (κ : Kernel α β) [IsMarkovKernel κ] : (μ.bind κ).real B = ∫ x, (κ x).real B ∂μ := by
      rw [measureReal_def, Measure.bind_apply hB κ.aemeasurable, lintegral_congr fun x ↦
        (ENNReal.ofReal_toReal (measure_ne_top (κ x) B)).symm]
      exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg)
        (hi κ).aestronglyMeasurable).symm
    rw [hb κ₀, hb κ₁, ← integral_sub (hi κ₀) (hi κ₁)]
    exact abs_integral_le_integral_abs.trans (integral_mono ((hi κ₀).sub (hi κ₁)).abs hg_int
      fun x ↦ (abs_measureReal_sub_le_probTvDist (κ₀ x) (κ₁ x) hB).trans (hbound x))
  · rw [ciSup_neg hB, Real.sSup_empty]
    exact integral_nonneg fun x ↦ (probTvDist_nonneg _ _).trans (hbound x)

/-- Integral telescoping TV bound between sequential trajectory laws with `< T` guards. -/
theorem probTvDist_seqTrajLaw_le_integral {Pref : ℕ → Type*} [∀ t, MeasurableSpace (Pref t)]
    (μ₀ ν₀ : Measure (Pref 0)) [IsProbabilityMeasure μ₀]
    (step₀ step₁ : ∀ t, Kernel (Pref t) (Pref (t + 1))) [∀ t, IsMarkovKernel (step₀ t)]
    [∀ t, IsMarkovKernel (step₁ t)] (T : ℕ) {η : ℝ} (hη : probTvDist μ₀ ν₀ ≤ η)
    (g : ∀ t, Pref t → ℝ) (hstep : ∀ t < T, ∀ p, probTvDist (step₀ t p) (step₁ t p) ≤ g t p)
    (hg_int : ∀ t < T, Integrable (g t) (seqTrajLaw μ₀ step₀ t)) :
    probTvDist (seqTrajLaw μ₀ step₀ T) (seqTrajLaw ν₀ step₁ T) ≤
      η + ∑ t ∈ Finset.range T, ∫ p, g t p ∂(seqTrajLaw μ₀ step₀ t) := by
  induction T with
  | zero => simpa using hη
  | succ t ih =>
    rw [seqTrajLaw_succ, seqTrajLaw_succ, Finset.sum_range_succ]
    have hL := probTvDist_bind_right_le_integral (seqTrajLaw μ₀ step₀ t) (step₀ t) (step₁ t)
      (hg_int t (Nat.lt_succ_self t)) (hstep t (Nat.lt_succ_self t))
    have hR := (probTvDist_bind_left_le (step₁ t) (seqTrajLaw μ₀ step₀ t)
      (seqTrajLaw ν₀ step₁ t)).trans (ih (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hg_int k (Nat.lt_succ_of_lt hk)))
    linarith [probTvDist_triangle ((seqTrajLaw μ₀ step₀ t).bind (step₀ t))
      ((seqTrajLaw μ₀ step₀ t).bind (step₁ t)) ((seqTrajLaw ν₀ step₁ t).bind (step₁ t))]

/-- One-step left-or-right IND-CPA ciphertext kernel updating `(K, ct_{<i})` along `query`. -/
noncomputable def multiQueryCtStepKernel (E : IndCpaScheme.{u, v})
    (query : (i : ℕ) → (Fin i → E.Ct) → E.Msg × E.Msg) (b : ℕ → Bool) (i : ℕ) :
    Kernel (E.Key × (Fin i → E.Ct)) (E.Key × (Fin (i + 1) → E.Ct)) :=
  (Kernel.id ×ₖ (Kernel.const (E.Key × (Fin i → E.Ct)) E.randGen)).map
    fun p : (E.Key × (Fin i → E.Ct)) × E.Rand ↦ let q := query i p.1.2
      (p.1.1, (Fin.snoc p.1.2 (E.enc p.1.1 p.2 (if b i then q.2 else q.1)) : Fin (i + 1) → E.Ct))
private lemma measurable_multiQueryCtMap {E : IndCpaScheme.{u, v}}
    {query : (i : ℕ) → (Fin i → E.Ct) → E.Msg × E.Msg} (hquery : ∀ i, Measurable (query i))
    (b : ℕ → Bool) (i : ℕ) : Measurable (fun p : (E.Key × (Fin i → E.Ct)) × E.Rand ↦
      (p.1.1, (Fin.snoc p.1.2 (E.enc p.1.1 p.2
        (if b i then (query i p.1.2).2 else (query i p.1.2).1)) : Fin (i + 1) → E.Ct))) :=
  measurable_fst.fst.prodMk (measurable_finSnoc.comp (measurable_fst.snd.prodMk
    (E.measurable_enc.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk (by
      cases b i <;> [exact ((hquery i).comp measurable_fst.snd).fst;
        exact ((hquery i).comp measurable_fst.snd).snd])))))
instance isMarkovKernel_multiQueryCtStepKernel (E : IndCpaScheme.{u, v})
    (query : (i : ℕ) → (Fin i → E.Ct) → E.Msg × E.Msg) [Fact (∀ i, Measurable (query i))]
    (b : ℕ → Bool) (i : ℕ) : IsMarkovKernel (multiQueryCtStepKernel E query b i) :=
  Kernel.IsMarkovKernel.map _ (measurable_multiQueryCtMap Fact.out b i)
/-- Pointwise evaluation of `multiQueryCtStepKernel`. -/
@[simp, grind =] theorem multiQueryCtStepKernel_apply (E : IndCpaScheme.{u, v})
    (query : (i : ℕ) → (Fin i → E.Ct) → E.Msg × E.Msg) (hquery : ∀ i, Measurable (query i))
    (b : ℕ → Bool) (i : ℕ) (p : E.Key × (Fin i → E.Ct)) :
    multiQueryCtStepKernel E query b i p = E.randGen.map (fun r ↦ let q := query i p.2
      (p.1, (Fin.snoc p.2 (E.enc p.1 r (if b i then q.2 else q.1)) : Fin (i + 1) → E.Ct))) :=
  kid_prod_map (Kernel.const _ E.randGen) (measurable_multiQueryCtMap hquery b i) p

/-- Adaptive `Q`-query left-or-right ciphertext trace distribution for bit vector `b`. -/
noncomputable def multiQueryCtLaw (E : IndCpaScheme.{u, v}) (Q : ℕ)
    (query : (i : ℕ) → (Fin i → E.Ct) → E.Msg × E.Msg) (b : ℕ → Bool) : Measure (Fin Q → E.Ct) :=
  (seqTrajLaw (E.keyGen.map fun K ↦ (K, Fin.elim0)) (multiQueryCtStepKernel E query b) Q).map
    Prod.snd
/-- Definitional unfolding of `multiQueryCtLaw`. -/
theorem multiQueryCtLaw_def (E : IndCpaScheme.{u, v}) (Q : ℕ)
    (query : (i : ℕ) → (Fin i → E.Ct) → E.Msg × E.Msg) (b : ℕ → Bool) :
    multiQueryCtLaw E Q query b = (seqTrajLaw (E.keyGen.map fun K ↦ (K, Fin.elim0))
      (multiQueryCtStepKernel E query b) Q).map Prod.snd := by rfl
/-- `multiQueryCtLaw` is a probability measure whenever query maps are measurable. -/
theorem isProbabilityMeasure_multiQueryCtLaw (E : IndCpaScheme.{u, v}) (Q : ℕ)
    (query : (i : ℕ) → (Fin i → E.Ct) → E.Msg × E.Msg) (hquery : ∀ i, Measurable (query i))
    (b : ℕ → Bool) : IsProbabilityMeasure (multiQueryCtLaw E Q query b) :=
  have _ : Fact (∀ i, Measurable (query i)) := ⟨hquery⟩
  have _ := isProb_initPair E.keyGen (Fin.elim0 : Fin 0 → E.Ct)
  (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance

/-- Acceptance probability `Pr[A(Enc_K(m_b)) = 1]` of a `MultiQueryIndCpaAdversary`. -/
noncomputable def MultiQueryIndCpaAdversary.evalProb {E : IndCpaScheme.{u, v}} {Advice : Type u}
    [MeasurableSpace Advice] {Q : ℕ} (A : MultiQueryIndCpaAdversary.{u, v, r} E Advice Q)
    (advice : Advice) (b : Bool) : ℝ :=
  ∫ ω, (multiQueryCtLaw E Q (fun i tr ↦ A.queryPair i advice ω tr)
    (fun _ ↦ b)).real {ct | A.decide advice ω ct = true} ∂A.tapeLaw
/-- Definitional unfolding of `MultiQueryIndCpaAdversary.evalProb`. -/
theorem MultiQueryIndCpaAdversary.evalProb_def {E : IndCpaScheme.{u, v}} {Advice : Type u}
    [MeasurableSpace Advice] {Q : ℕ} (A : MultiQueryIndCpaAdversary.{u, v, r} E Advice Q)
    (advice : Advice) (b : Bool) : A.evalProb advice b =
      ∫ ω, (multiQueryCtLaw E Q (fun i tr ↦ A.queryPair i advice ω tr)
        (fun _ ↦ b)).real {ct | A.decide advice ω ct = true} ∂A.tapeLaw := by rfl
/-- Left-or-right advantage of a `MultiQueryIndCpaAdversary` at `advice`. -/
noncomputable def MultiQueryIndCpaAdversary.adv {E : IndCpaScheme.{u, v}} {Advice : Type u}
    [MeasurableSpace Advice] {Q : ℕ} (A : MultiQueryIndCpaAdversary.{u, v, r} E Advice Q)
    (advice : Advice) : ℝ := |A.evalProb advice false - A.evalProb advice true|
/-- Definitional unfolding of `MultiQueryIndCpaAdversary.adv`. -/
theorem MultiQueryIndCpaAdversary.adv_def {E : IndCpaScheme.{u, v}} {Advice : Type u}
    [MeasurableSpace Advice] {Q : ℕ} (A : MultiQueryIndCpaAdversary.{u, v, r} E Advice Q)
    (advice : Advice) :
    A.adv advice = |A.evalProb advice false - A.evalProb advice true| := by rfl
/-- Multi-query IND-CPA advantage `Adv^{ind-cpa}_E(q', Q')` over adversaries of size `≤ q'`
and query count `≤ Q'`. -/
noncomputable def multiQueryIndCpaAdv (E : IndCpaScheme.{u, v}) (Advice : Type u)
    [MeasurableSpace Advice] (q' Q' : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (Q : ℕ) (A : MultiQueryIndCpaAdversary.{u, v, r} E Advice Q)
    (advice : Advice), Q ≤ Q' ∧ A.circuitSize ≤ q' ∧ r = min 1 (A.adv advice)}
/-- Definitional unfolding of `multiQueryIndCpaAdv`. -/
theorem multiQueryIndCpaAdv_def (E : IndCpaScheme.{u, v}) (Advice : Type u)
    [MeasurableSpace Advice] (q' Q' : ℕ) : multiQueryIndCpaAdv.{u, v, r} E Advice q' Q' =
      sSup {r : ℝ | ∃ (Q : ℕ) (A : MultiQueryIndCpaAdversary.{u, v, r} E Advice Q)
        (advice : Advice), Q ≤ Q' ∧ A.circuitSize ≤ q' ∧ r = min 1 (A.adv advice)} := by rfl
/-- Nonnegativity of `multiQueryIndCpaAdv`. -/
theorem multiQueryIndCpaAdv_nonneg (E : IndCpaScheme.{u, v}) (Advice : Type u)
    [MeasurableSpace Advice] (q' Q' : ℕ) : 0 ≤ multiQueryIndCpaAdv.{u, v, r} E Advice q' Q' :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, hr⟩ ↦ hr ▸ le_min zero_le_one (abs_nonneg _)
/-- Advantage of `MultiQueryIndCpaAdversary` is bounded by `multiQueryIndCpaAdv`. -/
theorem MultiQueryIndCpaAdversary.adv_le_multiQueryIndCpaAdv {E : IndCpaScheme.{u, v}}
    {Advice : Type u} [MeasurableSpace Advice] {Q q' Q' : ℕ}
    (A : MultiQueryIndCpaAdversary.{u, v, r} E Advice Q) (advice : Advice) (hQ : Q ≤ Q')
    (hq : A.circuitSize ≤ q') : A.adv advice ≤ multiQueryIndCpaAdv.{u, v, r} E Advice q' Q' := by
  have _ (ω : A.Tape) (b : Bool) := isProbabilityMeasure_multiQueryCtLaw E Q
    (fun i tr ↦ A.queryPair i advice ω tr) (fun i ↦ (A.measurable_queryPair i).comp
      ((measurable_const (a := (advice, ω))).prodMk measurable_id)) (fun _ ↦ b)
  have hle (b : Bool) : 0 ≤ A.evalProb advice b ∧ A.evalProb advice b ≤ 1 :=
    ⟨integral_nonneg fun _ ↦ measureReal_nonneg, (integral_mono_of_nonneg (Eventually.of_forall
      fun _ ↦ measureReal_nonneg) (integrable_const 1) (Eventually.of_forall
        fun _ ↦ measureReal_le_one)).trans_eq (by simp)⟩
  have h1 : A.adv advice ≤ 1 := by
    rw [A.adv_def]; exact abs_le.2 ⟨by linarith [hle false, hle true],
      by linarith [hle true, hle false]⟩
  rw [← min_eq_right h1, multiQueryIndCpaAdv_def]
  exact le_csSup ⟨1, fun _ ⟨_, _, _, _, _, hr⟩ ↦ hr ▸ min_le_left 1 _⟩ ⟨Q, A, advice, hQ, hq, rfl⟩

/-- Setup bundling a multi-query IND-CPA scheme, adaptive adversary, adaptive timing scheduler,
timing response `τ`, noise kernel `noiseKernel`, and key-independent profiled simulator. -/
structure AdaptiveTimingCpaSetup (E : IndCpaScheme.{u, v}) (Advice : Type u)
    [MeasurableSpace Advice] (Q : ℕ) where
  /-- Session identifier space. -/ SID : Type*
  /-- Measurable space on `SID`. -/ [instMeasSID : MeasurableSpace SID]
  /-- Timing microarchitectural state space. -/ Theta : Type*
  /-- Measurable space on `Theta`. -/ [instMeasTheta : MeasurableSpace Theta]
  /-- Timing measurement site space. -/ Site : Type*
  /-- Measurable space on `Site`. -/ [instMeasSite : MeasurableSpace Site]
  /-- Adversary random-tape space. -/ TapeD : Type r
  /-- Measurable space on `TapeD`. -/ [instMeasTapeD : MeasurableSpace TapeD]
  /-- Adversary random-tape probability law. -/ tapeLawD : Measure TapeD
  [instProbTapeD : IsProbabilityMeasure tapeLawD]
  /-- Profiled-timing simulation tape space. -/ TapeProf : Type r
  /-- Measurable space on `TapeProf`. -/ [instMeasTapeProf : MeasurableSpace TapeProf]
  /-- Profiled-timing tape probability law. -/ tapeLawProf : Measure TapeProf
  [instProbTapeProf : IsProbabilityMeasure tapeLawProf]
  /-- Adaptive adversary distinguisher. -/
  distinguisher : CompDistinguisher (Advice × (Fin Q → SID × E.Ct × ℝ)) TapeD tapeLawD
  /-- Adaptive query selector `(i, advice, tr_{<i}) ↦ (m₀, m₁, sid)`. -/
  queryTriple : (i : ℕ) → Advice → (Fin i → SID × E.Ct × ℝ) → E.Msg × E.Msg × SID
  measurable_queryTriple :
    ∀ i, Measurable (fun p : Advice × (Fin i → SID × E.Ct × ℝ) ↦ queryTriple i p.1 p.2)
  /-- Adaptive timing scheduler `S` selecting measurement site. -/
  schedSite : (i : ℕ) → Advice → (Fin i → SID × E.Ct × ℝ) → Site
  measurable_schedSite :
    ∀ i, Measurable (fun p : Advice × (Fin i → SID × E.Ct × ℝ) ↦ schedSite i p.1 p.2)
  /-- Microarchitectural timing-state transition kernel. -/
  thetaKernel : (i : ℕ) → Kernel (E.Key × (Fin i → SID × E.Ct × ℝ)) Theta
  [instMarkovTheta : ∀ i, IsMarkovKernel (thetaKernel i)]
  /-- Deterministic timing mean/map `τ_j(K, r, m, θ)`. -/
  tau : Site → E.Key → E.Rand → E.Msg → Theta → ℝ
  measurable_tau : Measurable (fun p : Site × E.Key × E.Rand × E.Msg × Theta ↦
    tau p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  /-- Conditional timing noise kernel `N_{i, j}`. -/
  noiseKernel : (i : ℕ) → Kernel (Site × E.Key × E.Rand × E.Msg × Theta) ℝ
  [instMarkovNoise : ∀ i, IsMarkovKernel (noiseKernel i)]
  /-- Key-independent profiled timing simulator. -/
  profTimingOut : (i : ℕ) → Site → Advice → (Fin i → SID × E.Ct × ℝ) → TapeProf → ℝ
  measurable_profTimingOut : ∀ i, Measurable (fun p :
    (Site × Advice × (Fin i → SID × E.Ct × ℝ)) × TapeProf ↦
      profTimingOut i p.1.1 p.1.2.1 p.1.2.2 p.2)
scoped[Papers.arxiv_2607_03610] attribute [instance] AdaptiveTimingCpaSetup.instMeasSID
  AdaptiveTimingCpaSetup.instMeasTheta AdaptiveTimingCpaSetup.instMeasSite
  AdaptiveTimingCpaSetup.instMeasTapeD AdaptiveTimingCpaSetup.instProbTapeD
  AdaptiveTimingCpaSetup.instMeasTapeProf AdaptiveTimingCpaSetup.instProbTapeProf
  AdaptiveTimingCpaSetup.instMarkovTheta AdaptiveTimingCpaSetup.instMarkovNoise

section AdaptiveTimingLaws
variable {E : IndCpaScheme.{u, v}} {Advice : Type u} [MeasurableSpace Advice] {Q : ℕ}
  (cfg : AdaptiveTimingCpaSetup.{u, v, r} E Advice Q)

private abbrev TimingTr (SID Ct : Type*) (i : ℕ) := Fin i → SID × Ct × ℝ
private abbrev KeyTr (SID Ct Key : Type*) (i : ℕ) := Key × TimingTr SID Ct i

/-- Difference `|τ_j(K, r, m_1, θ) - τ_j(K, r, m_0, θ)|` at query step `i`. -/
def timingTauGap (advice : Advice) (i : ℕ)
    (p : (E.Key × (Fin i → cfg.SID × E.Ct × ℝ)) × E.Rand) (θ : cfg.Theta) : ℝ :=
  let j := cfg.schedSite i advice p.1.2; let trip := cfg.queryTriple i advice p.1.2
  |cfg.tau j p.1.1 p.2 trip.2.1 θ - cfg.tau j p.1.1 p.2 trip.1 θ|
/-- Definitional unfolding of `timingTauGap`. -/
theorem timingTauGap_def (advice : Advice) (i : ℕ) : timingTauGap cfg advice i = fun p θ ↦
    let j := cfg.schedSite i advice p.1.2; let trip := cfg.queryTriple i advice p.1.2
    |cfg.tau j p.1.1 p.2 trip.2.1 θ - cfg.tau j p.1.1 p.2 trip.1 θ| := by rfl
/-- Pointwise evaluation of `timingTauGap`. -/
@[simp, grind =] theorem timingTauGap_apply (advice : Advice) (i : ℕ)
    (p : (E.Key × (Fin i → cfg.SID × E.Ct × ℝ)) × E.Rand) (θ : cfg.Theta) :
    timingTauGap cfg advice i p θ = let j := cfg.schedSite i advice p.1.2
      let trip := cfg.queryTriple i advice p.1.2
      |cfg.tau j p.1.1 p.2 trip.2.1 θ - cfg.tau j p.1.1 p.2 trip.1 θ| := by rfl

private lemma meas_qP (advice : Advice) (b : Bool) (i : ℕ) : Measurable (fun tr :
    TimingTr cfg.SID E.Ct i ↦ let t := cfg.queryTriple i advice tr; if b then t.2.1 else t.1) :=
  have h := (cfg.measurable_queryTriple i).comp (measurable_prodMk_left (x := advice))
  by cases b <;> [exact h.fst; exact h.snd.fst]
private lemma meas_rArgs (advice : Advice) (b : Bool) (i : ℕ) :
    Measurable (fun q : (KeyTr cfg.SID E.Ct E.Key i × E.Rand) × cfg.Theta ↦
      let t := cfg.queryTriple i advice q.1.1.2
      (cfg.schedSite i advice q.1.1.2, q.1.1.1, q.1.2, if b then t.2.1 else t.1, q.2)) :=
  ((cfg.measurable_schedSite i).comp ((measurable_prodMk_left (x := advice)).comp
    measurable_fst.fst.snd)).prodMk (measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk
    (((meas_qP cfg advice b i).comp measurable_fst.fst.snd).prodMk measurable_snd)))
private lemma meas_rOut (advice : Advice) (b : Bool) (i : ℕ) :
    Measurable (fun q : ((KeyTr cfg.SID E.Ct E.Key i × E.Rand) × cfg.Theta) × ℝ ↦
      let t := cfg.queryTriple i advice q.1.1.1.2
      cfg.tau (cfg.schedSite i advice q.1.1.1.2) q.1.1.1.1 q.1.1.2
        (if b then t.2.1 else t.1) q.1.2 + q.2) :=
  (cfg.measurable_tau.comp ((meas_rArgs cfg advice b i).comp measurable_fst)).add measurable_snd
private lemma meas_timingTauGap (advice : Advice) (i : ℕ) :
    Measurable (fun q : (KeyTr cfg.SID E.Ct E.Key i × E.Rand) × cfg.Theta ↦
      timingTauGap cfg advice i q.1 q.2) :=
  continuous_abs.measurable.comp ((cfg.measurable_tau.comp (meas_rArgs cfg advice true i)).sub
    (cfg.measurable_tau.comp (meas_rArgs cfg advice false i)))

/-- Real timing-coordinate Markov kernel sampling `τ_j(K, r, m_b, θ) + N_{i,j}`. -/
noncomputable def realTimingSampleKernel (advice : Advice) (b : Bool) (i : ℕ) :
    Kernel ((E.Key × (Fin i → cfg.SID × E.Ct × ℝ)) × E.Rand) ℝ :=
  ((Kernel.id ×ₖ (cfg.noiseKernel i).comap _ (meas_rArgs cfg advice b i)).map fun q ↦
    let trip := cfg.queryTriple i advice q.1.1.1.2
    cfg.tau (cfg.schedSite i advice q.1.1.1.2) q.1.1.1.1 q.1.1.2
      (if b then trip.2.1 else trip.1) q.1.2 + q.2) ∘ₖ
    (Kernel.id ×ₖ (cfg.thetaKernel i).comap Prod.fst measurable_fst)
instance isMarkovKernel_realTimingSampleKernel (advice : Advice) (b : Bool) (i : ℕ) :
    IsMarkovKernel (realTimingSampleKernel cfg advice b i) :=
  have _ := Kernel.IsMarkovKernel.map (Kernel.id ×ₖ (cfg.noiseKernel i).comap _
    (meas_rArgs cfg advice b i)) (meas_rOut cfg advice b i)
  Kernel.IsMarkovKernel.comp _ _
/-- Pointwise evaluation of `realTimingSampleKernel`. -/
theorem realTimingSampleKernel_apply (advice : Advice) (b : Bool) (i : ℕ)
    (K : E.Key) (tr : Fin i → cfg.SID × E.Ct × ℝ) (r : E.Rand) :
    realTimingSampleKernel cfg advice b i ((K, tr), r) = (cfg.thetaKernel i (K, tr)).bind fun θ ↦
      let j := cfg.schedSite i advice tr; let trip := cfg.queryTriple i advice tr
      let m := if b then trip.2.1 else trip.1
      (cfg.noiseKernel i (j, K, r, m, θ)).map (fun n ↦ cfg.tau j K r m θ + n) := by
  dsimp [realTimingSampleKernel]; rw [Kernel.comp_apply, Kernel.prod_apply, Kernel.id_apply,
    Kernel.comap_apply, Measure.dirac_prod, Measure.bind_map measurable_prodMk_left.aemeasurable
      (Kernel.measurable _).aemeasurable]
  exact Measure.bind_congr_right (Eventually.of_forall fun θ ↦ by
    dsimp only; rw [kid_prod_map _ (meas_rOut cfg advice b i), Kernel.comap_apply])

private lemma meas_pOut (advice : Advice) (i : ℕ) :
    Measurable (fun q : TimingTr cfg.SID E.Ct i × cfg.TapeProf ↦
      cfg.profTimingOut i (cfg.schedSite i advice q.1) advice q.1 q.2) :=
  (cfg.measurable_profTimingOut i).comp ((((cfg.measurable_schedSite i).comp
    ((measurable_prodMk_left (x := advice)).comp measurable_fst)).prodMk
    ((measurable_prodMk_left (x := advice)).comp measurable_fst)).prodMk measurable_snd)
/-- Key-independent profiled timing distribution kernel `profTimingKernel` given `tr_{<i}`. -/
noncomputable def profTimingKernel (advice : Advice) (i : ℕ) :
    Kernel (Fin i → cfg.SID × E.Ct × ℝ) ℝ :=
  (Kernel.id ×ₖ Kernel.const (Fin i → cfg.SID × E.Ct × ℝ) cfg.tapeLawProf).map
    fun q ↦ cfg.profTimingOut i (cfg.schedSite i advice q.1) advice q.1 q.2
instance isMarkovKernel_profTimingKernel (advice : Advice) (i : ℕ) :
    IsMarkovKernel (profTimingKernel cfg advice i) :=
  Kernel.IsMarkovKernel.map _ (meas_pOut cfg advice i)
/-- Pointwise evaluation of `profTimingKernel`. -/
@[simp, grind =] theorem profTimingKernel_apply (advice : Advice) (i : ℕ)
    (tr : Fin i → cfg.SID × E.Ct × ℝ) : profTimingKernel cfg advice i tr = cfg.tapeLawProf.map
      (fun ω ↦ cfg.profTimingOut i (cfg.schedSite i advice tr) advice tr ω) :=
  kid_prod_map (Kernel.const _ cfg.tapeLawProf) (meas_pOut cfg advice i) tr

private def timingStepAssemble (advice : Advice) (b_fn : ℕ → Bool) (i : ℕ)
    (q : (KeyTr cfg.SID E.Ct E.Key i × E.Rand) × ℝ) : KeyTr cfg.SID E.Ct E.Key (i + 1) :=
  let t := cfg.queryTriple i advice q.1.1.2
  (q.1.1.1, Fin.snoc q.1.1.2 (t.2.2, E.enc q.1.1.1 q.1.2 (if b_fn i then t.2.1 else t.1), q.2))
private lemma meas_tAssemble (advice : Advice) (b_fn : ℕ → Bool) (i : ℕ) :
    Measurable (timingStepAssemble cfg advice b_fn i) :=
  let htr : Measurable (fun q : (KeyTr cfg.SID E.Ct E.Key i × E.Rand) × ℝ ↦ q.1.1.2) :=
    measurable_fst.fst.snd
  measurable_fst.fst.fst.prodMk (measurable_finSnoc.comp (htr.prodMk (((cfg.measurable_queryTriple
    i).comp ((measurable_prodMk_left (x := advice)).comp htr)).snd.snd.prodMk
    ((E.measurable_enc.comp ((measurable_fst.fst.fst.prodMk measurable_fst.snd).prodMk
      ((meas_qP cfg advice (b_fn i) i).comp htr))).prodMk measurable_snd))))

/-- Unified adaptive-timing step kernel parameterized by a timing sample kernel `tKer`. -/
noncomputable def timingStepWithKernel (advice : Advice) (b_fn : ℕ → Bool) (i : ℕ)
    (tKer : Kernel ((E.Key × (Fin i → cfg.SID × E.Ct × ℝ)) × E.Rand) ℝ) :
    Kernel (E.Key × (Fin i → cfg.SID × E.Ct × ℝ)) (E.Key × (Fin (i + 1) → cfg.SID × E.Ct × ℝ)) :=
  ((Kernel.id ×ₖ tKer).map (timingStepAssemble cfg advice b_fn i)) ∘ₖ
    (Kernel.id ×ₖ Kernel.const (E.Key × (Fin i → cfg.SID × E.Ct × ℝ)) E.randGen)
instance isMarkovKernel_timingStepWithKernel (advice : Advice) (b_fn : ℕ → Bool) (i : ℕ)
    (tKer : Kernel ((E.Key × (Fin i → cfg.SID × E.Ct × ℝ)) × E.Rand) ℝ) [IsMarkovKernel tKer] :
    IsMarkovKernel (timingStepWithKernel cfg advice b_fn i tKer) :=
  have _ := Kernel.IsMarkovKernel.map (Kernel.id ×ₖ tKer) (meas_tAssemble cfg advice b_fn i)
  Kernel.IsMarkovKernel.comp _ _
/-- Pointwise evaluation of `timingStepWithKernel`. -/
theorem timingStepWithKernel_apply (advice : Advice) (b_fn : ℕ → Bool) (i : ℕ)
    (tKer : Kernel ((E.Key × (Fin i → cfg.SID × E.Ct × ℝ)) × E.Rand) ℝ) [IsMarkovKernel tKer]
    (K : E.Key) (tr : Fin i → cfg.SID × E.Ct × ℝ) :
    timingStepWithKernel cfg advice b_fn i tKer (K, tr) = E.randGen.bind fun r ↦
      let trip := cfg.queryTriple i advice tr; let m := if b_fn i then trip.2.1 else trip.1
      (tKer ((K, tr), r)).map fun tval ↦ (K, (Fin.snoc tr (trip.2.2, E.enc K r m, tval) :
        Fin (i + 1) → cfg.SID × E.Ct × ℝ)) := by
  have hm := meas_tAssemble cfg advice b_fn i
  have _ := Kernel.IsMarkovKernel.map (Kernel.id ×ₖ tKer) hm
  rw [timingStepWithKernel, Kernel.comp_apply, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.bind_map measurable_prodMk_left.aemeasurable
      (Kernel.measurable _).aemeasurable]
  exact Measure.bind_congr_right (Eventually.of_forall fun r ↦ kid_prod_map tKer hm ((K, tr), r))

private lemma probTvDist_timingStepWithKernel_le (advice : Advice) (b_fn : ℕ → Bool) (i : ℕ)
    (tKer₀ tKer₁ : Kernel (KeyTr cfg.SID E.Ct E.Key i × E.Rand) ℝ) [IsMarkovKernel tKer₀]
    [IsMarkovKernel tKer₁] (K : E.Key) (tr : TimingTr cfg.SID E.Ct i) (g : E.Rand → ℝ)
    (hg : Integrable g E.randGen)
    (hbd : ∀ r, probTvDist (tKer₀ ((K, tr), r)) (tKer₁ ((K, tr), r)) ≤ g r) :
    probTvDist (timingStepWithKernel cfg advice b_fn i tKer₀ (K, tr))
        (timingStepWithKernel cfg advice b_fn i tKer₁ (K, tr)) ≤ ∫ r, g r ∂E.randGen := by
  let f : E.Rand × ℝ → KeyTr cfg.SID E.Ct E.Key (i + 1) :=
    fun p ↦ timingStepAssemble cfg advice b_fn i (((K, tr), p.1), p.2)
  have hf : Measurable f := (meas_tAssemble cfg advice b_fn i).comp
    (((measurable_prodMk_left (x := (K, tr))).comp measurable_fst).prodMk measurable_snd)
  let mkK (tK : Kernel _ ℝ) [IsMarkovKernel tK] := (Kernel.id ×ₖ tK.comap (fun r ↦ ((K, tr), r))
    (measurable_prodMk_left (x := (K, tr)))).map f
  have _ (tK : Kernel _ ℝ) [IsMarkovKernel tK] : IsMarkovKernel (mkK tK) :=
    Kernel.IsMarkovKernel.map _ hf
  have hmk (tK : Kernel _ ℝ) [IsMarkovKernel tK] :
      timingStepWithKernel cfg advice b_fn i tK (K, tr) = E.randGen.bind (mkK tK) :=
    (timingStepWithKernel_apply cfg advice b_fn i tK K tr).trans (Measure.bind_congr_right
      (Eventually.of_forall fun r ↦ by rw [kid_prod_map _ hf r, Kernel.comap_apply]; rfl))
  rw [hmk tKer₀, hmk tKer₁]; refine probTvDist_bind_right_le_integral E.randGen _ _ hg fun r ↦ ?_
  rw [kid_prod_map _ hf r, kid_prod_map _ hf r, Kernel.comap_apply, Kernel.comap_apply]
  exact (probTvDist_map_le (hf.comp measurable_prodMk_left) _ _).trans (hbd r)

/-- One-step real adaptive-timing encryption kernel in world `b : Bool`. -/
noncomputable def timingRealStepKernel (advice : Advice) (b : Bool) (i : ℕ) :
    Kernel (E.Key × (Fin i → cfg.SID × E.Ct × ℝ))
      (E.Key × (Fin (i + 1) → cfg.SID × E.Ct × ℝ)) :=
  timingStepWithKernel cfg advice (fun _ ↦ b) i (realTimingSampleKernel cfg advice b i)
instance isMarkovKernel_timingRealStepKernel (advice : Advice) (b : Bool) (i : ℕ) :
    IsMarkovKernel (timingRealStepKernel cfg advice b i) := by
  dsimp [timingRealStepKernel]; infer_instance
/-- Real left-or-right timing transcript distribution on `Fin Q → SID × E.Ct × ℝ`. -/
noncomputable def timingRealTraceLaw (advice : Advice) (b : Bool) :
    Measure (Fin Q → cfg.SID × E.Ct × ℝ) :=
  (seqTrajLaw (E.keyGen.map fun K ↦ (K, Fin.elim0)) (timingRealStepKernel cfg advice b) Q).map
    Prod.snd
instance isProbabilityMeasure_timingRealTraceLaw (advice : Advice) (b : Bool) :
    IsProbabilityMeasure (timingRealTraceLaw cfg advice b) :=
  have _ := isProb_initPair E.keyGen (Fin.elim0 : Fin 0 → cfg.SID × E.Ct × ℝ)
  (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
/-- Profiled step kernel replacing real timing by key-independent `profTimingKernel`. -/
noncomputable def timingProfStepKernel (advice : Advice) (b_fn : ℕ → Bool) (i : ℕ) :
    Kernel (E.Key × (Fin i → cfg.SID × E.Ct × ℝ))
      (E.Key × (Fin (i + 1) → cfg.SID × E.Ct × ℝ)) :=
  timingStepWithKernel cfg advice b_fn i
    ((profTimingKernel cfg advice i).comap (fun p ↦ p.1.2) measurable_fst.snd)
instance isMarkovKernel_timingProfStepKernel (advice : Advice) (b_fn : ℕ → Bool) (i : ℕ) :
    IsMarkovKernel (timingProfStepKernel cfg advice b_fn i) := by
  dsimp [timingProfStepKernel]; infer_instance
/-- Profiled hybrid transcript law for bit schedule `b_fn`. -/
noncomputable def timingProfTraceLaw (advice : Advice) (b_fn : ℕ → Bool) :
    Measure (Fin Q → cfg.SID × E.Ct × ℝ) :=
  (seqTrajLaw (E.keyGen.map fun K ↦ (K, Fin.elim0)) (timingProfStepKernel cfg advice b_fn) Q).map
    Prod.snd
instance isProbabilityMeasure_timingProfTraceLaw (advice : Advice) (b_fn : ℕ → Bool) :
    IsProbabilityMeasure (timingProfTraceLaw cfg advice b_fn) :=
  have _ := isProb_initPair E.keyGen (Fin.elim0 : Fin 0 → cfg.SID × E.Ct × ℝ)
  (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance

private lemma timingProfTraceLaw_congr_lt (advice : Advice) (b₁ b₂ : ℕ → Bool)
    (h : ∀ i < Q, b₁ i = b₂ i) :
    timingProfTraceLaw cfg advice b₁ = timingProfTraceLaw cfg advice b₂ := by
  suffices ∀ t, (∀ i < t, b₁ i = b₂ i) →
      seqTrajLaw (E.keyGen.map fun K ↦ (K, Fin.elim0)) (timingProfStepKernel cfg advice b₁) t =
      seqTrajLaw (E.keyGen.map fun K ↦ (K, Fin.elim0)) (timingProfStepKernel cfg advice b₂) t from
    congrArg (Measure.map Prod.snd) (this Q h)
  intro t; induction t with
  | zero => intro _; simp only [seqTrajLaw_zero]
  | succ t ih =>
    intro ht; rw [seqTrajLaw_succ, seqTrajLaw_succ, ih fun i hi ↦ ht i (Nat.lt_succ_of_lt hi)]
    exact Measure.bind_congr_right (Eventually.of_forall fun ⟨K, tr⟩ ↦ by
      simp only [timingProfStepKernel, timingStepWithKernel_apply, ht t (Nat.lt_succ_self t)])

/-- Explicit `Q + 2`-hop hybrid sequence `G_0, ..., G_{Q+2}` interpolating between `b = false` and
`b = true` real timing experiments via the `Q` ciphertext-switching profiled hybrids. -/
noncomputable def timingHybridLaw (advice : Advice) (j : ℕ) :
    Measure (Fin Q → cfg.SID × E.Ct × ℝ) :=
  if j = 0 then timingRealTraceLaw cfg advice false
  else if j ≤ Q + 1 then timingProfTraceLaw cfg advice (fun i ↦ decide (i < j - 1))
  else timingRealTraceLaw cfg advice true
/-- Base hybrid `G_0` coincides with the real world-0 experiment. -/
theorem timingHybridLaw_zero (advice : Advice) :
    timingHybridLaw cfg advice 0 = timingRealTraceLaw cfg advice false := by simp [timingHybridLaw]
/-- Terminal hybrid `G_{Q+2}` coincides with the real world-1 experiment. -/
theorem timingHybridLaw_terminal (advice : Advice) :
    timingHybridLaw cfg advice (Q + 2) = timingRealTraceLaw cfg advice true := by
  simp [timingHybridLaw, show ¬ Q + 2 ≤ Q + 1 by omega]
/-- Intermediate hybrid `G_{h+1}` (`0 ≤ h ≤ Q`) switches the first `h` ciphertexts while fixing
profiled timing. -/
theorem timingHybridLaw_succ_le (advice : Advice) {h : ℕ} (hh : h ≤ Q) :
    timingHybridLaw cfg advice (h + 1) =
      timingProfTraceLaw cfg advice (fun i ↦ decide (i < h)) := by
  simp [timingHybridLaw, show h + 1 ≤ Q + 1 by omega]

/-- Deterministic reconstruction of the length-`t` public timing transcript from ciphertexts
`ct : Fin t → E.Ct` and profiled timing randomness `ω : Fin t → cfg.TapeProf`. -/
def reconstructTimingTr (advice : Advice) :
    (t : ℕ) → (Fin t → cfg.TapeProf) → (Fin t → E.Ct) → (Fin t → cfg.SID × E.Ct × ℝ)
  | 0, _, _ => Fin.elim0
  | t + 1, ω, ct =>
    let tr_p := reconstructTimingTr advice t (fun j ↦ ω j.castSucc) (fun j ↦ ct j.castSucc)
    let trip := cfg.queryTriple t advice tr_p
    Fin.snoc tr_p (trip.2.2, ct (Fin.last t),
      cfg.profTimingOut t (cfg.schedSite t advice tr_p) advice tr_p (ω (Fin.last t)))
private lemma meas_rec_joint : ∀ t : ℕ, Measurable (fun q : Advice × (Fin t → cfg.TapeProf) ×
    (Fin t → E.Ct) ↦ reconstructTimingTr cfg q.1 t q.2.1 q.2.2)
  | 0 => measurable_of_subsingleton_codomain _
  | t + 1 => have hp := (meas_rec_joint t).comp (measurable_fst.prodMk
      ((measurable_finInit.comp measurable_snd.fst).prodMk
        (measurable_finInit.comp measurable_snd.snd)))
    measurable_finSnoc.comp (hp.prodMk (((cfg.measurable_queryTriple t).comp
      (measurable_fst.prodMk hp)).snd.snd.prodMk (((measurable_pi_apply (Fin.last t)).comp
      measurable_snd.snd).prodMk ((cfg.measurable_profTimingOut t).comp ((((cfg.measurable_schedSite
      t).comp (measurable_fst.prodMk hp)).prodMk (measurable_fst.prodMk hp)).prodMk
        ((measurable_pi_apply (Fin.last t)).comp measurable_snd.fst))))))
private lemma meas_rec (advice : Advice) (t : ℕ) : Measurable (fun p : (Fin t → cfg.TapeProf) ×
    (Fin t → E.Ct) ↦ reconstructTimingTr cfg advice t p.1 p.2) :=
  (meas_rec_joint cfg t).comp (measurable_prodMk_left (x := advice))
private lemma meas_recPair (advice : Advice) (t : ℕ) (ω : Fin t → cfg.TapeProf) :
    Measurable (fun p : E.Key × (Fin t → E.Ct) ↦ (p.1, reconstructTimingTr cfg advice t ω p.2)) :=
  measurable_fst.prodMk ((meas_rec cfg advice t).comp ((measurable_const (a := ω)).prodMk
    measurable_snd))

/-- Reduction query generator embedding the left-or-right challenge at query `h : Fin Q`. -/
def timingRedQueryPair (advice : Advice) (h : Fin Q) (ω_prof : Fin Q → cfg.TapeProf) :
    (i : ℕ) → (Fin i → E.Ct) → E.Msg × E.Msg
  | i, ct => if hi : i ≤ Q then
      let trip := cfg.queryTriple i advice (reconstructTimingTr cfg advice i
        (fun j ↦ ω_prof ⟨j.1, lt_of_lt_of_le j.2 hi⟩) ct)
      if i < h.1 then (trip.2.1, trip.2.1)
      else if i = h.1 then (trip.1, trip.2.1) else (trip.1, trip.1)
    else let d := (cfg.queryTriple 0 advice Fin.elim0).1; (d, d)
private lemma meas_redQP (i : ℕ) :
    Measurable (fun p : (Advice × Fin Q × (Fin Q → cfg.TapeProf)) × (Fin i → E.Ct) ↦
      timingRedQueryPair cfg p.1.1 p.1.2.1 p.1.2.2 i p.2) := by
  dsimp only [timingRedQueryPair]; split_ifs with hi
  · have hω : Measurable (fun p : (Advice × Fin Q × (Fin Q → cfg.TapeProf)) × (Fin i → E.Ct) ↦
        fun j : Fin i ↦ p.1.2.2 ⟨j.1, lt_of_lt_of_le j.2 hi⟩) := measurable_pi_iff.2 fun j ↦
      (measurable_pi_apply (⟨j.1, lt_of_lt_of_le j.2 hi⟩ : Fin Q)).comp measurable_fst.snd.snd
    have htrip := (cfg.measurable_queryTriple i).comp (measurable_fst.fst.prodMk
      ((meas_rec_joint cfg i).comp (measurable_fst.fst.prodMk (hω.prodMk measurable_snd))))
    have hh : Measurable (fun p : (Advice × Fin Q × (Fin Q → cfg.TapeProf)) × (Fin i → E.Ct) ↦
        (p.1.2.1 : ℕ)) := measurable_from_top.comp measurable_fst.snd.fst
    have heq : {p : (Advice × Fin Q × (Fin Q → cfg.TapeProf)) × (Fin i → E.Ct) |
        i = p.1.2.1.1} = (fun p ↦ (p.1.2.1 : ℕ)) ⁻¹' {i} := Set.ext fun _ ↦ eq_comm
    exact (htrip.snd.fst.prodMk htrip.snd.fst).ite (hh measurableSet_Ioi)
      ((htrip.fst.prodMk htrip.snd.fst).ite (heq ▸ hh (measurableSet_singleton i))
        (htrip.fst.prodMk htrip.fst))
  · have hd : Measurable (fun p : (Advice × Fin Q × (Fin Q → cfg.TapeProf)) × (Fin i → E.Ct) ↦
        (cfg.queryTriple 0 p.1.1 Fin.elim0).1) :=
      ((cfg.measurable_queryTriple 0).comp (measurable_fst.fst.prodMk measurable_const)).fst
    exact hd.prodMk hd

/-- Concrete `Q`-query IND-CPA reduction adversary `indCpaTimingReduction` for `Q > 0`. -/
noncomputable def indCpaTimingReduction (hQ : 0 < Q) (overhead : ℕ) :
    MultiQueryIndCpaAdversary.{u, v, r} E Advice Q where
  Tape := Fin Q × cfg.TapeD × (Fin Q → cfg.TapeProf)
  tapeLaw := (Measure.uniformOfFinset (Finset.univ : Finset (Fin Q))).prod
    (cfg.tapeLawD.prod (Measure.pi fun _ : Fin Q ↦ cfg.tapeLawProf))
  instProbTape := have _ := isProb_unifQ hQ; inferInstance
  queryPair i advice ω ct := timingRedQueryPair cfg advice ω.1 ω.2.2 i ct
  measurable_queryPair i := (meas_redQP cfg i).comp ((measurable_fst.fst.prodMk
    (measurable_fst.snd.fst.prodMk measurable_fst.snd.snd.snd)).prodMk measurable_snd)
  decide advice ω ct := cfg.distinguisher.alg.out
    (advice, reconstructTimingTr cfg advice Q ω.2.2 ct) ω.2.1
  measurable_decide := cfg.distinguisher.measurable_out.comp ((measurable_fst.fst.prodMk
    ((meas_rec_joint cfg Q).comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.snd.snd.prodMk measurable_snd)))).prodMk measurable_fst.snd.snd.fst)
  circuitSize := cfg.distinguisher.circuitSize + overhead

private def ctStepMap (advice : Advice) (b_fn : ℕ → Bool) (t : ℕ)
    (q : ((Fin t → cfg.TapeProf) × (E.Key × (Fin t → E.Ct))) × E.Rand) :
    E.Key × (Fin (t + 1) → E.Ct) :=
  let trip := cfg.queryTriple t advice (reconstructTimingTr cfg advice t q.1.1 q.1.2.2)
  (q.1.2.1, (Fin.snoc q.1.2.2 (E.enc q.1.2.1 q.2 (if b_fn t then trip.2.1 else trip.1)) :
    Fin (t + 1) → E.Ct))
private lemma meas_ctStepMap (advice : Advice) (b_fn : ℕ → Bool) (t : ℕ) :
    Measurable (ctStepMap cfg advice b_fn t) :=
  measurable_fst.snd.fst.prodMk (measurable_finSnoc.comp (measurable_fst.snd.snd.prodMk
    (E.measurable_enc.comp ((measurable_fst.snd.fst.prodMk measurable_snd).prodMk ((meas_qP cfg
      advice (b_fn t) t).comp ((meas_rec cfg advice t).comp (measurable_fst.fst.prodMk
      measurable_fst.snd.snd)))))))
private noncomputable def seqProfCtKernel (advice : Advice) (b_fn : ℕ → Bool) :
    (t : ℕ) → Kernel (Fin t → cfg.TapeProf) (E.Key × (Fin t → E.Ct))
  | 0 => Kernel.const _ (E.keyGen.map fun K ↦ (K, Fin.elim0))
  | t + 1 => (((Kernel.id ×ₖ Kernel.const _ E.randGen).map (ctStepMap cfg advice b_fn t)) ∘ₖ
      (Kernel.id ×ₖ seqProfCtKernel advice b_fn t)).comap (fun ω j ↦ ω j.castSucc)
        measurable_finInit
private instance instMarkov_seqProfCt (advice : Advice) (b_fn : ℕ → Bool) :
    ∀ t : ℕ, IsMarkovKernel (seqProfCtKernel cfg advice b_fn t)
  | 0 => have _ := isProb_initPair E.keyGen (Fin.elim0 : Fin 0 → E.Ct)
         by dsimp [seqProfCtKernel]; infer_instance
  | t + 1 => have _ := instMarkov_seqProfCt advice b_fn t
    have _ := Kernel.IsMarkovKernel.map (Kernel.id ×ₖ Kernel.const _ E.randGen)
      (meas_ctStepMap cfg advice b_fn t)
    by dsimp [seqProfCtKernel]; infer_instance
private lemma seqProfCt_succ (advice : Advice) (b_fn : ℕ → Bool) (t : ℕ)
    (ω : Fin (t + 1) → cfg.TapeProf) : seqProfCtKernel cfg advice b_fn (t + 1) ω =
      (seqProfCtKernel cfg advice b_fn t (fun j ↦ ω j.castSucc)).bind fun p ↦ E.randGen.map
        fun r ↦ ctStepMap cfg advice b_fn t (((fun j ↦ ω j.castSucc), p), r) := by
  have _ := Kernel.IsMarkovKernel.map (Kernel.id ×ₖ Kernel.const _ E.randGen)
    (meas_ctStepMap cfg advice b_fn t)
  rw [seqProfCtKernel, Kernel.comap_apply, Kernel.comp_apply, Kernel.prod_apply, Kernel.id_apply,
    Measure.dirac_prod, Measure.bind_map measurable_prodMk_left.aemeasurable
      (Kernel.measurable _).aemeasurable]
  exact Measure.bind_congr_right (Eventually.of_forall fun _ ↦
    kid_prod_map (Kernel.const _ E.randGen) (meas_ctStepMap cfg advice b_fn t) _)
private noncomputable def recTimingKernel (advice : Advice) (b_fn : ℕ → Bool) (t : ℕ) :
    Kernel (Fin t → cfg.TapeProf) (KeyTr cfg.SID E.Ct E.Key t) :=
  (Kernel.id ×ₖ seqProfCtKernel cfg advice b_fn t).map
    fun q ↦ (q.2.1, reconstructTimingTr cfg advice t q.1 q.2.2)
private instance instMarkov_recTiming (advice : Advice) (b_fn : ℕ → Bool) (t : ℕ) :
    IsMarkovKernel (recTimingKernel cfg advice b_fn t) := Kernel.IsMarkovKernel.map _
  (measurable_snd.fst.prodMk ((meas_rec cfg advice t).comp (measurable_fst.prodMk
    measurable_snd.snd)))
private lemma recTimingKernel_apply (advice : Advice) (b_fn : ℕ → Bool) (t : ℕ)
    (ω : Fin t → cfg.TapeProf) : recTimingKernel cfg advice b_fn t ω =
      (seqProfCtKernel cfg advice b_fn t ω).map
        (fun p ↦ (p.1, reconstructTimingTr cfg advice t ω p.2)) :=
  kid_prod_map (seqProfCtKernel cfg advice b_fn t) (measurable_snd.fst.prodMk
    ((meas_rec cfg advice t).comp (measurable_fst.prodMk measurable_snd.snd))) ω

private lemma profStepLaw_eq_bind_recTimingKernel (advice : Advice) (b_fn : ℕ → Bool) : ∀ t : ℕ,
    seqTrajLaw (E.keyGen.map fun K ↦ (K, Fin.elim0)) (timingProfStepKernel cfg advice b_fn) t =
      (Measure.pi fun _ : Fin t ↦ cfg.tapeLawProf).bind (recTimingKernel cfg advice b_fn t)
  | 0 => by
    rw [seqTrajLaw_zero, show (Measure.pi fun _ : Fin 0 ↦ cfg.tapeLawProf) = Measure.dirac
        Fin.elim0 from Measure.pi_eq fun _ _ ↦ by simp, Measure.dirac_bind (Kernel.measurable _),
      recTimingKernel_apply, seqProfCtKernel, Kernel.const_apply,
      Measure.map_map (meas_recPair cfg advice 0 Fin.elim0) (by fun_prop)]; rfl
  | t + 1 => by
    let f_s := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ cfg.TapeProf) (Fin.last t)
    have hsplit : (Measure.pi fun _ : Fin (t + 1) ↦ cfg.tapeLawProf) = ((Measure.pi fun _ : Fin t ↦
        cfg.tapeLawProf).prod cfg.tapeLawProf).map (⇑f_s.symm ∘ Prod.swap) := by
      rw [← Measure.map_map f_s.symm.measurable measurable_swap, Measure.prod_swap,
        ← (measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ cfg.tapeLawProf)
          (Fin.last t)).map_eq, Measure.map_map f_s.symm.measurable f_s.measurable,
        MeasurableEquiv.symm_comp_self, Measure.map_id]
    have hm_sw : Measurable (fun a : (Fin t → cfg.TapeProf) × cfg.TapeProf ↦
        recTimingKernel cfg advice b_fn (t + 1) ((⇑f_s.symm ∘ Prod.swap) a)) :=
      (Kernel.measurable _).comp (f_s.symm.measurable.comp measurable_swap)
    rw [seqTrajLaw_succ, profStepLaw_eq_bind_recTimingKernel advice b_fn t,
      Measure.bind_bind (Kernel.measurable _).aemeasurable (Kernel.measurable _).aemeasurable,
      hsplit, Measure.bind_map (f_s.symm.measurable.comp measurable_swap).aemeasurable
        (Kernel.measurable _).aemeasurable, Measure.prod_eq_of_sfinite,
      Measure.bind_bind Measurable.map_prodMk_left.aemeasurable hm_sw.aemeasurable]
    refine Measure.bind_congr_right (Eventually.of_forall fun ω_p ↦ ?_); dsimp only
    rw [Measure.bind_map measurable_prodMk_left.aemeasurable hm_sw.aemeasurable,
      recTimingKernel_apply, Measure.bind_map (meas_recPair cfg advice t ω_p).aemeasurable
        (Kernel.measurable _).aemeasurable]
    let stepFn (q : (E.Key × (Fin t → E.Ct)) × E.Rand) (ω_l : cfg.TapeProf) :
        KeyTr cfg.SID E.Ct E.Key (t + 1) :=
      let tr := reconstructTimingTr cfg advice t ω_p q.1.2; let trip := cfg.queryTriple t advice tr
      (q.1.1, (Fin.snoc tr (trip.2.2, E.enc q.1.1 q.2 (if b_fn t then trip.2.1 else trip.1),
        cfg.profTimingOut t (cfg.schedSite t advice tr) advice tr ω_l) :
          TimingTr cfg.SID E.Ct (t + 1)))
    have htr : Measurable (fun z : ((E.Key × (Fin t → E.Ct)) × E.Rand) × cfg.TapeProf ↦
        reconstructTimingTr cfg advice t ω_p z.1.1.2) :=
      (meas_rec cfg advice t).comp ((measurable_const (a := ω_p)).prodMk measurable_fst.fst.snd)
    have hm_step : Measurable (fun z : ((E.Key × (Fin t → E.Ct)) × E.Rand) × cfg.TapeProf ↦
        stepFn z.1 z.2) := (meas_tAssemble cfg advice b_fn t).comp (((measurable_fst.fst.fst.prodMk
      htr).prodMk measurable_fst.snd).prodMk ((meas_pOut cfg advice t).comp
        (htr.prodMk measurable_snd)))
    have hL : ((seqProfCtKernel cfg advice b_fn t ω_p).bind fun p ↦ timingProfStepKernel cfg
          advice b_fn t (p.1, reconstructTimingTr cfg advice t ω_p p.2)) =
        ((seqProfCtKernel cfg advice b_fn t ω_p).prod E.randGen).bind
          (fun q ↦ cfg.tapeLawProf.map (stepFn q)) := by
      rw [Measure.prod_eq_of_sfinite, Measure.bind_bind Measurable.map_prodMk_left.aemeasurable
        (meas_const_map cfg.tapeLawProf hm_step).aemeasurable]
      refine Measure.bind_congr_right (Eventually.of_forall fun ⟨K, ct⟩ ↦ ?_)
      dsimp only
      rw [Measure.bind_map measurable_prodMk_left.aemeasurable (meas_const_map cfg.tapeLawProf
        hm_step).aemeasurable, timingProfStepKernel, timingStepWithKernel_apply]
      refine Measure.bind_congr_right (Eventually.of_forall fun r ↦ ?_)
      dsimp only
      rw [Kernel.comap_apply, profTimingKernel_apply]
      exact Measure.map_map ((meas_tAssemble cfg advice b_fn t).comp (measurable_prodMk_left
        (x := ((K, reconstructTimingTr cfg advice t ω_p ct), r))))
        ((meas_pOut cfg advice t).comp (measurable_prodMk_left
          (x := reconstructTimingTr cfg advice t ω_p ct)))
    have hR : (cfg.tapeLawProf.bind fun ω_l ↦ recTimingKernel cfg advice b_fn (t + 1)
          ((⇑f_s.symm ∘ Prod.swap) (ω_p, ω_l))) = cfg.tapeLawProf.bind fun ω_l ↦
        ((seqProfCtKernel cfg advice b_fn t ω_p).prod E.randGen).map (fun q ↦ stepFn q ω_l) := by
      refine Measure.bind_congr_right (Eventually.of_forall fun ω_l ↦ ?_)
      change recTimingKernel cfg advice b_fn (t + 1) (f_s.symm (ω_l, ω_p)) = _
      have hcast : (fun j : Fin t ↦ (f_s.symm (ω_l, ω_p)) j.castSucc) = ω_p :=
        funext fun j ↦ by simp [f_s]
      have hlast : f_s.symm (ω_l, ω_p) (Fin.last t) = ω_l := by simp [f_s]
      have hm_ct : Measurable (fun q : (E.Key × (Fin t → E.Ct)) × E.Rand ↦ ctStepMap cfg advice
          b_fn t ((ω_p, q.1), q.2)) := (meas_ctStepMap cfg advice b_fn t).comp
        (((measurable_const (a := ω_p)).prodMk measurable_fst).prodMk measurable_snd)
      rw [recTimingKernel_apply, seqProfCt_succ, hcast]
      dsimp only
      rw [map_prod_eq_bind _ E.randGen
          (f := fun q ↦ stepFn q ω_l) (hm_step.comp measurable_prodMk_right),
        Measure.map_bind (meas_const_map E.randGen hm_ct).aemeasurable
          (meas_recPair cfg advice (t + 1) _).aemeasurable]
      refine Measure.bind_congr_right (Eventually.of_forall fun ⟨K, ct⟩ ↦ ?_)
      dsimp only
      rw [show (fun b ↦ ctStepMap cfg advice b_fn t ((ω_p, K, ct), b)) = (fun q ↦ ctStepMap cfg
          advice b_fn t ((ω_p, q.1), q.2)) ∘ Prod.mk (K, ct) from rfl, Measure.map_map
        (meas_recPair cfg advice (t + 1) _) (hm_ct.comp (measurable_prodMk_left (x := (K, ct))))]
      congr 1; funext r; dsimp [ctStepMap, reconstructTimingTr, stepFn]
      rw [hcast, hlast]; simp [Fin.snoc_castSucc]
    rw [hL, hR]; exact bind_map_comm _ _ hm_step

private lemma seqProfCt_eq_multiQueryCt (advice : Advice) (h : Fin Q) (b : Bool)
    (ω_Q : Fin Q → cfg.TapeProf) : ∀ (t : ℕ) (ht : t ≤ Q),
      seqProfCtKernel cfg advice (fun i ↦ decide (i < if b then h.1 + 1 else h.1)) t
        (fun j : Fin t ↦ ω_Q ⟨j.1, lt_of_lt_of_le j.2 ht⟩) = seqTrajLaw (E.keyGen.map fun K ↦
          (K, Fin.elim0)) (multiQueryCtStepKernel E (timingRedQueryPair cfg advice h ω_Q)
          (fun _ ↦ b)) t
  | 0, _ => by rw [seqProfCtKernel, Kernel.const_apply, seqTrajLaw_zero]
  | t + 1, ht => by
    have hm_red : ∀ i, Measurable (timingRedQueryPair cfg advice h ω_Q i) := fun i ↦
      (meas_redQP cfg i).comp (measurable_prodMk_left (x := (advice, h, ω_Q)))
    rw [seqProfCt_succ, show (fun j : Fin t ↦ ω_Q ⟨j.castSucc.1, lt_of_lt_of_le j.castSucc.2 ht⟩)
      = fun j : Fin t ↦ ω_Q ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt ht)⟩ from rfl, seqTrajLaw_succ,
      seqProfCt_eq_multiQueryCt advice h b ω_Q t (Nat.le_of_lt ht)]
    refine Measure.bind_congr_right (Eventually.of_forall fun ⟨K, ct⟩ ↦ ?_)
    rw [multiQueryCtStepKernel_apply _ _ hm_red]; dsimp only [ctStepMap]; congr 1; funext r
    dsimp only [timingRedQueryPair]; rw [dite_eq_left (Nat.le_of_lt ht)]
    split_ifs <;> simp only [decide_eq_true_eq, Bool.not_eq_true] at * <;> omega

private lemma timingProf_evalProb_single (advice : Advice) (h : Fin Q) (b : Bool) :
    Measurable (fun p : cfg.TapeD × (Fin Q → cfg.TapeProf) ↦ (multiQueryCtLaw E Q
        (timingRedQueryPair cfg advice h p.2) (fun _ ↦ b)).real
      {ct | cfg.distinguisher.alg.out (advice, reconstructTimingTr cfg advice Q p.2 ct) p.1 =
        true}) ∧
    ∫ p : cfg.TapeD × (Fin Q → cfg.TapeProf), (multiQueryCtLaw E Q
        (timingRedQueryPair cfg advice h p.2) (fun _ ↦ b)).real
      {ct | cfg.distinguisher.alg.out (advice, reconstructTimingTr cfg advice Q p.2 ct) p.1 =
        true} ∂(cfg.tapeLawD.prod (Measure.pi fun _ : Fin Q ↦ cfg.tapeLawProf)) =
    cfg.distinguisher.evalProb ((Measure.dirac advice).prod (timingProfTraceLaw cfg advice
      (fun i ↦ decide (i < if b then h.1 + 1 else h.1)))) := by
  let π_prof : Measure (Fin Q → cfg.TapeProf) := Measure.pi fun _ : Fin Q ↦ cfg.tapeLawProf
  let F : cfg.TapeD × (Fin Q → cfg.TapeProf) → ℝ := fun p ↦ (multiQueryCtLaw E Q
      (timingRedQueryPair cfg advice h p.2) (fun _ ↦ b)).real
    {ct | cfg.distinguisher.alg.out (advice, reconstructTimingTr cfg advice Q p.2 ct) p.1 = true}
  change Measurable F ∧ ∫ p, F p ∂(cfg.tapeLawD.prod π_prof) = _
  let D := cfg.distinguisher; let b_fn : ℕ → Bool := fun i ↦ decide (i < if b then h.1 + 1 else h.1)
  let recOut := (recTimingKernel cfg advice b_fn Q).map Prod.snd
  have _ : IsMarkovKernel recOut := Kernel.IsMarkovKernel.map _ measurable_snd
  have hm_rec (ω_Q) : Measurable (reconstructTimingTr cfg advice Q ω_Q) :=
    (meas_rec cfg advice Q).comp (measurable_prodMk_left (x := ω_Q))
  have hrec_eq (ω_Q : Fin Q → cfg.TapeProf) : recOut ω_Q = (multiQueryCtLaw E Q
      (timingRedQueryPair cfg advice h ω_Q) (fun _ ↦ b)).map
      (reconstructTimingTr cfg advice Q ω_Q) := by
    rw [Kernel.map_apply _ measurable_snd, recTimingKernel_apply,
      Measure.map_map measurable_snd (meas_recPair cfg advice Q ω_Q)]
    change (seqProfCtKernel cfg advice b_fn Q ω_Q).map
      (reconstructTimingTr cfg advice Q ω_Q ∘ Prod.snd) = _
    rw [seqProfCt_eq_multiQueryCt cfg advice h b ω_Q Q le_rfl, multiQueryCtLaw_def,
      Measure.map_map (hm_rec ω_Q) measurable_snd]
  let S_swap : Set (TimingTr cfg.SID E.Ct Q × cfg.TapeD) :=
    {q | D.alg.out (advice, q.1) q.2 = true}
  have hS_swap : MeasurableSet S_swap := (D.measurable_out.comp (((measurable_prodMk_left
    (x := advice)).comp measurable_fst).prodMk measurable_snd)) (measurableSet_singleton true)
  let K_j : Kernel (cfg.TapeD × (Fin Q → cfg.TapeProf)) (TimingTr cfg.SID E.Ct Q × cfg.TapeD) :=
    (recOut.comap Prod.snd measurable_snd) ×ₖ Kernel.deterministic Prod.fst measurable_fst
  have hmF : Measurable F := by
    rw [show F = fun p ↦ (K_j p S_swap).toReal from funext fun ⟨ω_D, ω_Q⟩ ↦ by
      dsimp only [F, K_j]; rw [measureReal_def, Kernel.prod_apply, Kernel.comap_apply,
        Kernel.deterministic_apply, Measure.prod_dirac, Measure.map_apply measurable_prodMk_right
          hS_swap, hrec_eq ω_Q, Measure.map_apply (hm_rec ω_Q) (measurable_prodMk_right hS_swap)]
      rfl]
    exact ENNReal.measurable_toReal.comp (K_j.measurable_coe hS_swap)
  have _ (ω_Q) := isProbabilityMeasure_multiQueryCtLaw E Q (timingRedQueryPair cfg advice h ω_Q)
    (fun i ↦ (meas_redQP cfg i).comp (measurable_prodMk_left (x := (advice, h, ω_Q)))) (fun _ ↦ b)
  have htr : timingProfTraceLaw cfg advice b_fn = π_prof.bind recOut := by
    have hrec := congrArg (Measure.map Prod.snd)
      (profStepLaw_eq_bind_recTimingKernel cfg advice b_fn Q)
    rw [← timingProfTraceLaw, Measure.map_bind (Kernel.measurable _).aemeasurable
      measurable_snd.aemeasurable] at hrec
    exact hrec.trans (Measure.bind_congr_right (Eventually.of_forall fun ω_Q ↦
      (Kernel.map_apply _ measurable_snd ω_Q).symm))
  have hF_eq (p : cfg.TapeD × (Fin Q → cfg.TapeProf)) :
      ENNReal.ofReal (F p) = (recOut p.2) ((fun tr ↦ (tr, p.1)) ⁻¹' S_swap) := by
    dsimp only [F]; rw [measureReal_def, show {ct | D.alg.out (advice, reconstructTimingTr cfg
        advice Q p.2 ct) p.1 = true} = reconstructTimingTr cfg advice Q p.2 ⁻¹'
        ((fun tr ↦ (tr, p.1)) ⁻¹' S_swap) from rfl, ← Measure.map_apply (hm_rec p.2)
        (measurable_prodMk_right hS_swap), ← hrec_eq p.2,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine ⟨hmF, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      hmF.aestronglyMeasurable, lintegral_congr hF_eq, lintegral_prod_symm _
      ((ENNReal.measurable_ofReal.comp hmF).aemeasurable.congr (Eventually.of_forall hF_eq))]
  simp_rw [← Measure.prod_apply_symm hS_swap, Measure.prod_apply hS_swap]
  let S_full := {p : (Advice × TimingTr cfg.SID E.Ct Q) × cfg.TapeD | D.alg.out p.1 p.2 = true}
  have hS_full : MeasurableSet S_full := D.measurable_out (measurableSet_singleton true)
  rw [← Measure.lintegral_bind (Kernel.measurable recOut).aemeasurable
      (measurable_measure_prodMk_left hS_swap).aemeasurable, ← htr, D.evalProb_apply,
    Measure.dirac_prod, measureReal_def, Measure.prod_apply hS_full, MeasureTheory.lintegral_map
      (measurable_measure_prodMk_left hS_full) measurable_prodMk_left]; rfl

private lemma timingProf_hybrid_avg_eq (advice : Advice) (hQ : 0 < Q) (overhead : ℕ) :
    (Q : ℝ) * (indCpaTimingReduction cfg hQ overhead).adv advice = compOQSGAdv cfg.distinguisher
      advice (timingProfTraceLaw cfg advice (fun _ ↦ false)) (timingProfTraceLaw cfg advice
        (fun _ ↦ true)) := by
  let A := indCpaTimingReduction cfg hQ overhead; let D := cfg.distinguisher
  let π_prof : Measure (Fin Q → cfg.TapeProf) := Measure.pi fun _ : Fin Q ↦ cfg.tapeLawProf
  let U := Measure.uniformOfFinset (Finset.univ : Finset (Fin Q)); have _ := isProb_unifQ hQ
  have heval_avg (b : Bool) : A.evalProb advice b = (Q : ℝ)⁻¹ * ∑ h : Fin Q, D.evalProb
      ((Measure.dirac advice).prod (timingProfTraceLaw cfg advice
        (fun i ↦ decide (i < if b then h.1 + 1 else h.1)))) := by
    rw [A.evalProb_def]
    let G : Fin Q × (cfg.TapeD × (Fin Q → cfg.TapeProf)) → ℝ := fun q ↦
      (multiQueryCtLaw E Q (timingRedQueryPair cfg advice q.1 q.2.2) (fun _ ↦ b)).real
        {ct | D.alg.out (advice, reconstructTimingTr cfg advice Q q.2.2 ct) q.2.1 = true}
    have hsing := fun h ↦ timingProf_evalProb_single cfg advice h b
    have hmG : Measurable G := fun s hs ↦ by
      rw [show G ⁻¹' s = ⋃ h : Fin Q, ({h} ×ˢ ((fun p ↦ G (h, p)) ⁻¹' s)) from by
        ext ⟨h, p⟩; simp [G]]
      exact MeasurableSet.iUnion fun h ↦ (measurableSet_singleton h).prod ((hsing h).1 hs)
    have _ (q : Fin Q × (cfg.TapeD × (Fin Q → cfg.TapeProf))) :=
      isProbabilityMeasure_multiQueryCtLaw E Q (timingRedQueryPair cfg advice q.1 q.2.2)
        (fun i ↦ (meas_redQP cfg i).comp (measurable_prodMk_left (x := (advice, q.1, q.2.2))))
        (fun _ ↦ b)
    have hintG := integrable_unit (U.prod (cfg.tapeLawD.prod π_prof)) hmG.aestronglyMeasurable
      fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩
    have hU (h : Fin Q) : U.real {h} = (Q : ℝ)⁻¹ := by
      simp only [U, Measure.real_def, Measure.uniformOfFinset_apply, Finset.card_filter]; simp
    change ∫ q, G q ∂(U.prod (cfg.tapeLawD.prod π_prof)) = _
    rw [integral_prod G hintG, integral_fintype hintG.integral_prod_left]
    simp_rw [hU, smul_eq_mul, ← Finset.mul_sum]
    exact congrArg ((Q : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun h _ ↦ (hsing h).2)
  rw [MultiQueryIndCpaAdversary.adv, compOQSGAdv_def, heval_avg false, heval_avg true, ← mul_sub,
    abs_mul, abs_inv, Nat.abs_cast, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hQ.ne'),
    one_mul]
  let g (k : ℕ) := D.evalProb
    ((Measure.dirac advice).prod (timingProfTraceLaw cfg advice (fun i ↦ decide (i < k))))
  have hsum : (∑ h : Fin Q, g (if false then h.1 + 1 else h.1) -
      ∑ h : Fin Q, g (if true then h.1 + 1 else h.1)) = g 0 - g Q := by
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun k ↦ g k - g (k + 1)) Q,
      Finset.sum_range_sub' g Q]
  rw [hsum]; dsimp only [g]
  rw [timingProfTraceLaw_congr_lt cfg advice (fun i ↦ decide (i < 0)) (fun _ ↦ false)
      (fun i _ ↦ decide_eq_false (Nat.not_lt_zero i)),
    timingProfTraceLaw_congr_lt cfg advice (fun i ↦ decide (i < Q)) (fun _ ↦ true)
      (fun _ hi ↦ decide_eq_true hi)]

private lemma integrable_min_one_div {β : Type*} [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] {f : β → ℝ} (hf : Integrable f ν) (hf_nn : ∀ x, 0 ≤ f x) (c : ℝ)
    (hc : 0 < c) : Integrable (fun x ↦ min 1 (f x / c)) ν :=
  integrable_unit ν ((continuous_const.min (continuous_id.div_const
    c)).measurable.aestronglyMeasurable.comp_aemeasurable hf.aemeasurable)
    fun x ↦ ⟨le_min zero_le_one (div_nonneg (hf_nn x) hc.le), min_le_left 1 _⟩

private lemma compOQSGAdv_timingReal_vs_prof_le (advice : Advice) (b : Bool)
    (g_r : ∀ i, KeyTr cfg.SID E.Ct E.Key i × E.Rand → ℝ)
    (hg_r : ∀ i < Q, ∀ p, Integrable (fun r ↦ g_r i (p, r)) E.randGen)
    (hg_p : ∀ i < Q, Integrable (fun p ↦ ∫ r, g_r i (p, r) ∂E.randGen)
      (seqTrajLaw (E.keyGen.map fun K ↦ (K, Fin.elim0)) (timingRealStepKernel cfg advice b) i))
    (hbd : ∀ i < Q, ∀ K tr r, probTvDist (realTimingSampleKernel cfg advice b i ((K, tr), r))
      (profTimingKernel cfg advice i tr) ≤ g_r i ((K, tr), r)) :
    compOQSGAdv cfg.distinguisher advice (timingRealTraceLaw cfg advice b)
      (timingProfTraceLaw cfg advice (fun _ ↦ b)) ≤ ∑ i ∈ Finset.range Q,
        ∫ p, (∫ r, g_r i (p, r) ∂E.randGen) ∂(seqTrajLaw (E.keyGen.map fun K ↦ (K, Fin.elim0))
          (timingRealStepKernel cfg advice b) i) := by
  let init := E.keyGen.map fun K : E.Key ↦ (K, (Fin.elim0 : TimingTr cfg.SID E.Ct 0))
  have _ := isProb_initPair E.keyGen (Fin.elim0 : TimingTr cfg.SID E.Ct 0)
  refine (compOQSGAdv_le_probTvDist _ _ _ _).trans ((probTvDist_map_le measurable_snd _ _).trans ?_)
  simpa using probTvDist_seqTrajLaw_le_integral init init (timingRealStepKernel cfg advice b)
    (timingProfStepKernel cfg advice (fun _ ↦ b)) Q (η := 0) (by simp)
    (fun i p ↦ ∫ r, g_r i (p, r) ∂E.randGen) (fun i hi ⟨K, tr⟩ ↦ by
      simpa [timingRealStepKernel, timingProfStepKernel] using
        probTvDist_timingStepWithKernel_le cfg advice (fun _ ↦ b) i
          (realTimingSampleKernel cfg advice b i)
          ((profTimingKernel cfg advice i).comap (fun p ↦ p.1.2) measurable_fst.snd) K tr
          (fun r ↦ g_r i ((K, tr), r)) (hg_r i hi (K, tr)) fun r ↦ by
            rw [Kernel.comap_apply]; exact hbd i hi K tr r) hg_p

/-- **IND-CPA encryption with adaptive timing leakage**: multi-query hybrid bound, linear PL
residual floor specialization, and almost-sure vanishing boundary limit. -/
theorem ind_cpa_with_adaptive_timing (cfg : AdaptiveTimingCpaSetup.{u, v, r} E Advice Q)
    (advice : Advice) (overhead : ℕ) {Ω : Type*} {m0 : MeasurableSpace Ω} (prob : Measure Ω)
    [IsProbabilityMeasure prob] (ℱ : Filtration ℕ m0) (Adv_time : ℕ → ℝ) (Z_proc : ℕ → Ω → ℝ)
    (ρ : ℕ → ℝ → ℝ) (η Δ_prof : ℕ → ℝ) (hbnd : HasBoundaryAdvantageBound prob Adv_time Z_proc ρ η)
    (g_time : ∀ i, (E.Key × (Fin i → cfg.SID × E.Ct × ℝ)) × E.Rand → ℝ)
    (hg_r : ∀ i < Q, ∀ p, Integrable (fun r ↦ g_time i (p, r)) E.randGen)
    (hg_p : ∀ i < Q, Integrable (fun p ↦ ∫ r, g_time i (p, r) ∂E.randGen) (seqTrajLaw
      (E.keyGen.map fun K ↦ (K, Fin.elim0)) (timingRealStepKernel cfg advice true) i))
    (htv_real : ∀ i < Q, ∀ K tr r,
      probTvDist (realTimingSampleKernel cfg advice true i ((K, tr), r))
        (realTimingSampleKernel cfg advice false i ((K, tr), r)) ≤ g_time i ((K, tr), r))
    (hprof_zero : ∀ i < Q, ∀ K tr r, probTvDist (realTimingSampleKernel cfg advice false i
      ((K, tr), r)) (profTimingKernel cfg advice i tr) ≤ Δ_prof i)
    (hadv_time : ∀ i < Q, ∫ p, (∫ r, g_time i (p, r) ∂E.randGen) ∂(seqTrajLaw
      (E.keyGen.map fun K ↦ (K, Fin.elim0)) (timingRealStepKernel cfg advice true) i) ≤
      Adv_time i)
    (hZ_nonneg : ∀ k ω, 0 ≤ Z_proc k ω) (hZ_int : ∀ k, Integrable (Z_proc k) prob)
    (φ : ℝ → ℝ) (a_seq : ℕ → ℝ) (χ : ℕ → Ω → ℝ)
    (hdiss : ∀ k,
      prob[Z_proc (k + 1) | ℱ k] ≤ᵐ[prob] fun ω ↦ Z_proc k ω - a_seq k * φ (Z_proc k ω) + χ k ω) :
    (compOQSGAdv cfg.distinguisher advice (timingRealTraceLaw cfg advice false)
        (timingRealTraceLaw cfg advice true) ≤ (Q : ℝ) * multiQueryIndCpaAdv.{u, v, r} E Advice
        (cfg.distinguisher.circuitSize + overhead) Q +
        ∑ i ∈ Finset.range Q, (ρ i (∫ ω, Z_proc i ω ∂prob) + Δ_prof i + η i) +
        ∑ i ∈ Finset.range Q, Δ_prof i) ∧
    (∀ (a μ χ_bar : ℝ), 0 < a → 0 < μ → (∀ k, a ≤ a_seq k) → (∀ r ≥ 0, μ * r ≤ φ r) →
      (∀ k ω, χ k ω ≤ χ_bar) → a * μ ≤ 1 → compOQSGAdv cfg.distinguisher advice
        (timingRealTraceLaw cfg advice false) (timingRealTraceLaw cfg advice true) ≤
        (Q : ℝ) * multiQueryIndCpaAdv.{u, v, r} E Advice
          (cfg.distinguisher.circuitSize + overhead) Q +
          ∑ i ∈ Finset.range Q, (ρ i ((1 - a * μ) ^ i * (∫ ω, Z_proc 0 ω ∂prob) +
            χ_bar / (a * μ)) + Δ_prof i + η i) + ∑ i ∈ Finset.range Q, Δ_prof i) ∧
    (StronglyAdapted ℱ Z_proc → IsPositiveDefiniteRate φ → StronglyAdapted ℱ χ →
      (∀ k, 0 ≤ᵐ[prob] χ k) → (∀ k, Integrable (χ k) prob) →
      Summable (fun k ↦ ∫ ω, χ k ω ∂prob) → (∀ k, 0 ≤ a_seq k) → ¬ Summable a_seq →
      ∀ᵐ ω ∂prob, Tendsto (fun i ↦ Z_proc i ω) atTop (𝓝 0)) := by
  have _ := isProb_initPair E.keyGen (Fin.elim0 : TimingTr cfg.SID E.Ct 0)
  have hhop0 : compOQSGAdv cfg.distinguisher advice (timingHybridLaw cfg advice 0)
      (timingHybridLaw cfg advice 1) ≤ ∑ i ∈ Finset.range Q, Δ_prof i := by
    rw [timingHybridLaw_zero, timingHybridLaw_succ_le cfg advice (Nat.zero_le Q),
      timingProfTraceLaw_congr_lt cfg advice _ (fun _ ↦ false) (fun _ _ ↦ by simp)]
    simpa using compOQSGAdv_timingReal_vs_prof_le cfg advice false (fun i _ ↦ Δ_prof i)
      (fun _ _ _ ↦ integrable_const _) (fun _ _ ↦ integrable_const _) hprof_zero
  have hhop1 : compOQSGAdv cfg.distinguisher advice (timingHybridLaw cfg advice 1)
      (timingHybridLaw cfg advice (Q + 1)) ≤ (Q : ℝ) * multiQueryIndCpaAdv.{u, v, r} E Advice
        (cfg.distinguisher.circuitSize + overhead) Q := by
    rw [timingHybridLaw_succ_le cfg advice (Nat.zero_le Q), timingHybridLaw_succ_le cfg advice
      le_rfl, timingProfTraceLaw_congr_lt cfg advice _ (fun _ ↦ false) (fun _ _ ↦ by simp),
      timingProfTraceLaw_congr_lt cfg advice _ (fun _ ↦ true) (fun _ hi ↦ decide_eq_true hi)]
    by_cases hQ : 0 < Q
    · rw [← timingProf_hybrid_avg_eq cfg advice hQ overhead]
      exact mul_le_mul_of_nonneg_left ((indCpaTimingReduction cfg hQ
        overhead).adv_le_multiQueryIndCpaAdv advice le_rfl le_rfl) (Nat.cast_nonneg Q)
    · obtain rfl : Q = 0 := Nat.eq_zero_of_not_pos hQ
      simp [show timingProfTraceLaw cfg advice (fun _ ↦ false) = timingProfTraceLaw cfg advice
        (fun _ ↦ true) from by dsimp [timingProfTraceLaw]; rw [seqTrajLaw_zero, seqTrajLaw_zero]]
  have hhop2 : compOQSGAdv cfg.distinguisher advice (timingHybridLaw cfg advice (Q + 1))
      (timingHybridLaw cfg advice (Q + 2)) ≤
      ∑ i ∈ Finset.range Q, (ρ i (∫ ω, Z_proc i ω ∂prob) + Δ_prof i + η i) := by
    rw [timingHybridLaw_succ_le cfg advice le_rfl, timingHybridLaw_terminal,
      timingProfTraceLaw_congr_lt cfg advice _ (fun _ ↦ true) (fun _ hi ↦ decide_eq_true hi),
      compOQSGAdv_comm]
    refine (compOQSGAdv_timingReal_vs_prof_le cfg advice true (fun i q ↦ g_time i q + Δ_prof i)
      (fun i hi p ↦ (hg_r i hi p).add (integrable_const _)) (fun i hi ↦ by
        simp_rw [integral_add (hg_r i hi _) (integrable_const _)]
        exact (hg_p i hi).add (integrable_const _)) (fun i hi K tr r ↦ (probTvDist_triangle _
        (realTimingSampleKernel cfg advice false i ((K, tr), r)) _).trans
        (add_le_add (htv_real i hi K tr r) (hprof_zero i hi K tr r)))).trans
      (Finset.sum_le_sum fun i hi ↦ ?_)
    have hi' := Finset.mem_range.mp hi
    simp_rw [integral_add (hg_r i hi' _) (integrable_const _), integral_const, probReal_univ,
      one_smul]
    rw [integral_add (hg_p i hi') (integrable_const _), integral_const, probReal_univ, one_smul]
    linarith [(hasBoundaryAdvantageBound_iff.mp hbnd).2 i, hadv_time i hi']
  have hmain : compOQSGAdv cfg.distinguisher advice (timingRealTraceLaw cfg advice false)
      (timingRealTraceLaw cfg advice true) ≤ ∑ i ∈ Finset.range Q, Δ_prof i +
        ((Q : ℝ) * multiQueryIndCpaAdv.{u, v, r} E Advice
          (cfg.distinguisher.circuitSize + overhead) Q +
        ∑ i ∈ Finset.range Q, (ρ i (∫ ω, Z_proc i ω ∂prob) + Δ_prof i + η i)) := by
    rw [← timingHybridLaw_zero cfg advice, ← timingHybridLaw_terminal cfg advice]
    exact (compOQSGAdv_triangle cfg.distinguisher advice _ (timingHybridLaw cfg advice 1) _).trans
      (add_le_add hhop0 ((compOQSGAdv_triangle cfg.distinguisher advice _
        (timingHybridLaw cfg advice (Q + 1)) _).trans (add_le_add hhop1 hhop2)))
  refine ⟨by linarith, fun a μ χ_bar ha hμ ha_le hpl hχ_le hno ↦ ?_,
    fun hZ_adp hφ hχ_adp hχ_nonneg hχ_int hχ_sum ha_nonneg ha_div ↦
      persistent_drift_forces_decay_zero prob ℱ Z_proc hZ_adp hZ_int
        (fun k ↦ Eventually.of_forall (hZ_nonneg k)) φ hφ a_seq ha_nonneg ha_div χ hχ_adp
        hχ_nonneg (MeasureTheory.ae_summable_of_nonneg_of_summable_integral hχ_int hχ_nonneg hχ_sum)
        hdiss⟩
  have hsum_lin := Finset.sum_le_sum fun i (_ : i ∈ Finset.range Q) ↦
    show ρ i (∫ ω, Z_proc i ω ∂prob) + Δ_prof i + η i ≤ ρ i ((1 - a * μ) ^ i *
        (∫ ω, Z_proc 0 ω ∂prob) + χ_bar / (a * μ)) + Δ_prof i + η i from by
      have hZ_i := iss_leakage_floor_finite_horizon_repaired prob ℱ Z_proc hZ_nonneg hZ_int φ
        a_seq (fun _ ↦ χ_bar) a μ χ_bar ha hμ ha_le hpl (fun _ ↦ le_rfl) hno
        (fun k ↦ by filter_upwards [hdiss k] with ω hω; linarith [hχ_le k ω]) i
      linarith [(hasBoundaryAdvantageBound_iff.mp hbnd).1 i hZ_i]
  linarith

private lemma probTvDist_bind_gaussian_le {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    [IsProbabilityMeasure μ] (f₀ f₁ : Θ → ℝ) (hf₀ : Measurable f₀) (hf₁ : Measurable f₁)
    (σ σ_min : ℝ) (hσ_min : 0 < σ_min) (hσ : σ_min ≤ σ) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    probTvDist (μ.bind fun θ ↦ (gaussianReal 0 v).map (fun n ↦ f₀ θ + n))
      (μ.bind fun θ ↦ (gaussianReal 0 v).map (fun n ↦ f₁ θ + n)) ≤
      ∫ θ, min 1 (|f₀ θ - f₁ θ| / (2 * σ_min)) ∂μ := by
  intro v; let K (f : Θ → ℝ) (hf : Measurable f) : Kernel Θ ℝ :=
    (Kernel.deterministic f hf ×ₖ Kernel.const Θ (gaussianReal 0 v)).map fun p ↦ p.1 + p.2
  have _ (f hf) : IsMarkovKernel (K f hf) := Kernel.IsMarkovKernel.map _ (by fun_prop)
  have hK (f hf θ) : K f hf θ = (gaussianReal 0 v).map (fun n ↦ f θ + n) := by
    dsimp only [K]; rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
      Kernel.deterministic_apply, Kernel.const_apply, Measure.dirac_prod,
      Measure.map_map (by fun_prop) measurable_prodMk_left]; rfl
  rw [Measure.bind_congr_right (Eventually.of_forall fun θ ↦ (hK f₀ hf₀ θ).symm),
    Measure.bind_congr_right (Eventually.of_forall fun θ ↦ (hK f₁ hf₁ θ).symm)]
  refine probTvDist_bind_right_le_integral μ (K f₀ hf₀) (K f₁ hf₁) (integrable_unit μ
    ((continuous_const.min (continuous_abs.div_const (2 * σ_min))).measurable.comp
      (hf₀.sub hf₁)).aestronglyMeasurable fun _ ↦ ⟨le_min zero_le_one (div_nonneg
        (abs_nonneg _) (by positivity)), min_le_left 1 _⟩) fun θ ↦ ?_
  rw [hK, hK, gaussianReal_map_const_add, gaussianReal_map_const_add, zero_add, zero_add]
  exact (probTvDist_gaussianReal_le (lt_of_lt_of_le hσ_min hσ)).trans (min_le_min_left 1
    (div_le_div_of_nonneg_left (abs_nonneg _) (by linarith : 0 < 2 * σ_min) (by linarith)))

/-- Gaussian timing specialization of `ind_cpa_with_adaptive_timing`: derives `timingRho`
from `probTvDist_gaussianReal_le` and `integral_min_one_div_le`. -/
theorem ind_cpa_with_adaptive_timing_gaussian (cfg : AdaptiveTimingCpaSetup.{u, v, r} E Advice Q)
    (advice : Advice) (overhead : ℕ) (σ : cfg.Site → ℝ) (σ_min : ℝ) (hσ_min : 0 < σ_min)
    (hσ : ∀ j, σ_min ≤ σ j) (hnoise : ∀ i j K r m θ, cfg.noiseKernel i (j, K, r, m, θ) =
      gaussianReal 0 ⟨(σ j) ^ 2, sq_nonneg (σ j)⟩) (Δ_prof : ℕ → ℝ)
    (hprof_zero : ∀ i < Q, ∀ K tr r, probTvDist (realTimingSampleKernel cfg advice false i
      ((K, tr), r)) (profTimingKernel cfg advice i tr) ≤ Δ_prof i)
    {Ω : Type*} {m0 : MeasurableSpace Ω} (prob : Measure Ω) [IsProbabilityMeasure prob]
    (ℱ : Filtration ℕ m0) (Z_proc : ℕ → Ω → ℝ)
    (hτ_int : ∀ i < Q, ∀ K tr r, Integrable (fun θ ↦ timingTauGap cfg advice i ((K, tr), r) θ)
      (cfg.thetaKernel i (K, tr)))
    (hτ_int_r : ∀ i < Q, ∀ p, Integrable (fun r ↦ ∫ θ, timingTauGap cfg advice i (p, r) θ
      ∂(cfg.thetaKernel i p)) E.randGen)
    (hτ_int_p : ∀ i < Q, Integrable (fun p ↦ ∫ r, ∫ θ, timingTauGap cfg advice i (p, r) θ
      ∂(cfg.thetaKernel i p) ∂E.randGen) (seqTrajLaw (E.keyGen.map fun K ↦ (K, Fin.elim0))
      (timingRealStepKernel cfg advice true) i))
    (hZ_dom : ∀ i < Q, ∫ p, ∫ r, ∫ θ, timingTauGap cfg advice i (p, r) θ ∂(cfg.thetaKernel i p)
      ∂E.randGen ∂(seqTrajLaw (E.keyGen.map fun K ↦ (K, Fin.elim0))
        (timingRealStepKernel cfg advice true) i) ≤ ∫ ω, Z_proc i ω ∂prob)
    (hZ_nonneg : ∀ k ω, 0 ≤ Z_proc k ω) (hZ_int : ∀ k, Integrable (Z_proc k) prob)
    (φ : ℝ → ℝ) (a_seq : ℕ → ℝ) (χ : ℕ → Ω → ℝ)
    (hdiss : ∀ k,
      prob[Z_proc (k + 1) | ℱ k] ≤ᵐ[prob] fun ω ↦ Z_proc k ω - a_seq k * φ (Z_proc k ω) + χ k ω) :
    (compOQSGAdv cfg.distinguisher advice (timingRealTraceLaw cfg advice false)
        (timingRealTraceLaw cfg advice true) ≤ (Q : ℝ) * multiQueryIndCpaAdv.{u, v, r} E Advice
        (cfg.distinguisher.circuitSize + overhead) Q +
        ∑ i ∈ Finset.range Q, timingRho σ_min Δ_prof i (∫ ω, Z_proc i ω ∂prob) +
        ∑ i ∈ Finset.range Q, Δ_prof i) ∧
    (∀ (a μ χ_bar : ℝ), 0 < a → 0 < μ → (∀ k, a ≤ a_seq k) → (∀ r ≥ 0, μ * r ≤ φ r) →
      (∀ k ω, χ k ω ≤ χ_bar) → a * μ ≤ 1 → compOQSGAdv cfg.distinguisher advice
        (timingRealTraceLaw cfg advice false) (timingRealTraceLaw cfg advice true) ≤
        (Q : ℝ) * multiQueryIndCpaAdv.{u, v, r} E Advice
          (cfg.distinguisher.circuitSize + overhead) Q + ∑ i ∈ Finset.range Q,
          timingRho σ_min Δ_prof i
            ((1 - a * μ) ^ i * (∫ ω, Z_proc 0 ω ∂prob) + χ_bar / (a * μ)) +
          ∑ i ∈ Finset.range Q, Δ_prof i) ∧
    (StronglyAdapted ℱ Z_proc → IsPositiveDefiniteRate φ → StronglyAdapted ℱ χ →
      (∀ k, 0 ≤ᵐ[prob] χ k) → (∀ k, Integrable (χ k) prob) →
      Summable (fun k ↦ ∫ ω, χ k ω ∂prob) → (∀ k, 0 ≤ a_seq k) → ¬ Summable a_seq →
      ∀ᵐ ω ∂prob, Tendsto (fun i ↦ Z_proc i ω) atTop (𝓝 0)) := by
  let g_time : ∀ i, (KeyTr cfg.SID E.Ct E.Key i × E.Rand) → ℝ :=
    fun i p ↦ ∫ θ, min 1 (timingTauGap cfg advice i p θ / (2 * σ_min)) ∂(cfg.thetaKernel i p.1)
  have hg_01 (i) (q : (KeyTr cfg.SID E.Ct E.Key i × E.Rand) × cfg.Theta) :
      0 ≤ min 1 (timingTauGap cfg advice i q.1 q.2 / (2 * σ_min)) ∧
        min 1 (timingTauGap cfg advice i q.1 q.2 / (2 * σ_min)) ≤ 1 :=
    ⟨le_min zero_le_one (div_nonneg (abs_nonneg _) (by positivity)), min_le_left 1 _⟩
  have hm_g (i) : Measurable (g_time i) := (meas_int_unit_ker
    ((cfg.thetaKernel i).comap Prod.fst measurable_fst)
    (measurable_const.min ((meas_timingTauGap cfg advice i).div_const _))
    (hg_01 i) (0 : Measure _)).1
  have hg_01_p (i p) : 0 ≤ g_time i p ∧ g_time i p ≤ 1 :=
    ⟨integral_nonneg fun θ ↦ (hg_01 i (p, θ)).1, (integral_mono_of_nonneg (Eventually.of_forall
      fun θ ↦ (hg_01 i (p, θ)).1) (integrable_const 1) (Eventually.of_forall fun θ ↦
      (hg_01 i (p, θ)).2)).trans_eq (by simp)⟩
  have hg_r (i) (_ : i < Q) (p) : Integrable (fun r ↦ g_time i (p, r)) E.randGen :=
    integrable_unit E.randGen ((hm_g i).comp measurable_prodMk_left).aestronglyMeasurable
      fun r ↦ hg_01_p i (p, r)
  have hg_p (i) (_ : i < Q) : Integrable (fun p ↦ ∫ r, g_time i (p, r) ∂E.randGen)
      (seqTrajLaw (E.keyGen.map fun K ↦ (K, Fin.elim0)) (timingRealStepKernel cfg advice true) i) :=
    (meas_int_unit_ker (Kernel.const _ E.randGen) (hm_g i) (hg_01_p i) _).2
  have htv_real (i) (_ : i < Q) (K tr r) :
      probTvDist (realTimingSampleKernel cfg advice true i ((K, tr), r))
        (realTimingSampleKernel cfg advice false i ((K, tr), r)) ≤ g_time i ((K, tr), r) := by
    let j := cfg.schedSite i advice tr; let trip := cfg.queryTriple i advice tr
    have hτθ (b : Bool) : Measurable (fun θ ↦ cfg.tau j K r (if b then trip.2.1 else trip.1) θ) :=
      cfg.measurable_tau.comp (measurable_const.prodMk (measurable_const.prodMk
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
    rw [realTimingSampleKernel_apply, realTimingSampleKernel_apply]; simp_rw [hnoise]
    simpa [g_time, timingTauGap, j, trip] using probTvDist_bind_gaussian_le
      (cfg.thetaKernel i (K, tr)) _ _ (hτθ true) (hτθ false) (σ j) σ_min hσ_min (hσ j)
  let ρ_raw : ℕ → ℝ → ℝ := fun _ z ↦ min 1 (z / (2 * σ_min))
  have hadv_time (i) (hi : i < Q) : ∫ p, (∫ r, g_time i (p, r) ∂E.randGen) ∂(seqTrajLaw
      (E.keyGen.map fun K ↦ (K, Fin.elim0)) (timingRealStepKernel cfg advice true) i) ≤
      ρ_raw i (∫ ω, Z_proc i ω ∂prob) := by
    let μ_i := seqTrajLaw (E.keyGen.map fun K ↦ (K, Fin.elim0))
      (timingRealStepKernel cfg advice true) i
    have _ := isProb_initPair E.keyGen (Fin.elim0 : Fin 0 → cfg.SID × E.Ct × ℝ)
    refine (integral_mono (hg_p i hi) (integrable_min_one_div μ_i (hτ_int_p i hi) (fun _ ↦
      integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) _ (by positivity)) fun p ↦
      (integral_mono (hg_r i hi p) (integrable_min_one_div E.randGen (hτ_int_r i hi p) (fun _ ↦
        integral_nonneg fun _ ↦ abs_nonneg _) _ (by positivity)) fun r ↦
        integral_min_one_div_le (cfg.thetaKernel i p) (hτ_int i hi p.1 p.2 r) _).trans
        (integral_min_one_div_le E.randGen (hτ_int_r i hi p) _)).trans
      ((integral_min_one_div_le μ_i (hτ_int_p i hi) _).trans
        (min_le_min_left 1 (div_le_div_of_nonneg_right (hZ_dom i hi) (by positivity))))
  simpa only [ρ_raw, timingRho, add_zero] using ind_cpa_with_adaptive_timing cfg advice overhead
    prob ℱ (fun i ↦ ρ_raw i (∫ ω, Z_proc i ω ∂prob)) Z_proc ρ_raw (fun _ ↦ 0) Δ_prof
    (hasBoundaryAdvantageBound_iff.2 ⟨fun _ _ _ hxy ↦ min_le_min_left 1
      (div_le_div_of_nonneg_right hxy (by positivity)), fun _ ↦ by simp⟩)
    g_time hg_r hg_p htv_real hprof_zero hadv_time hZ_nonneg hZ_int φ a_seq χ hdiss

/-- Unconditional non-degenerate witness instantiating `ind_cpa_with_adaptive_timing` on a
nontrivial 1-query (`Q = 1`) one-time-pad scheme over `Bool`, yielding all three conclusions
simultaneously with zero timing defect. -/
theorem ind_cpa_with_adaptive_timing_nondegenerate_witness :
    ∃ (E : IndCpaScheme.{0, 0}) (cfg : AdaptiveTimingCpaSetup.{0, 0, 0, 0, 0, 0} E Bool 1),
      Nontrivial E.Key ∧ Nontrivial E.Msg ∧ Nontrivial E.Ct ∧ Nontrivial cfg.Theta ∧
      (compOQSGAdv cfg.distinguisher false (timingRealTraceLaw cfg false false)
          (timingRealTraceLaw cfg false true) ≤
        multiQueryIndCpaAdv.{0, 0, 0} E Bool cfg.distinguisher.circuitSize 1) ∧
      (∀ (a μ χ_bar : ℝ), 0 < a → 0 < μ → a ≤ 1 → μ ≤ 1 → 0 ≤ χ_bar → a * μ ≤ 1 →
        compOQSGAdv cfg.distinguisher false (timingRealTraceLaw cfg false false)
          (timingRealTraceLaw cfg false true) ≤
        multiQueryIndCpaAdv.{0, 0, 0} E Bool cfg.distinguisher.circuitSize 1 +
          max 0 (χ_bar / (a * μ))) ∧
      (∀ᵐ _ω ∂(Measure.dirac false), Tendsto (fun _i : ℕ ↦ (0 : ℝ)) atTop (𝓝 0)) := by
  let E : IndCpaScheme.{0, 0} :=
    { Key := Bool, Msg := Bool, Rand := Unit, Ct := Bool
      keyGen := Measure.uniformOfFinset (Finset.univ : Finset Bool)
      instProbKey := ⟨by rw [Measure.uniformOfFinset_apply]; simp [ENNReal.div_self]⟩
      randGen := Measure.dirac ()
      enc := fun k _ m ↦ xor k m, measurable_enc := Measurable.of_discrete }
  let cfg : AdaptiveTimingCpaSetup.{0, 0, 0} E Bool 1 :=
    { SID := Bool, Theta := Bool, Site := Bool
      TapeD := Bool, tapeLawD := Measure.dirac false
      TapeProf := Bool, tapeLawProf := Measure.dirac false
      distinguisher := { alg := { out := fun _ _ ↦ false, time := fun _ _ ↦ 0 }
                         circuitSize := 0, measurable_out := measurable_const }
      queryTriple := fun _ _ _ ↦ (false, true, false)
      measurable_queryTriple := fun _ ↦ measurable_const
      schedSite := fun _ _ _ ↦ false, measurable_schedSite := fun _ ↦ measurable_const
      thetaKernel := fun _ ↦ Kernel.const _ (Measure.dirac false)
      tau := fun _ _ _ _ _ ↦ 0, measurable_tau := measurable_const
      noiseKernel := fun _ ↦ Kernel.const _ (Measure.dirac 0)
      profTimingOut := fun _ _ _ _ _ ↦ 0, measurable_profTimingOut := fun _ ↦ measurable_const }
  have hreal (b : Bool) (i : ℕ) (K : E.Key) (tr : Fin i → cfg.SID × E.Ct × ℝ) (r : E.Rand) :
      realTimingSampleKernel cfg false b i ((K, tr), r) = Measure.dirac 0 := by
    rw [realTimingSampleKernel_apply]; simp [cfg]
  have hprof (i : ℕ) (tr : Fin i → cfg.SID × E.Ct × ℝ) :
      profTimingKernel cfg false i tr = Measure.dirac 0 := by
    rw [profTimingKernel_apply]; simp [cfg, Measure.map_dirac' measurable_const]
  have hres := ind_cpa_with_adaptive_timing cfg false 0 (Measure.dirac false)
    (⊤ : Filtration ℕ (inferInstance : MeasurableSpace Bool)) (fun _ ↦ 0) (fun _ _ ↦ 0)
    (fun _ r ↦ max 0 r) (fun _ ↦ 0) (fun _ ↦ 0)
    (hasBoundaryAdvantageBound_iff.2 ⟨fun _ _ _ h ↦ max_le_max_left 0 h, fun _ ↦ by simp⟩)
    (fun _ _ ↦ 0) (fun _ _ _ ↦ integrable_zero _ _ _)
    (fun _ _ ↦ by simp only [integral_zero]; exact integrable_zero _ _ _)
    (fun i _ K tr r ↦ by rw [hreal true, hreal false, probTvDist_self])
    (fun i _ K tr r ↦ by rw [hreal false, hprof, probTvDist_self])
    (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) (fun _ ↦ integrable_zero _ _ _)
    id (fun _ ↦ 1) (fun _ _ ↦ 0)
    (fun _ ↦ by
      rw [show (fun _ : Bool ↦ (0 : ℝ)) = 0 from rfl, condExp_zero]
      exact Eventually.of_forall fun _ ↦ by simp)
  refine ⟨E, cfg, inferInstance, inferInstance, inferInstance, inferInstance,
    by simpa using hres.1, fun a μ χ_bar ha hμ ha1 hμ1 hχ hno ↦ ?_,
    hres.2.2 (fun _ ↦ stronglyMeasurable_const)
      (isPositiveDefiniteRate_iff.2 ⟨continuous_id, rfl, fun _ hr ↦ hr⟩)
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
      (fun _ ↦ integrable_zero _ _ _) (by simp) (fun _ ↦ zero_le_one)
      (fun h ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_zero))⟩
  simpa using hres.2.1 a μ χ_bar ha hμ (fun _ ↦ ha1)
    (fun r hr ↦ mul_le_of_le_one_left hr hμ1) (fun _ _ ↦ hχ) hno

end AdaptiveTimingLaws
end AdaptiveTimingINDCPA

end Papers.arxiv_2607_03610
