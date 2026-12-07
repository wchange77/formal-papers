module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosa M. Fernández-Alcalá, José D.
   Jiménez-López, Nicolas Le Bihan, Clive Cheong Took, "An Optimal Linear Fusion Estimation
   Algorithm of Reduced Dimension for T-Proper Systems with Multiple Packet Dropouts",
   arXiv:2410.14378 (v1), https://arxiv.org/abs/2410.14378, DOI:
   https://doi.org/10.3390/s23084047. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14378.Invertibility
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Probability.Independence.Integration

/-!
# Canonical Multi-Sensor Probability Realizations

This module constructs genuine infinite-product probability-space realizations of
`TessarinePacketDropoutModel` via `MeasureTheory.Measure.infinitePi` of Rademacher and Bernoulli
measures, together with closed-form covariance and `𝕋_1`/`𝕋_2`-properness criteria matching the
real covariance structure (`\eqref{Q in the example}`, `\eqref{P0 in the example}`) of Section 5 of
`arXiv:2410.14378v1`.

## Main declarations

- `Papers.«arxiv-2410.14378».canonicalMeasure`, `Papers.«arxiv-2410.14378».CanonicalSensorSpec`:
  canonical infinite-product probability measure and multi-sensor model builder with independent
  sensor noises `v^{(r)}(t)`, correlated state noise `u(t) = u₀(t) + ∑_r α_r v^{(r)}(t)`, and
  independent Bernoulli packet-dropout processes `γ^{(r)}(t)`.
- `Papers.«arxiv-2410.14378».CanonicalSensorSpec.toModel`: constructs a fully verified
  `TessarinePacketDropoutModel` satisfying all measurability, `L²`, zero-mean, white-noise,
  cross-sensor uncorrelatedness, Bernoulli law, and mutual independence axioms.
- `Papers.«arxiv-2410.14378».CanonicalSensorSpec.proper_T1_of_eq` and
  `Papers.«arxiv-2410.14378».CanonicalSensorSpec.proper_T2_of_sq_sub_eq`: exact parameter criteria
  ensuring `𝕋_1`-properness and `𝕋_2`-properness of `(x0, u, v^{(r)})`.
- `Papers.«arxiv-2410.14378».CanonicalSensorSpec.matVecR_eq_diagonal_of_isotropic` and
  `Papers.«arxiv-2410.14378».CanonicalSensorSpec.matVecS_apply`: closed-form augmented noise
  covariance and cross-covariance formulas.

## Source correspondence

Source: `template.tex` (`arXiv:2410.14378v1`), Section 5
(`template.tex:809-1047`): `\eqref{Q in the example}` (`template.tex:831-836`, `mixTessarine`,
`realCorr_u0Vec`) and `\eqref{P0 in the example}` (`template.tex:852-857`, `realCorr_x0Vec`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker unitInterval ComplexOrder

namespace Papers.arxiv_2410_14378

section CanonicalRealization

/-- Index type for the canonical infinite-product probability space:
- `Sum.inl (μ, i)`: initial state `x(0)` Rademacher coordinates;
- `Sum.inr (Sum.inl (t, μ, i))`: private state-noise `u₀(t)` Rademacher coordinates;
- `Sum.inr (Sum.inr (Sum.inl (r, t, μ, i)))`: sensor-noise `v^{(r)}(t)` Rademacher coordinates;
- `Sum.inr (Sum.inr (Sum.inr (r, t, μ, i)))`: Bernoulli packet-dropout `γ^{(r)}(t)` coordinates. -/
abbrev CoinIdx (R ι : Type*) : Type _ :=
  (Fin 4 × ι) ⊕ (ℕ × Fin 4 × ι) ⊕ (R × ℕ × Fin 4 × ι) ⊕ (R × ℕ × Fin 4 × ι)

/-- Fair Rademacher probability measure `(1/2) δ_1 + (1/2) δ_{-1}` on `ℝ`. -/
noncomputable def rademacherMeasure : Measure ℝ :=
  bernoulliMeasure (1 : ℝ) (-1 : ℝ) ⟨(2 : ℝ)⁻¹, by constructor <;> norm_num⟩

instance instIsProbRademacherMeasure : IsProbabilityMeasure rademacherMeasure := by
  unfold rademacherMeasure; infer_instance

private lemma integral_rademacher_id : ∫ z, z ∂rademacherMeasure = 0 := by
  rw [rademacherMeasure, integral_bernoulliMeasure]
  norm_num

private lemma integral_rademacher_sq : ∫ z, z * z ∂rademacherMeasure = 1 := by
  rw [rademacherMeasure, integral_bernoulliMeasure]
  norm_num

/-- Coordinate marginal measures on `CoinIdx R ι`. -/
noncomputable def canonicalCoordMeasure {R ι : Type*}
    (prob : R → ℕ → Fin 4 → ι → I) : CoinIdx R ι → Measure ℝ
  | Sum.inl _ => rademacherMeasure
  | Sum.inr (Sum.inl _) => rademacherMeasure
  | Sum.inr (Sum.inr (Sum.inl _)) => rademacherMeasure
  | Sum.inr (Sum.inr (Sum.inr q)) => bernoulliMeasure (1 : ℝ) 0 (prob q.1 q.2.1 q.2.2.1 q.2.2.2)

instance instIsProbCanonicalCoordMeasure {R ι : Type*}
    (prob : R → ℕ → Fin 4 → ι → I) (idx : CoinIdx R ι) :
    IsProbabilityMeasure (canonicalCoordMeasure prob idx) := by
  rcases idx with _ | _ | _ | _ <;> (unfold canonicalCoordMeasure; infer_instance)

/-- Canonical infinite-product probability measure `∏_{idx} canonicalCoordMeasure prob idx`. -/
noncomputable def canonicalMeasure {R ι : Type*} (prob : R → ℕ → Fin 4 → ι → I) :
    Measure (CoinIdx R ι → ℝ) :=
  Measure.infinitePi (canonicalCoordMeasure prob)

instance instIsProbCanonicalMeasure {R ι : Type*} (prob : R → ℕ → Fin 4 → ι → I) :
    IsProbabilityMeasure (canonicalMeasure prob) := by
  unfold canonicalMeasure; infer_instance

private lemma hasLaw_canonical_eval {R ι : Type*} (prob : R → ℕ → Fin 4 → ι → I)
    (idx : CoinIdx R ι) :
    HasLaw (fun ω : CoinIdx R ι → ℝ ↦ ω idx)
      (canonicalCoordMeasure prob idx) (canonicalMeasure prob) where
  aemeasurable := (measurable_pi_apply idx).aemeasurable
  map_eq := Measure.infinitePi_map_eval (canonicalCoordMeasure prob) idx

private lemma iIndepFun_canonical {R ι : Type*} (prob : R → ℕ → Fin 4 → ι → I) :
    iIndepFun (fun (idx : CoinIdx R ι) (ω : CoinIdx R ι → ℝ) ↦ ω idx)
      (canonicalMeasure prob) :=
  iIndepFun_infinitePi fun _ ↦ measurable_id

private lemma memLp_rademacher_eval {R ι : Type*} (prob : R → ℕ → Fin 4 → ι → I)
    (idx : CoinIdx R ι)
    (h : canonicalCoordMeasure prob idx = rademacherMeasure) :
    MemLp (fun ω : CoinIdx R ι → ℝ ↦ ω idx) 2 (canonicalMeasure prob) := by
  have hlaw := hasLaw_canonical_eval prob idx
  rw [h] at hlaw
  refine memLp_of_bounded (a := -1) (b := 1) ?_ (measurable_pi_apply idx).aestronglyMeasurable 2
  have hs : MeasurableSet (Set.Icc (-1 : ℝ) 1) := measurableSet_Icc
  have hcompl :
      (canonicalMeasure prob) ((fun ω : CoinIdx R ι → ℝ ↦ ω idx) ⁻¹' (Set.Icc (-1 : ℝ) 1)ᶜ) =
        rademacherMeasure (Set.Icc (-1 : ℝ) 1)ᶜ := by
    rw [← Measure.map_apply (measurable_pi_apply idx) hs.compl, hlaw.map_eq]
  rw [ae_iff]
  change (canonicalMeasure prob) ((fun ω : CoinIdx R ι → ℝ ↦ ω idx) ⁻¹' (Set.Icc (-1 : ℝ) 1)ᶜ) = 0
  rw [hcompl, measure_compl hs (measure_ne_top _ _),
    rademacherMeasure, bernoulliMeasure_apply_of_mem_of_mem _ hs (by norm_num) (by norm_num)]
  simp

private lemma integral_rademacher_eval {R ι : Type*} (prob : R → ℕ → Fin 4 → ι → I)
    (idx : CoinIdx R ι)
    (h : canonicalCoordMeasure prob idx = rademacherMeasure) :
    ∫ ω, ω idx ∂(canonicalMeasure prob) = 0 := by
  have hlaw := hasLaw_canonical_eval prob idx
  rw [h] at hlaw
  have hint := hlaw.integral_comp (f := id) measurable_id.aestronglyMeasurable
  simpa [integral_rademacher_id] using hint

private lemma integral_rademacher_eval_mul {R ι : Type*} [DecidableEq R] [DecidableEq ι]
    (prob : R → ℕ → Fin 4 → ι → I)
    (idx₁ idx₂ : CoinIdx R ι)
    (h1 : canonicalCoordMeasure prob idx₁ = rademacherMeasure)
    (h2 : canonicalCoordMeasure prob idx₂ = rademacherMeasure) :
    ∫ ω, ω idx₁ * ω idx₂ ∂(canonicalMeasure prob) =
      if idx₁ = idx₂ then 1 else 0 := by
  by_cases heq : idx₁ = idx₂
  · subst heq
    simp only [↓reduceIte]
    have hlaw := hasLaw_canonical_eval prob idx₁
    rw [h1] at hlaw
    have hint := hlaw.integral_comp (f := fun z : ℝ ↦ z * z)
      (measurable_id.mul measurable_id).aestronglyMeasurable
    simpa [integral_rademacher_sq] using hint
  · simp only [heq, ↓reduceIte]
    have hind : IndepFun (fun ω : CoinIdx R ι → ℝ ↦ ω idx₁)
        (fun ω : CoinIdx R ι → ℝ ↦ ω idx₂) (canonicalMeasure prob) :=
      (iIndepFun_canonical prob).indepFun heq
    rw [hind.integral_fun_mul_eq_mul_integral
      (measurable_pi_apply idx₁).aestronglyMeasurable
      (measurable_pi_apply idx₂).aestronglyMeasurable,
      integral_rademacher_eval prob idx₁ h1, zero_mul]

/-- Linear mixing transform mapping four standard real variables `(ξ₀, ξ₁, ξ₂, ξ₃)` into a
tessarine with real covariance matrix `[[a, 0, c, 0], [0, b, 0, c], [c, 0, a, 0], [0, c, 0, b]]`
where `a = c₀² + c₂²`, `b = c₁² + c₃²`, and `c = c₀² - c₂² = c₁² - c₃²` whenever
`c₀² - c₂² = c₁² - c₃²`. -/
noncomputable def mixTessarine (c0 c1 c2 c3 : ℝ) (ξ : Fin 4 → ℝ) : Tessarine :=
  mkTessarine
    (c0 * ξ 0 + c2 * ξ 2)
    (c1 * ξ 1 + c3 * ξ 3)
    (c0 * ξ 0 - c2 * ξ 2)
    (c1 * ξ 1 - c3 * ξ 3)

private lemma measurable_mixTessarine (c0 c1 c2 c3 : ℝ) :
    Measurable (mixTessarine c0 c1 c2 c3) := by
  have hp : ∀ μ : Fin 4, Measurable (fun ξ : Fin 4 → ℝ ↦ ξ μ) := measurable_pi_apply
  have h0 : Measurable (fun ξ : Fin 4 → ℝ ↦ (c0 * ξ 0 + c2 * ξ 2) • (1 : Tessarine)) :=
    ((measurable_const.mul (hp 0)).add (measurable_const.mul (hp 2))).smul_const _
  have h1 : Measurable (fun ξ : Fin 4 → ℝ ↦ (c1 * ξ 1 + c3 * ξ 3) • eta) :=
    ((measurable_const.mul (hp 1)).add (measurable_const.mul (hp 3))).smul_const _
  have h2 : Measurable (fun ξ : Fin 4 → ℝ ↦ (c0 * ξ 0 - c2 * ξ 2) • etaPrime) :=
    ((measurable_const.mul (hp 0)).sub (measurable_const.mul (hp 2))).smul_const _
  have h3 : Measurable (fun ξ : Fin 4 → ℝ ↦ (c1 * ξ 1 - c3 * ξ 3) • etaDoublePrime) :=
    ((measurable_const.mul (hp 1)).sub (measurable_const.mul (hp 3))).smul_const _
  exact ((h0.add h1).add h2).add h3

private lemma memLp_mkTessarine_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f0 f1 f2 f3 : Ω → ℝ}
    (h0 : MemLp f0 2 P) (h1 : MemLp f1 2 P) (h2 : MemLp f2 2 P) (h3 : MemLp f3 2 P) :
    MemLp (fun ω ↦ mkTessarine (f0 ω) (f1 ω) (f2 ω) (f3 ω)) 2 P := by
  have hs : ∀ (c : Tessarine) {g : Ω → ℝ}, MemLp g 2 P → MemLp (fun ω ↦ g ω • c) 2 P := by
    intro c g hg
    have hcont : Continuous (fun r : ℝ ↦ r • c) := by fun_prop
    refine (hg.norm.const_mul ‖c‖).mono'
      (hcont.comp_aestronglyMeasurable hg.aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [norm_smul, mul_comm]
  exact (((hs 1 h0).add (hs eta h1)).add (hs etaPrime h2)).add (hs etaDoublePrime h3)

/-- Specification of a concrete multi-sensor tessarine packet-dropout system on
`canonicalMeasure spec.prob` with:
- deterministic transition matrices `F(t, c)`;
- initial state `x(0)` with mixing amplitudes `cX0`;
- mutually independent sensor white noises `v^{(r)}(t)` with mixing amplitudes `cV r`;
- correlated state white noise `u(t) = u₀(t) + ∑_r alpha r • v^{(r)}(t)` with private innovation
  amplitudes `cU0`;
- Bernoulli reception probabilities `prob r t ν j`. -/
structure CanonicalSensorSpec (R ι : Type*) where
  /-- Deterministic tessarine transition matrices `F_1(t), …, F_4(t)`. -/
  F : ℕ → Fin 4 → Matrix ι ι Tessarine
  /-- Initial-state mixing amplitudes `(c₀, c₁, c₂, c₃)` per coordinate. -/
  cX0 : ι → Fin 4 → ℝ
  /-- Private state-noise mixing amplitudes `(c₀, c₁, c₂, c₃)` per coordinate. -/
  cU0 : ι → Fin 4 → ℝ
  /-- Sensor-noise mixing amplitudes `(c₀, c₁, c₂, c₃)` per sensor and coordinate. -/
  cV : R → ι → Fin 4 → ℝ
  /-- Cross-correlation coupling weights `α_r` in `u(t) = u₀(t) + ∑_r α_r • v^{(r)}(t)`. -/
  alpha : R → ℝ
  /-- Known Bernoulli reception probabilities `p_{j,ν}^{(r)}(t)`. -/
  prob : R → ℕ → Fin 4 → ι → I

namespace CanonicalSensorSpec

/-- Initial state random vector `x(0)`. -/
noncomputable def x0Vec {R ι : Type*} (spec : CanonicalSensorSpec R ι)
    (ω : CoinIdx R ι → ℝ) (i : ι) : Tessarine :=
  mixTessarine (spec.cX0 i 0) (spec.cX0 i 1) (spec.cX0 i 2) (spec.cX0 i 3)
    (fun μ ↦ ω (Sum.inl (μ, i)))

/-- Private state noise component `u₀(t)`. -/
noncomputable def u0Vec {R ι : Type*} (spec : CanonicalSensorSpec R ι) (t : ℕ)
    (ω : CoinIdx R ι → ℝ) (i : ι) : Tessarine :=
  mixTessarine (spec.cU0 i 0) (spec.cU0 i 1) (spec.cU0 i 2) (spec.cU0 i 3)
    (fun μ ↦ ω (Sum.inr (Sum.inl (t, μ, i))))

/-- Sensor measurement noise `v^{(r)}(t)`. -/
noncomputable def vVec {R ι : Type*} (spec : CanonicalSensorSpec R ι) (r : R) (t : ℕ)
    (ω : CoinIdx R ι → ℝ) (i : ι) : Tessarine :=
  mixTessarine (spec.cV r i 0) (spec.cV r i 1) (spec.cV r i 2) (spec.cV r i 3)
    (fun μ ↦ ω (Sum.inr (Sum.inr (Sum.inl (r, t, μ, i)))))

/-- Total state noise `u(t) = u₀(t) + ∑_r α_r • v^{(r)}(t)`, correlated with each `v^{(r)}(t)` while
keeping `v^{(r₁)}(t)` and `v^{(r₂)}(t)` mutually independent for `r₁ ≠ r₂`. -/
noncomputable def uVec {R ι : Type*} [Fintype R] (spec : CanonicalSensorSpec R ι) (t : ℕ)
    (ω : CoinIdx R ι → ℝ) (i : ι) : Tessarine :=
  spec.u0Vec t ω i + ∑ r : R, spec.alpha r • spec.vVec r t ω i

/-- Bernoulli dropout vector `γ^{(r)}(t)`. -/
noncomputable def gammaVec {R ι : Type*} (_spec : CanonicalSensorSpec R ι) (r : R) (t : ℕ)
    (ω : CoinIdx R ι → ℝ) (i : ι) : Tessarine :=
  mkTessarine
    (ω (Sum.inr (Sum.inr (Sum.inr (r, t, 0, i)))))
    (ω (Sum.inr (Sum.inr (Sum.inr (r, t, 1, i)))))
    (ω (Sum.inr (Sum.inr (Sum.inr (r, t, 2, i)))))
    (ω (Sum.inr (Sum.inr (Sum.inr (r, t, 3, i)))))

private def mix_coeff (c : Fin 4 → ℝ) (μ k : Fin 4) : ℝ :=
  match μ.val, k.val with
  | 0, 0 => c 0 | 0, 2 => c 2
  | 1, 1 => c 1 | 1, 3 => c 3
  | 2, 0 => c 0 | 2, 2 => -c 2
  | 3, 1 => c 1 | 3, 3 => -c 3
  | _, _ => 0

private lemma tessarinePart_mixTessarine_eq_sum (c : Fin 4 → ℝ) (ξ : Fin 4 → ℝ) (μ : Fin 4) :
    tessarinePart μ (mixTessarine (c 0) (c 1) (c 2) (c 3) ξ) =
      ∑ k : Fin 4, mix_coeff c μ k * ξ k := by
  fin_cases μ <;> simp [mixTessarine, mix_coeff, Fin.sum_univ_four] <;> ring

private lemma sum_mix_coeff_mul (c d : Fin 4 → ℝ) (μ ν : Fin 4) :
    (∑ k : Fin 4, mix_coeff c μ k * mix_coeff d ν k) =
      match μ.val, ν.val with
      | 0, 0 => c 0 * d 0 + c 2 * d 2
      | 2, 2 => c 0 * d 0 + c 2 * d 2
      | 1, 1 => c 1 * d 1 + c 3 * d 3
      | 3, 3 => c 1 * d 1 + c 3 * d 3
      | 0, 2 => c 0 * d 0 - c 2 * d 2
      | 2, 0 => c 0 * d 0 - c 2 * d 2
      | 1, 3 => c 1 * d 1 - c 3 * d 3
      | 3, 1 => c 1 * d 1 - c 3 * d 3
      | _, _ => 0 := by
  fin_cases μ <;> fin_cases ν <;> simp [mix_coeff, Fin.sum_univ_four] <;> ring

private lemma memLp_mix_eval {R ι : Type*} (spec : CanonicalSensorSpec R ι)
    (c : Fin 4 → ℝ) (f : Fin 4 → CoinIdx R ι)
    (hf : ∀ μ : Fin 4, canonicalCoordMeasure spec.prob (f μ) = rademacherMeasure) :
    MemLp (fun ω : CoinIdx R ι → ℝ ↦
      mixTessarine (c 0) (c 1) (c 2) (c 3) (fun μ ↦ ω (f μ))) 2 (canonicalMeasure spec.prob) := by
  have hm : ∀ μ : Fin 4, MemLp (fun ω : CoinIdx R ι → ℝ ↦ ω (f μ)) 2
      (canonicalMeasure spec.prob) :=
    fun μ ↦ memLp_rademacher_eval spec.prob (f μ) (hf μ)
  exact memLp_mkTessarine_of_memLp
    (((hm 0).const_mul _).add ((hm 2).const_mul _))
    (((hm 1).const_mul _).add ((hm 3).const_mul _))
    (((hm 0).const_mul _).sub ((hm 2).const_mul _))
    (((hm 1).const_mul _).sub ((hm 3).const_mul _))

private lemma x0Vec_L2 {R ι : Type*} (spec : CanonicalSensorSpec R ι) :
    IsL2 (canonicalMeasure spec.prob) spec.x0Vec :=
  fun i ↦ spec.memLp_mix_eval (spec.cX0 i) (fun μ ↦ Sum.inl (μ, i)) (fun _ ↦ rfl)

private lemma u0Vec_L2 {R ι : Type*} (spec : CanonicalSensorSpec R ι) (t : ℕ) :
    IsL2 (canonicalMeasure spec.prob) (spec.u0Vec t) :=
  fun i ↦ spec.memLp_mix_eval (spec.cU0 i) (fun μ ↦ Sum.inr (Sum.inl (t, μ, i))) (fun _ ↦ rfl)

private lemma vVec_L2 {R ι : Type*} (spec : CanonicalSensorSpec R ι) (r : R) (t : ℕ) :
    IsL2 (canonicalMeasure spec.prob) (spec.vVec r t) :=
  fun i ↦ spec.memLp_mix_eval (spec.cV r i)
    (fun μ ↦ Sum.inr (Sum.inr (Sum.inl (r, t, μ, i)))) (fun _ ↦ rfl)

private lemma uVec_L2 {R ι : Type*} [Fintype R] (spec : CanonicalSensorSpec R ι) (t : ℕ) :
    IsL2 (canonicalMeasure spec.prob) (spec.uVec t) := by
  classical
  have hsum : ∀ s : Finset R,
      IsL2 (canonicalMeasure spec.prob) (fun ω i ↦ ∑ r ∈ s, spec.alpha r • spec.vVec r t ω i) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro i
      simp only [Finset.sum_empty]
      exact MemLp.zero'
    | @insert r s hrs ih =>
      have hr : IsL2 (canonicalMeasure spec.prob) (fun ω i ↦ spec.alpha r • spec.vVec r t ω i) := by
        intro i
        simpa [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] using
          memLp_const_mul (c := algebraMap ℝ Tessarine (spec.alpha r)) (spec.vVec_L2 r t i)
      intro i
      simp_rw [Finset.sum_insert hrs]
      exact (hr i).add (ih i)
  exact (spec.u0Vec_L2 t).add (hsum Finset.univ)

private lemma realCorr_mix_eval {R ι : Type*} [DecidableEq R] [DecidableEq ι]
    (spec : CanonicalSensorSpec R ι)
    (c d : Fin 4 → ℝ) (f g : Fin 4 → CoinIdx R ι)
    (hf : ∀ k, canonicalCoordMeasure spec.prob (f k) = rademacherMeasure)
    (hg : ∀ l, canonicalCoordMeasure spec.prob (g l) = rademacherMeasure)
    (hinj : ∀ k l, f k = g l ↔ k = l ∧ f 0 = g 0)
    (μ ν : Fin 4) :
    ∫ ω, tessarinePart μ (mixTessarine (c 0) (c 1) (c 2) (c 3) (fun k ↦ ω (f k))) *
        tessarinePart ν (mixTessarine (d 0) (d 1) (d 2) (d 3) (fun l ↦ ω (g l)))
      ∂(canonicalMeasure spec.prob) =
      if f 0 = g 0 then ∑ k : Fin 4, mix_coeff c μ k * mix_coeff d ν k else 0 := by
  have hexp : (fun ω : CoinIdx R ι → ℝ ↦
      tessarinePart μ (mixTessarine (c 0) (c 1) (c 2) (c 3) (fun k ↦ ω (f k))) *
        tessarinePart ν (mixTessarine (d 0) (d 1) (d 2) (d 3) (fun l ↦ ω (g l)))) =
      fun ω ↦ ∑ k : Fin 4, ∑ l : Fin 4,
        (mix_coeff c μ k * mix_coeff d ν l) * (ω (f k) * ω (g l)) := by
    funext ω
    rw [tessarinePart_mixTessarine_eq_sum, tessarinePart_mixTessarine_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hexp]
  have hint : ∀ k l : Fin 4,
      Integrable (fun ω : CoinIdx R ι → ℝ ↦
        (mix_coeff c μ k * mix_coeff d ν l) * (ω (f k) * ω (g l)))
        (canonicalMeasure spec.prob) := fun k l ↦
    ((memLp_rademacher_eval spec.prob (f k) (hf k)).integrable_mul
      (memLp_rademacher_eval spec.prob (g l) (hg l))).const_mul _
  have hsum_int : ∀ (s : Finset (Fin 4)) (h : Fin 4 → (CoinIdx R ι → ℝ) → ℝ),
      (∀ k ∈ s, Integrable (h k) (canonicalMeasure spec.prob)) →
      Integrable (fun ω ↦ ∑ k ∈ s, h k ω) (canonicalMeasure spec.prob) ∧
        ∫ ω, (∑ k ∈ s, h k ω) ∂(canonicalMeasure spec.prob) =
          ∑ k ∈ s, ∫ ω, h k ω ∂(canonicalMeasure spec.prob) := by
    intro s h hh
    induction s using Finset.induction with
    | empty => simp
    | @insert k s hks ih =>
      obtain ⟨ih_int, ih_eq⟩ := ih fun l hl ↦ hh l (Finset.mem_insert_of_mem hl)
      have hk := hh k (Finset.mem_insert_self k s)
      refine ⟨?_, ?_⟩
      · simp_rw [Finset.sum_insert hks]; exact hk.add ih_int
      · simp_rw [Finset.sum_insert hks]; rw [integral_add hk ih_int, ih_eq]
  rw [(hsum_int Finset.univ _ fun k _ ↦
    (hsum_int Finset.univ _ fun l _ ↦ hint k l).1).2]
  by_cases h0 : f 0 = g 0
  · simp only [h0, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(hsum_int Finset.univ _ fun l _ ↦ hint k l).2, Finset.sum_eq_single k]
    · rw [integral_const_mul, integral_rademacher_eval_mul spec.prob (f k) (g k) (hf k) (hg k),
        ite_eq_left ((hinj k k).2 ⟨rfl, h0⟩), mul_one]
    · intro l _ hlk
      rw [integral_const_mul, integral_rademacher_eval_mul spec.prob (f k) (g l) (hf k) (hg l),
        ite_eq_right (fun heq ↦ hlk ((hinj k l).1 heq).1.symm), mul_zero]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  · simp only [h0, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [(hsum_int Finset.univ _ fun l _ ↦ hint k l).2]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [integral_const_mul, integral_rademacher_eval_mul spec.prob (f k) (g l) (hf k) (hg l),
      ite_eq_right (fun heq ↦ h0 ((hinj k l).1 heq).2), mul_zero]

private lemma expVec_mix_zero {R ι : Type*} (spec : CanonicalSensorSpec R ι)
    (c : ι → Fin 4 → ℝ) (f : ι → Fin 4 → CoinIdx R ι)
    (hf : ∀ i k, canonicalCoordMeasure spec.prob (f i k) = rademacherMeasure)
    (hL2 : IsL2 (canonicalMeasure spec.prob)
      (fun ω i ↦ mixTessarine (c i 0) (c i 1) (c i 2) (c i 3) (fun k ↦ ω (f i k)))) :
    expVec (canonicalMeasure spec.prob)
      (fun ω i ↦ mixTessarine (c i 0) (c i 1) (c i 2) (c i 3) (fun k ↦ ω (f i k))) = 0 := by
  have : CompleteSpace Tessarine := by
    have : Module.Finite ℝ Tessarine := Module.Finite.of_basis (Multicomplex.standardBasis ℝ 2)
    exact FiniteDimensional.completeSpace ℝ Tessarine
  have hsum_int : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (s : Finset (Fin 4)) (h : Fin 4 → (CoinIdx R ι → ℝ) → E),
      (∀ k ∈ s, Integrable (h k) (canonicalMeasure spec.prob)) →
      Integrable (fun ω ↦ ∑ k ∈ s, h k ω) (canonicalMeasure spec.prob) ∧
        ∫ ω, (∑ k ∈ s, h k ω) ∂(canonicalMeasure spec.prob) =
          ∑ k ∈ s, ∫ ω, h k ω ∂(canonicalMeasure spec.prob) := by
    intro E _ _ s h hh
    induction s using Finset.induction with
    | empty => simp
    | @insert k s hks ih =>
      obtain ⟨ih_int, ih_eq⟩ := ih fun l hl ↦ hh l (Finset.mem_insert_of_mem hl)
      have hk := hh k (Finset.mem_insert_self k s)
      refine ⟨?_, ?_⟩
      · simp_rw [Finset.sum_insert hks]; exact hk.add ih_int
      · simp_rw [Finset.sum_insert hks]; rw [integral_add hk ih_int, ih_eq]
  funext i
  have hpart0 : ∀ μ : Fin 4,
      ∫ ω, tessarinePart μ (mixTessarine (c i 0) (c i 1) (c i 2) (c i 3) (fun k ↦ ω (f i k)))
        ∂(canonicalMeasure spec.prob) = 0 := by
    intro μ
    simp_rw [tessarinePart_mixTessarine_eq_sum]
    have hk : ∀ k : Fin 4,
        Integrable (fun ω : CoinIdx R ι → ℝ ↦ mix_coeff (c i) μ k * ω (f i k))
          (canonicalMeasure spec.prob) := fun k ↦
      ((memLp_rademacher_eval spec.prob (f i k) (hf i k)).integrable (by norm_num)).const_mul _
    rw [(hsum_int Finset.univ (fun k ω ↦ mix_coeff (c i) μ k * ω (f i k)) fun k _ ↦ hk k).2]
    simp only [integral_const_mul, integral_rademacher_eval spec.prob (f i _) (hf i _),
      mul_zero, Finset.sum_const_zero]
  have hint : ∀ μ : Fin 4,
      Integrable (fun ω : CoinIdx R ι → ℝ ↦
        tessarinePart μ (mixTessarine (c i 0) (c i 1) (c i 2) (c i 3) (fun k ↦ ω (f i k))) •
          tessarineUnit μ) (canonicalMeasure spec.prob) :=
    fun μ ↦ ((hL2.realVec (μ, i)).integrable (by norm_num)).smul_const _
  have hexp : (fun ω : CoinIdx R ι → ℝ ↦
      mixTessarine (c i 0) (c i 1) (c i 2) (c i 3) (fun k ↦ ω (f i k))) =
      fun ω ↦ ∑ μ : Fin 4,
        tessarinePart μ (mixTessarine (c i 0) (c i 1) (c i 2) (c i 3) (fun k ↦ ω (f i k))) •
          tessarineUnit μ :=
    funext fun ω ↦ (sum_tessarinePart_smul_unit _).symm
  change ∫ ω, mixTessarine (c i 0) (c i 1) (c i 2) (c i 3) (fun k ↦ ω (f i k))
    ∂(canonicalMeasure spec.prob) = 0
  rw [hexp, (hsum_int Finset.univ
    (fun μ ω ↦ tessarinePart μ (mixTessarine (c i 0) (c i 1) (c i 2) (c i 3)
      (fun k ↦ ω (f i k))) • tessarineUnit μ) fun μ _ ↦ hint μ).2]
  simp only [integral_smul_const, hpart0, zero_smul, Finset.sum_const_zero]

private lemma pseudoCorr_augVec_zero_of_realCorr_zero {Ω ι : Type*} [Finite ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ι → Tessarine} (hX : IsL2 P X) (hY : IsL2 P Y)
    (hreal : ∀ (μ ν : Fin 4) (i j : ι),
      realCorr P (fun ω ↦ realVec (X ω)) (fun ω ↦ realVec (Y ω)) (μ, i) (ν, j) = 0) :
    pseudoCorr P (fun ω ↦ augVec (X ω)) (fun ω ↦ augVec (Y ω)) = 0 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hrmat : realCorr P (fun ω ↦ realVec (X ω)) (fun ω ↦ realVec (Y ω)) = 0 := by
    ext ⟨μ, i⟩ ⟨ν, j⟩; exact hreal μ ν i j
  rw [pseudoCorr_augVec_eq_realCorr hX hY, hrmat]
  have hmap0 : ((0 : Matrix (Fin 4 × ι) (Fin 4 × ι) ℝ).map (algebraMap ℝ Tessarine)) = 0 := by
    refine Matrix.ext fun p q ↦ ?_
    rw [Matrix.map_apply, Matrix.zero_apply, map_zero, Matrix.zero_apply]
  rw [hmap0, Matrix.mul_zero, Matrix.zero_mul, smul_zero]

private lemma pseudoCorr_augVec_u0_v_zero {R ι : Type*} [Finite ι]
    (spec : CanonicalSensorSpec R ι) (r : R) (t s : ℕ) :
    pseudoCorr (canonicalMeasure spec.prob)
      (fun ω ↦ augVec (spec.u0Vec t ω)) (fun ω ↦ augVec (spec.vVec r s ω)) = 0 := by
  classical
  refine pseudoCorr_augVec_zero_of_realCorr_zero (spec.u0Vec_L2 t) (spec.vVec_L2 r s)
    fun μ ν i j ↦ ?_
  rw [realCorr_apply]
  have h := spec.realCorr_mix_eval (spec.cU0 i) (spec.cV r j)
    (fun k ↦ Sum.inr (Sum.inl (t, k, i)))
    (fun l ↦ Sum.inr (Sum.inr (Sum.inl (r, s, l, j))))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ by simp) μ ν
  simpa [u0Vec, vVec, realVec_apply] using h

private lemma pseudoCorr_augVec_v_v_zero_of_ne {R ι : Type*} [Finite ι]
    (spec : CanonicalSensorSpec R ι) (r₁ r₂ : R) (t s : ℕ) (hne : r₁ ≠ r₂ ∨ t ≠ s) :
    pseudoCorr (canonicalMeasure spec.prob)
      (fun ω ↦ augVec (spec.vVec r₁ t ω)) (fun ω ↦ augVec (spec.vVec r₂ s ω)) = 0 := by
  classical
  refine pseudoCorr_augVec_zero_of_realCorr_zero (spec.vVec_L2 r₁ t) (spec.vVec_L2 r₂ s)
    fun μ ν i j ↦ ?_
  rw [realCorr_apply]
  have hdisj : ∀ k l : Fin 4,
      (Sum.inr (Sum.inr (Sum.inl (r₁, t, k, i))) : CoinIdx R ι) ≠
        Sum.inr (Sum.inr (Sum.inl (r₂, s, l, j))) := by
    intro k l heq
    injection heq with heq; injection heq with heq; injection heq with heq
    rcases Prod.ext_iff.mp heq with ⟨hr, hrest⟩
    rcases Prod.ext_iff.mp hrest with ⟨ht, _⟩
    rcases hne with h1 | h2
    · exact h1 hr
    · exact h2 ht
  have h := spec.realCorr_mix_eval (spec.cV r₁ i) (spec.cV r₂ j)
    (fun k ↦ Sum.inr (Sum.inr (Sum.inl (r₁, t, k, i))))
    (fun l ↦ Sum.inr (Sum.inr (Sum.inl (r₂, s, l, j))))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun k l ↦ ⟨fun heq ↦ False.elim (hdisj k l heq), fun ⟨_, h0⟩ ↦ False.elim (hdisj 0 0 h0)⟩)
    μ ν
  simpa [vVec, realVec_apply, hdisj 0 0] using h

private lemma pseudoCorr_augVec_u0_u0_zero_of_ne {R ι : Type*} [Finite ι]
    (spec : CanonicalSensorSpec R ι) (t s : ℕ) (hts : t ≠ s) :
    pseudoCorr (canonicalMeasure spec.prob)
      (fun ω ↦ augVec (spec.u0Vec t ω)) (fun ω ↦ augVec (spec.u0Vec s ω)) = 0 := by
  classical
  refine pseudoCorr_augVec_zero_of_realCorr_zero (spec.u0Vec_L2 t) (spec.u0Vec_L2 s)
    fun μ ν i j ↦ ?_
  rw [realCorr_apply]
  have hdisj : ∀ k l : Fin 4,
      (Sum.inr (Sum.inl (t, k, i)) : CoinIdx R ι) ≠ Sum.inr (Sum.inl (s, l, j)) := by
    intro k l heq
    injection heq with heq; injection heq with heq
    exact hts (Prod.ext_iff.mp heq).1
  have h := spec.realCorr_mix_eval (spec.cU0 i) (spec.cU0 j)
    (fun k ↦ Sum.inr (Sum.inl (t, k, i)))
    (fun l ↦ Sum.inr (Sum.inl (s, l, j)))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun k l ↦ ⟨fun heq ↦ False.elim (hdisj k l heq), fun ⟨_, h0⟩ ↦ False.elim (hdisj 0 0 h0)⟩)
    μ ν
  simpa [u0Vec, realVec_apply, hdisj 0 0] using h

private lemma augVec_uVec_eq {R ι : Type*} [Fintype R] [Fintype ι] [DecidableEq ι]
    (spec : CanonicalSensorSpec R ι) (t : ℕ) (ω : CoinIdx R ι → ℝ) :
    augVec (spec.uVec t ω) =
      augVec (spec.u0Vec t ω) +
        ∑ r : R,
          (algebraMap ℝ Tessarine (spec.alpha r) •
            (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine)) *ᵥ
            augVec (spec.vVec r t ω) := by
  funext ⟨a, i⟩
  simp only [augVec_apply, uVec, map_add, map_sum, Pi.add_apply, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, augVec_apply,
    Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul, map_smul]

private lemma isL2_sum_vVec_sub {R ι : Type*} [Fintype ι] [DecidableEq ι]
    (spec : CanonicalSensorSpec R ι) (s : Finset R) (t : ℕ) :
    IsL2 (canonicalMeasure spec.prob)
      (fun ω ↦ ∑ r ∈ s,
        (algebraMap ℝ Tessarine (spec.alpha r) •
          (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine)) *ᵥ
          augVec (spec.vVec r t ω)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro p
    simp only [Finset.sum_empty]
    exact MemLp.zero'
  | @insert r s hrs ih =>
    have hrL2 : IsL2 (canonicalMeasure spec.prob)
        (fun ω ↦ (algebraMap ℝ Tessarine (spec.alpha r) •
          (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine)) *ᵥ
          augVec (spec.vVec r t ω)) := (spec.vVec_L2 r t).augVec.mulVec _
    intro p
    simp_rw [Finset.sum_insert hrs, Pi.add_apply]
    exact (hrL2 p).add (ih p)

private lemma pseudoCorr_sum_vVec_left {R ι : Type*} [Fintype R] [Fintype ι] [DecidableEq ι]
    (spec : CanonicalSensorSpec R ι) (t : ℕ)
    {β : Type*} {Y : (CoinIdx R ι → ℝ) → β → Tessarine} (hY : IsL2 (canonicalMeasure spec.prob) Y)
    (horth : ∀ r : R, pseudoCorr (canonicalMeasure spec.prob)
      (fun ω ↦ augVec (spec.vVec r t ω)) Y = 0) :
    pseudoCorr (canonicalMeasure spec.prob)
      (fun ω ↦ ∑ r : R,
        (algebraMap ℝ Tessarine (spec.alpha r) •
          (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine)) *ᵥ
          augVec (spec.vVec r t ω)) Y = 0 := by
  classical
  have hfin : ∀ s : Finset R,
      pseudoCorr (canonicalMeasure spec.prob)
        (fun ω ↦ ∑ r ∈ s,
          (algebraMap ℝ Tessarine (spec.alpha r) •
            (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine)) *ᵥ
            augVec (spec.vVec r t ω)) Y = 0 := by
    intro s
    induction s using Finset.induction with
    | empty =>
      refine Matrix.ext fun p q ↦ ?_
      simp [pseudoCorr_apply]
    | @insert r s hrs ih =>
      have hrL2 : IsL2 (canonicalMeasure spec.prob)
          (fun ω ↦ (algebraMap ℝ Tessarine (spec.alpha r) •
            (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine)) *ᵥ
            augVec (spec.vVec r t ω)) := (spec.vVec_L2 r t).augVec.mulVec _
      simp_rw [Finset.sum_insert hrs]
      change pseudoCorr (canonicalMeasure spec.prob)
        (fun ω ↦ ((algebraMap ℝ Tessarine (spec.alpha r) •
            (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine)) *ᵥ
            augVec (spec.vVec r t ω)) +
          ∑ r' ∈ s, (algebraMap ℝ Tessarine (spec.alpha r') •
            (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine)) *ᵥ
            augVec (spec.vVec r' t ω)) Y = 0
      rw [pseudoCorr_add_left hrL2 (spec.isL2_sum_vVec_sub s t) hY,
        pseudoCorr_mulVec_left _ (spec.vVec_L2 r t).augVec hY, horth r, Matrix.mul_zero,
        ih, add_zero]
  exact hfin Finset.univ

/-- Builds a fully verified `TessarinePacketDropoutModel` on `canonicalMeasure spec.prob` from
`spec : CanonicalSensorSpec R ι`. -/
noncomputable def toModel {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (spec : CanonicalSensorSpec R ι) :
    TessarinePacketDropoutModel (canonicalMeasure spec.prob) R ι where
  F := spec.F
  x0 := spec.x0Vec
  u := spec.uVec
  v := spec.vVec
  gamma := spec.gammaVec
  prob := spec.prob
  x0_meas := by
    refine Measurable.of_eval fun i ↦ (measurable_mixTessarine _ _ _ _).comp ?_
    exact Measurable.of_eval fun μ ↦ measurable_pi_apply (Sum.inl (μ, i))
  u_meas t := by
    refine Measurable.of_eval fun i ↦ ?_
    have hu0 : Measurable (fun ω ↦ spec.u0Vec t ω i) :=
      (measurable_mixTessarine _ _ _ _).comp
        (Measurable.of_eval fun μ ↦ measurable_pi_apply (Sum.inr (Sum.inl (t, μ, i))))
    have hv : ∀ r : R, Measurable (fun ω ↦ spec.alpha r • spec.vVec r t ω i) := fun r ↦ by
      have hv0 : Measurable (fun ω ↦ spec.vVec r t ω i) :=
        (measurable_mixTessarine _ _ _ _).comp
          (Measurable.of_eval fun μ ↦
            measurable_pi_apply (Sum.inr (Sum.inr (Sum.inl (r, t, μ, i)))))
      exact hv0.const_smul (spec.alpha r)
    exact hu0.add (Finset.measurable_sum Finset.univ fun r _ ↦ hv r)
  v_meas r t := by
    refine Measurable.of_eval fun i ↦ (measurable_mixTessarine _ _ _ _).comp ?_
    exact Measurable.of_eval fun μ ↦
      measurable_pi_apply (Sum.inr (Sum.inr (Sum.inl (r, t, μ, i))))
  gamma_meas r t := by
    refine Measurable.of_eval fun i ↦ ?_
    have hp : ∀ μ : Fin 4,
        Measurable (fun ω : CoinIdx R ι → ℝ ↦
          ω (Sum.inr (Sum.inr (Sum.inr (r, t, μ, i)))) • tessarineUnit μ) :=
      fun μ ↦ (measurable_pi_apply _).smul_const _
    exact (((hp 0).add (hp 1)).add (hp 2)).add (hp 3)
  x0_L2 := spec.x0Vec_L2
  u_L2 := spec.uVec_L2
  v_L2 := spec.vVec_L2
  x0_mean := spec.expVec_mix_zero spec.cX0 (fun i k ↦ Sum.inl (k, i)) (fun _ _ ↦ rfl) spec.x0Vec_L2
  u_mean t := by
    have : CompleteSpace Tessarine := by
      have : Module.Finite ℝ Tessarine := Module.Finite.of_basis (Multicomplex.standardBasis ℝ 2)
      exact FiniteDimensional.completeSpace ℝ Tessarine
    have hu0 := spec.expVec_mix_zero spec.cU0 (fun i k ↦ Sum.inr (Sum.inl (t, k, i)))
      (fun _ _ ↦ rfl) (spec.u0Vec_L2 t)
    have hv : ∀ r : R, expVec (canonicalMeasure spec.prob) (spec.vVec r t) = 0 := fun r ↦
      spec.expVec_mix_zero (spec.cV r)
        (fun i k ↦ Sum.inr (Sum.inr (Sum.inl (r, t, k, i)))) (fun _ _ ↦ rfl) (spec.vVec_L2 r t)
    funext i
    change ∫ ω, (spec.u0Vec t ω i + ∑ r : R, spec.alpha r • spec.vVec r t ω i)
      ∂(canonicalMeasure spec.prob) = 0
    have hint0 : Integrable (fun ω ↦ spec.u0Vec t ω i) (canonicalMeasure spec.prob) :=
      (spec.u0Vec_L2 t i).integrable (by norm_num)
    have hsum_zero : ∀ s : Finset R,
        Integrable (fun ω ↦ ∑ r ∈ s, spec.alpha r • spec.vVec r t ω i)
          (canonicalMeasure spec.prob) ∧
        ∫ ω, (∑ r ∈ s, spec.alpha r • spec.vVec r t ω i) ∂(canonicalMeasure spec.prob) = 0 := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert r s hrs ih =>
        have hr_int : Integrable (fun ω ↦ spec.alpha r • spec.vVec r t ω i)
            (canonicalMeasure spec.prob) := by
          have hv_L2 : IsL2 (canonicalMeasure spec.prob)
              (fun ω j ↦ spec.alpha r • spec.vVec r t ω j) := by
            intro j
            simpa [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] using
              memLp_const_mul (c := algebraMap ℝ Tessarine (spec.alpha r)) (spec.vVec_L2 r t j)
          exact (hv_L2 i).integrable (by norm_num)
        simp_rw [Finset.sum_insert hrs]
        refine ⟨hr_int.add ih.1, ?_⟩
        rw [integral_add hr_int ih.1, ih.2, add_zero, integral_smul]
        have hv0 : ∫ ω, spec.vVec r t ω i ∂(canonicalMeasure spec.prob) = 0 :=
          congrFun (hv r) i
        rw [hv0, smul_zero]
    rw [integral_add hint0 (hsum_zero Finset.univ).1, (hsum_zero Finset.univ).2, add_zero]
    exact congrFun hu0 i
  v_mean r t := spec.expVec_mix_zero (spec.cV r)
    (fun i k ↦ Sum.inr (Sum.inr (Sum.inl (r, t, k, i)))) (fun _ _ ↦ rfl) (spec.vVec_L2 r t)
  u_white t s hts := by
    have hrew_t : (fun ω ↦ augVec (spec.uVec t ω)) =
        fun ω ↦ augVec (spec.u0Vec t ω) +
          ∑ r : R, (algebraMap ℝ Tessarine (spec.alpha r) •
            (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine)) *ᵥ
            augVec (spec.vVec r t ω) := funext (spec.augVec_uVec_eq t)
    have hrew_s : (fun ω ↦ augVec (spec.uVec s ω)) =
        fun ω ↦ augVec (spec.u0Vec s ω) +
          ∑ r : R, (algebraMap ℝ Tessarine (spec.alpha r) •
            (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine)) *ᵥ
            augVec (spec.vVec r s ω) := funext (spec.augVec_uVec_eq s)
    have hsumL2_t := spec.isL2_sum_vVec_sub Finset.univ t
    have hsumL2_s := spec.isL2_sum_vVec_sub Finset.univ s
    rw [hrew_t, pseudoCorr_add_left (spec.u0Vec_L2 t).augVec hsumL2_t (spec.uVec_L2 s).augVec]
    have h1 : pseudoCorr (canonicalMeasure spec.prob)
        (fun ω ↦ augVec (spec.u0Vec t ω)) (fun ω ↦ augVec (spec.uVec s ω)) = 0 := by
      rw [hrew_s, pseudoCorr_add_right (spec.u0Vec_L2 t).augVec (spec.u0Vec_L2 s).augVec hsumL2_s,
        spec.pseudoCorr_augVec_u0_u0_zero_of_ne t s hts, zero_add,
        ← pseudoCorr_conjTranspose hsumL2_s (spec.u0Vec_L2 t).augVec,
        spec.pseudoCorr_sum_vVec_left s (spec.u0Vec_L2 t).augVec fun r ↦ by
          rw [← pseudoCorr_conjTranspose (spec.u0Vec_L2 t).augVec (spec.vVec_L2 r s).augVec,
            spec.pseudoCorr_augVec_u0_v_zero r t s, Matrix.conjTranspose_zero],
        Matrix.conjTranspose_zero]
    have h2 : pseudoCorr (canonicalMeasure spec.prob)
        (fun ω ↦ ∑ r : R, (algebraMap ℝ Tessarine (spec.alpha r) •
          (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine)) *ᵥ
          augVec (spec.vVec r t ω)) (fun ω ↦ augVec (spec.uVec s ω)) = 0 :=
      spec.pseudoCorr_sum_vVec_left t (spec.uVec_L2 s).augVec fun r ↦ by
        rw [hrew_s,
          pseudoCorr_add_right (spec.vVec_L2 r t).augVec (spec.u0Vec_L2 s).augVec hsumL2_s]
        have hv0 : pseudoCorr (canonicalMeasure spec.prob)
            (fun ω ↦ augVec (spec.vVec r t ω)) (fun ω ↦ augVec (spec.u0Vec s ω)) = 0 := by
          rw [← pseudoCorr_conjTranspose (spec.u0Vec_L2 s).augVec (spec.vVec_L2 r t).augVec,
            spec.pseudoCorr_augVec_u0_v_zero r s t, Matrix.conjTranspose_zero]
        have hvv : pseudoCorr (canonicalMeasure spec.prob)
            (fun ω ↦ augVec (spec.vVec r t ω))
            (fun ω ↦ ∑ r' : R,
              (algebraMap ℝ Tessarine (spec.alpha r') •
                (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine)) *ᵥ
                augVec (spec.vVec r' s ω)) = 0 := by
          rw [← pseudoCorr_conjTranspose hsumL2_s (spec.vVec_L2 r t).augVec,
            spec.pseudoCorr_sum_vVec_left s (spec.vVec_L2 r t).augVec
              (fun r' ↦ spec.pseudoCorr_augVec_v_v_zero_of_ne r' r s t (Or.inr hts.symm)),
            Matrix.conjTranspose_zero]
        rw [hv0, hvv, add_zero]
    rw [h1, h2, add_zero]
  v_white r₁ r₂ t s hrts := spec.pseudoCorr_augVec_v_v_zero_of_ne r₁ r₂ t s hrts
  uv_white r t s hts := by
    have hrew_t : (fun ω ↦ augVec (spec.uVec t ω)) =
        fun ω ↦ augVec (spec.u0Vec t ω) +
          ∑ r' : R, (algebraMap ℝ Tessarine (spec.alpha r') •
            (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine)) *ᵥ
            augVec (spec.vVec r' t ω) := funext (spec.augVec_uVec_eq t)
    have hsumL2_t := spec.isL2_sum_vVec_sub Finset.univ t
    rw [hrew_t, pseudoCorr_add_left (spec.u0Vec_L2 t).augVec hsumL2_t (spec.vVec_L2 r s).augVec,
      spec.pseudoCorr_augVec_u0_v_zero r t s, zero_add,
      spec.pseudoCorr_sum_vVec_left t (spec.vVec_L2 r s).augVec
        (fun r' ↦ spec.pseudoCorr_augVec_v_v_zero_of_ne r' r t s (Or.inr hts))]
  x0_orth_u t := by
    have hx0_u0 : pseudoCorr (canonicalMeasure spec.prob)
        (fun ω ↦ augVec (spec.x0Vec ω)) (fun ω ↦ augVec (spec.u0Vec t ω)) = 0 := by
      refine pseudoCorr_augVec_zero_of_realCorr_zero spec.x0Vec_L2 (spec.u0Vec_L2 t)
        fun μ ν i j ↦ ?_
      rw [realCorr_apply]
      have h := spec.realCorr_mix_eval (spec.cX0 i) (spec.cU0 j)
        (fun k ↦ Sum.inl (k, i)) (fun l ↦ Sum.inr (Sum.inl (t, l, j)))
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ by simp) μ ν
      simpa [x0Vec, u0Vec, realVec_apply] using h
    have hx0_v : ∀ r : R, pseudoCorr (canonicalMeasure spec.prob)
        (fun ω ↦ augVec (spec.x0Vec ω)) (fun ω ↦ augVec (spec.vVec r t ω)) = 0 := fun r ↦ by
      refine pseudoCorr_augVec_zero_of_realCorr_zero spec.x0Vec_L2 (spec.vVec_L2 r t)
        fun μ ν i j ↦ ?_
      rw [realCorr_apply]
      have h := spec.realCorr_mix_eval (spec.cX0 i) (spec.cV r j)
        (fun k ↦ Sum.inl (k, i)) (fun l ↦ Sum.inr (Sum.inr (Sum.inl (r, t, l, j))))
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ by simp) μ ν
      simpa [x0Vec, vVec, realVec_apply] using h
    have hrew_t : (fun ω ↦ augVec (spec.uVec t ω)) =
        fun ω ↦ augVec (spec.u0Vec t ω) +
          ∑ r : R, (algebraMap ℝ Tessarine (spec.alpha r) •
            (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine)) *ᵥ
            augVec (spec.vVec r t ω) := funext (spec.augVec_uVec_eq t)
    have hsumL2_t := spec.isL2_sum_vVec_sub Finset.univ t
    rw [hrew_t, pseudoCorr_add_right spec.x0Vec_L2.augVec (spec.u0Vec_L2 t).augVec hsumL2_t,
      hx0_u0, zero_add, ← pseudoCorr_conjTranspose hsumL2_t spec.x0Vec_L2.augVec,
      spec.pseudoCorr_sum_vVec_left t spec.x0Vec_L2.augVec fun r ↦ by
        rw [← pseudoCorr_conjTranspose spec.x0Vec_L2.augVec (spec.vVec_L2 r t).augVec,
          hx0_v r, Matrix.conjTranspose_zero],
      Matrix.conjTranspose_zero]
  x0_orth_v r t := by
    refine pseudoCorr_augVec_zero_of_realCorr_zero spec.x0Vec_L2 (spec.vVec_L2 r t)
      fun μ ν i j ↦ ?_
    rw [realCorr_apply]
    have h := spec.realCorr_mix_eval (spec.cX0 i) (spec.cV r j)
      (fun k ↦ Sum.inl (k, i)) (fun l ↦ Sum.inr (Sum.inr (Sum.inl (r, t, l, j))))
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ by simp) μ ν
    simpa [x0Vec, vVec, realVec_apply] using h
  gamma_law r t μ j := by
    have heq : (fun ω ↦ realVec (spec.gammaVec r t ω) (μ, j)) =
        fun ω ↦ ω (Sum.inr (Sum.inr (Sum.inr (r, t, μ, j)))) := by
      funext ω
      fin_cases μ <;> simp [gammaVec, realVec_apply]
    rw [heq]
    exact hasLaw_canonical_eval spec.prob (Sum.inr (Sum.inr (Sum.inr (r, t, μ, j))))
  gamma_iIndep := by
    have hinj : Function.Injective
        (fun idx : R × ℕ × Fin 4 × ι ↦
          (Sum.inr (Sum.inr (Sum.inr idx)) : CoinIdx R ι)) :=
      Sum.inr_injective.comp (Sum.inr_injective.comp Sum.inr_injective)
    have hfam : (fun (idx : R × ℕ × Fin 4 × ι) (ω : CoinIdx R ι → ℝ) ↦
        realVec (spec.gammaVec idx.1 idx.2.1 ω) (idx.2.2.1, idx.2.2.2)) =
        fun idx ω ↦ ω (Sum.inr (Sum.inr (Sum.inr idx))) := by
      funext ⟨r, t, μ, j⟩ ω
      fin_cases μ <;> simp [gammaVec, realVec_apply]
    rw [hfam]
    exact (iIndepFun_canonical spec.prob).precomp hinj
  gamma_indep_signals := by
    let S : Set (CoinIdx R ι) := Set.range fun idx : R × ℕ × Fin 4 × ι ↦
      Sum.inr (Sum.inr (Sum.inr idx))
    let T : Set (CoinIdx R ι) := Sᶜ
    have hST : Disjoint S T := disjoint_compl_right
    have hraw := (iIndepFun_canonical spec.prob).indepFun_set S T hST measurable_pi_apply
    let phiS : (S → ℝ) → (R × ℕ × Fin 4 × ι → ℝ) :=
      fun f idx ↦ f ⟨Sum.inr (Sum.inr (Sum.inr idx)), ⟨idx, rfl⟩⟩
    have hmemX0 : ∀ μ i, (Sum.inl (μ, i) : CoinIdx R ι) ∈ T := by
      rintro μ i ⟨idx, h⟩; cases h
    have hmemU0 : ∀ t μ i, (Sum.inr (Sum.inl (t, μ, i)) : CoinIdx R ι) ∈ T := by
      rintro t μ i ⟨idx, h⟩; injection h with h; cases h
    have hmemV : ∀ r t μ i, (Sum.inr (Sum.inr (Sum.inl (r, t, μ, i))) : CoinIdx R ι) ∈ T := by
      rintro r t μ i ⟨idx, h⟩; injection h with h; injection h with h; cases h
    let phiX0 : (T → ℝ) → (ι → Tessarine) := fun g i ↦
      mixTessarine (spec.cX0 i 0) (spec.cX0 i 1) (spec.cX0 i 2) (spec.cX0 i 3)
        (fun μ ↦ g ⟨Sum.inl (μ, i), hmemX0 μ i⟩)
    let phiV : (T → ℝ) → (R → ℕ → ι → Tessarine) := fun g r t i ↦
      mixTessarine (spec.cV r i 0) (spec.cV r i 1) (spec.cV r i 2) (spec.cV r i 3)
        (fun μ ↦ g ⟨Sum.inr (Sum.inr (Sum.inl (r, t, μ, i))), hmemV r t μ i⟩)
    let phiU : (T → ℝ) → (ℕ → ι → Tessarine) := fun g t i ↦
      mixTessarine (spec.cU0 i 0) (spec.cU0 i 1) (spec.cU0 i 2) (spec.cU0 i 3)
        (fun μ ↦ g ⟨Sum.inr (Sum.inl (t, μ, i)), hmemU0 t μ i⟩) +
        ∑ r : R, spec.alpha r • phiV g r t i
    let phiT : (T → ℝ) → ((ι → Tessarine) × (ℕ → ι → Tessarine) × (R → ℕ → ι → Tessarine)) :=
      fun g ↦ (phiX0 g, phiU g, phiV g)
    have hphiS : Measurable phiS := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have hphiX0 : Measurable phiX0 :=
      Measurable.of_eval fun i ↦ (measurable_mixTessarine _ _ _ _).comp
        (Measurable.of_eval fun μ ↦ measurable_pi_apply _)
    have hphiV : Measurable phiV :=
      Measurable.of_eval fun r ↦ Measurable.of_eval fun t ↦ Measurable.of_eval fun i ↦
        (measurable_mixTessarine _ _ _ _).comp
          (Measurable.of_eval fun μ ↦ measurable_pi_apply _)
    have hphiU : Measurable phiU :=
      Measurable.of_eval fun t ↦ Measurable.of_eval fun i ↦
        ((measurable_mixTessarine _ _ _ _).comp
          (Measurable.of_eval fun μ ↦ measurable_pi_apply _)).add
          (Finset.measurable_sum Finset.univ fun r _ ↦ by
            have hv0 : Measurable (fun g : T → ℝ ↦ phiV g r t i) :=
              (measurable_pi_apply i).comp ((measurable_pi_apply t).comp
                ((measurable_pi_apply r).comp hphiV))
            exact hv0.const_smul (spec.alpha r))
    have hphiT : Measurable phiT := hphiX0.prodMk (hphiU.prodMk hphiV)
    have hcomp := hraw.comp hphiS hphiT
    have heqS : (phiS ∘ fun (ω : CoinIdx R ι → ℝ) (x : S) ↦ ω x.val) =
        fun ω idx ↦ realVec (spec.gammaVec idx.1 idx.2.1 ω) (idx.2.2.1, idx.2.2.2) := by
      funext ω ⟨r, t, μ, j⟩
      fin_cases μ <;> simp [phiS, gammaVec, realVec_apply]
    have heqT : (phiT ∘ fun (ω : CoinIdx R ι → ℝ) (x : T) ↦ ω x.val) =
        fun ω ↦ (spec.x0Vec ω, fun t ↦ spec.uVec t ω, fun r t ↦ spec.vVec r t ω) := rfl
    simpa only [heqS, heqT] using hcomp

/-- Real correlation pattern of `x0Vec`: block matrix with diagonal `(d, e, d, e)` and
off-diagonal `(0, 2)` / `(1, 3)` entries `f₀ = c₀² - c₂²` and `f₁ = c₁² - c₃²`, where
`d = c₀² + c₂²` and `e = c₁² + c₃²`. -/
theorem realCorr_x0Vec {R ι : Type*} [DecidableEq ι]
    (spec : CanonicalSensorSpec R ι) (μ ν : Fin 4) (i j : ι) :
    realCorr (canonicalMeasure spec.prob)
      (fun ω ↦ realVec (spec.x0Vec ω)) (fun ω ↦ realVec (spec.x0Vec ω)) (μ, i) (ν, j) =
      if i = j then
        match μ.val, ν.val with
        | 0, 0 => spec.cX0 i 0 ^ 2 + spec.cX0 i 2 ^ 2
        | 2, 2 => spec.cX0 i 0 ^ 2 + spec.cX0 i 2 ^ 2
        | 1, 1 => spec.cX0 i 1 ^ 2 + spec.cX0 i 3 ^ 2
        | 3, 3 => spec.cX0 i 1 ^ 2 + spec.cX0 i 3 ^ 2
        | 0, 2 => spec.cX0 i 0 ^ 2 - spec.cX0 i 2 ^ 2
        | 2, 0 => spec.cX0 i 0 ^ 2 - spec.cX0 i 2 ^ 2
        | 1, 3 => spec.cX0 i 1 ^ 2 - spec.cX0 i 3 ^ 2
        | 3, 1 => spec.cX0 i 1 ^ 2 - spec.cX0 i 3 ^ 2
        | _, _ => 0
      else 0 := by
  let _ : DecidableEq R := Classical.decEq R
  rw [realCorr_apply]
  have h := spec.realCorr_mix_eval (spec.cX0 i) (spec.cX0 j)
    (fun k ↦ Sum.inl (k, i)) (fun l ↦ Sum.inl (l, j)) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun k l ↦ by simp) μ ν
  change ∫ ω, tessarinePart μ (mixTessarine (spec.cX0 i 0) (spec.cX0 i 1) (spec.cX0 i 2)
      (spec.cX0 i 3) (fun k ↦ ω (Sum.inl (k, i)))) *
      tessarinePart ν (mixTessarine (spec.cX0 j 0) (spec.cX0 j 1) (spec.cX0 j 2)
      (spec.cX0 j 3) (fun l ↦ ω (Sum.inl (l, j))))
    ∂(canonicalMeasure spec.prob) = _
  rw [h]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, sum_mix_coeff_mul, sq]
    fin_cases μ <;> fin_cases ν <;> rfl
  · have hne : ((Sum.inl (0, i) : CoinIdx R ι) ≠ Sum.inl (0, j)) := by simp [hij]
    rw [ite_eq_right hne]
    simp [hij]

/-- Real correlation pattern of `vVec r t` against `vVec r s`. -/
theorem realCorr_vVec {R ι : Type*} [DecidableEq ι]
    (spec : CanonicalSensorSpec R ι) (r : R) (t s : ℕ)
    (μ ν : Fin 4) (i j : ι) :
    realCorr (canonicalMeasure spec.prob)
      (fun ω ↦ realVec (spec.vVec r t ω)) (fun ω ↦ realVec (spec.vVec r s ω)) (μ, i) (ν, j) =
      if t = s ∧ i = j then
        match μ.val, ν.val with
        | 0, 0 => spec.cV r i 0 ^ 2 + spec.cV r i 2 ^ 2
        | 2, 2 => spec.cV r i 0 ^ 2 + spec.cV r i 2 ^ 2
        | 1, 1 => spec.cV r i 1 ^ 2 + spec.cV r i 3 ^ 2
        | 3, 3 => spec.cV r i 1 ^ 2 + spec.cV r i 3 ^ 2
        | 0, 2 => spec.cV r i 0 ^ 2 - spec.cV r i 2 ^ 2
        | 2, 0 => spec.cV r i 0 ^ 2 - spec.cV r i 2 ^ 2
        | 1, 3 => spec.cV r i 1 ^ 2 - spec.cV r i 3 ^ 2
        | 3, 1 => spec.cV r i 1 ^ 2 - spec.cV r i 3 ^ 2
        | _, _ => 0
      else 0 := by
  let _ : DecidableEq R := Classical.decEq R
  rw [realCorr_apply]
  have h := spec.realCorr_mix_eval (spec.cV r i) (spec.cV r j)
    (fun k ↦ Sum.inr (Sum.inr (Sum.inl (r, t, k, i))))
    (fun l ↦ Sum.inr (Sum.inr (Sum.inl (r, s, l, j))))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun k l ↦ by simp [and_left_comm]) μ ν
  change ∫ ω, tessarinePart μ (mixTessarine (spec.cV r i 0) (spec.cV r i 1) (spec.cV r i 2)
      (spec.cV r i 3) (fun k ↦ ω (Sum.inr (Sum.inr (Sum.inl (r, t, k, i)))))) *
      tessarinePart ν (mixTessarine (spec.cV r j 0) (spec.cV r j 1) (spec.cV r j 2)
      (spec.cV r j 3) (fun l ↦ ω (Sum.inr (Sum.inr (Sum.inl (r, s, l, j))))))
    ∂(canonicalMeasure spec.prob) = _
  rw [h]
  by_cases hti : t = s ∧ i = j
  · rcases hti with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, sum_mix_coeff_mul, sq]
    fin_cases μ <;> fin_cases ν <;> rfl
  · have hne : ((Sum.inr (Sum.inr (Sum.inl (r, t, 0, i))) : CoinIdx R ι) ≠
        Sum.inr (Sum.inr (Sum.inl (r, s, 0, j)))) := by simp [hti]
    rw [ite_eq_right hne]
    simp [hti]

private lemma pseudoCorr_augVec_u_v_eq {R ι : Type*} [Fintype R]
    [Fintype ι] [DecidableEq ι] (spec : CanonicalSensorSpec R ι) (r : R) (t s : ℕ) :
    pseudoCorr (canonicalMeasure spec.prob)
      (fun ω ↦ augVec (spec.uVec t ω)) (fun ω ↦ augVec (spec.vVec r s ω)) =
      (algebraMap ℝ Tessarine (spec.alpha r) •
        (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine)) *
        pseudoCorr (canonicalMeasure spec.prob)
          (fun ω ↦ augVec (spec.vVec r t ω)) (fun ω ↦ augVec (spec.vVec r s ω)) := by
  classical
  have hrew_t : (fun ω ↦ augVec (spec.uVec t ω)) =
      fun ω ↦ augVec (spec.u0Vec t ω) +
        ∑ r' : R, (algebraMap ℝ Tessarine (spec.alpha r') •
          (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine)) *ᵥ
          augVec (spec.vVec r' t ω) := funext (spec.augVec_uVec_eq t)
  have hsumL2_t := spec.isL2_sum_vVec_sub Finset.univ t
  rw [hrew_t, pseudoCorr_add_left (spec.u0Vec_L2 t).augVec hsumL2_t (spec.vVec_L2 r s).augVec,
    spec.pseudoCorr_augVec_u0_v_zero r t s, zero_add]
  have herase : (fun ω ↦ ∑ r' : R,
      (algebraMap ℝ Tessarine (spec.alpha r') •
        (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine)) *ᵥ
        augVec (spec.vVec r' t ω)) =
      fun ω ↦ ((algebraMap ℝ Tessarine (spec.alpha r) •
        (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine)) *ᵥ
        augVec (spec.vVec r t ω)) +
        ∑ r' ∈ Finset.univ.erase r,
          (algebraMap ℝ Tessarine (spec.alpha r') •
            (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine)) *ᵥ
            augVec (spec.vVec r' t ω) := by
    funext ω; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  have hrem_zero : ∀ (S : Finset R), r ∉ S →
      pseudoCorr (canonicalMeasure spec.prob)
        (fun ω ↦ ∑ r' ∈ S,
          (algebraMap ℝ Tessarine (spec.alpha r') •
            (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine)) *ᵥ
            augVec (spec.vVec r' t ω))
        (fun ω ↦ augVec (spec.vVec r s ω)) = 0 := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      refine Matrix.ext fun p q ↦ ?_
      simp [pseudoCorr_apply]
    | @insert r' S hr'S ih =>
      intro hr_mem
      have hr'_ne : r' ≠ r := fun heq ↦ hr_mem (heq ▸ Finset.mem_insert_self r' S)
      have hr_notS : r ∉ S := fun hm ↦ hr_mem (Finset.mem_insert_of_mem hm)
      have ih0 := ih hr_notS
      have hr'L2 : IsL2 (canonicalMeasure spec.prob)
          (fun ω ↦ (algebraMap ℝ Tessarine (spec.alpha r') •
            (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine)) *ᵥ
            augVec (spec.vVec r' t ω)) :=
        (spec.vVec_L2 r' t).augVec.mulVec _
      simp_rw [Finset.sum_insert hr'S]
      change pseudoCorr (canonicalMeasure spec.prob)
        (fun ω ↦ ((algebraMap ℝ Tessarine (spec.alpha r') •
            (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine)) *ᵥ
            augVec (spec.vVec r' t ω)) + _) _ = 0
      rw [pseudoCorr_add_left hr'L2 (spec.isL2_sum_vVec_sub S t) (spec.vVec_L2 r s).augVec,
        pseudoCorr_mulVec_left _ (spec.vVec_L2 r' t).augVec (spec.vVec_L2 r s).augVec,
        spec.pseudoCorr_augVec_v_v_zero_of_ne r' r t s (Or.inl hr'_ne),
        Matrix.mul_zero, ih0, add_zero]
  rw [herase, pseudoCorr_add_left ((spec.vVec_L2 r t).augVec.mulVec _)
      (spec.isL2_sum_vVec_sub (Finset.univ.erase r) t) (spec.vVec_L2 r s).augVec,
    pseudoCorr_mulVec_left _ (spec.vVec_L2 r t).augVec (spec.vVec_L2 r s).augVec,
    hrem_zero (Finset.univ.erase r) (Finset.notMem_erase r _), add_zero]

private lemma pseudoCorr_uVec_blockDiag_of {R ι : Type*} [Fintype R] [Finite ι]
    (spec : CanonicalSensorSpec R ι) (t s : ℕ) (a b : Fin 4) (i j : ι)
    (hu0 : pseudoCorr (canonicalMeasure spec.prob)
      (fun ω ↦ augVec (spec.u0Vec t ω)) (fun ω ↦ augVec (spec.u0Vec s ω)) (a, i) (b, j) = 0)
    (huv : ∀ r, pseudoCorr (canonicalMeasure spec.prob)
      (fun ω ↦ augVec (spec.uVec t ω)) (fun ω ↦ augVec (spec.vVec r s ω)) (a, i) (b, j) = 0) :
    pseudoCorr (canonicalMeasure spec.prob)
      (fun ω ↦ augVec (spec.uVec t ω)) (fun ω ↦ augVec (spec.uVec s ω)) (a, i) (b, j) = 0 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hstar : ∀ x : ℝ, star (algebraMap ℝ Tessarine x) = algebraMap ℝ Tessarine x := fun x ↦ by
    simp [algebraMap_eq_mkTessarine]
  have hrew_s : (fun ω ↦ augVec (spec.uVec s ω)) =
      fun ω ↦ augVec (spec.u0Vec s ω) +
        ∑ r : R, (algebraMap ℝ Tessarine (spec.alpha r) •
          (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine)) *ᵥ
          augVec (spec.vVec r s ω) := funext (spec.augVec_uVec_eq s)
  have hrew_t : (fun ω ↦ augVec (spec.uVec t ω)) =
      fun ω ↦ augVec (spec.u0Vec t ω) +
        ∑ r : R, (algebraMap ℝ Tessarine (spec.alpha r) •
          (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine)) *ᵥ
          augVec (spec.vVec r t ω) := funext (spec.augVec_uVec_eq t)
  have hsumL2_s := spec.isL2_sum_vVec_sub Finset.univ s
  have hsumL2_t := spec.isL2_sum_vVec_sub Finset.univ t
  rw [hrew_s, pseudoCorr_add_right (spec.uVec_L2 t).augVec (spec.u0Vec_L2 s).augVec hsumL2_s,
    Matrix.add_apply]
  have h1 : pseudoCorr (canonicalMeasure spec.prob)
      (fun ω ↦ augVec (spec.uVec t ω)) (fun ω ↦ augVec (spec.u0Vec s ω)) (a, i) (b, j) = 0 := by
    rw [hrew_t, pseudoCorr_add_left (spec.u0Vec_L2 t).augVec hsumL2_t (spec.u0Vec_L2 s).augVec,
      spec.pseudoCorr_sum_vVec_left t (spec.u0Vec_L2 s).augVec (fun r ↦ by
        rw [← pseudoCorr_conjTranspose (spec.u0Vec_L2 s).augVec (spec.vVec_L2 r t).augVec,
          spec.pseudoCorr_augVec_u0_v_zero r s t, Matrix.conjTranspose_zero]),
      add_zero]
    exact hu0
  have h2 : ∀ S : Finset R,
      pseudoCorr (canonicalMeasure spec.prob) (fun ω ↦ augVec (spec.uVec t ω))
        (fun ω ↦ ∑ r ∈ S,
          (algebraMap ℝ Tessarine (spec.alpha r) •
            (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine)) *ᵥ
            augVec (spec.vVec r s ω)) (a, i) (b, j) = 0 := by
    intro S
    induction S using Finset.induction with
    | empty => simp [pseudoCorr_apply]
    | @insert r S hrS ih =>
      have hrL2 : IsL2 (canonicalMeasure spec.prob)
          (fun ω ↦ (algebraMap ℝ Tessarine (spec.alpha r) •
            (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine)) *ᵥ
            augVec (spec.vVec r s ω)) := (spec.vVec_L2 r s).augVec.mulVec _
      simp_rw [Finset.sum_insert hrS]
      change pseudoCorr (canonicalMeasure spec.prob) (fun ω ↦ augVec (spec.uVec t ω))
        (fun ω ↦ ((algebraMap ℝ Tessarine (spec.alpha r) •
          (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine)) *ᵥ
          augVec (spec.vVec r s ω)) + _) (a, i) (b, j) = 0
      rw [pseudoCorr_add_right (spec.uVec_L2 t).augVec hrL2 (spec.isL2_sum_vVec_sub S s),
        pseudoCorr_mulVec_right _ (spec.uVec_L2 t).augVec (spec.vVec_L2 r s).augVec,
        Matrix.add_apply, ih, add_zero, Matrix.conjTranspose_smul, hstar,
        Matrix.conjTranspose_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
        huv r, smul_zero]
  rw [h1, h2 Finset.univ, add_zero]

/-- Cross `𝕋_2`-properness criterion for `(x0, u, v^{(r)})` on `CanonicalSensorSpec`:
whenever `c₀² - c₂² = c₁² - c₃²` for `cX0`, `cU0`, and every `cV r`, `x0` is `𝕋_2`-proper,
`v^{(r)}` is `𝕋_2`-proper, `u` is `𝕋_2`-proper, and `(u, v^{(r)})` is cross `𝕋_2`-proper. -/
theorem proper_T2_of_sq_sub_eq {R ι : Type*} [Fintype R] [DecidableEq R]
    [Fintype ι] [DecidableEq ι] (spec : CanonicalSensorSpec R ι)
    (hX0 : ∀ i, spec.cX0 i 0 ^ 2 - spec.cX0 i 2 ^ 2 = spec.cX0 i 1 ^ 2 - spec.cX0 i 3 ^ 2)
    (hU0 : ∀ i, spec.cU0 i 0 ^ 2 - spec.cU0 i 2 ^ 2 = spec.cU0 i 1 ^ 2 - spec.cU0 i 3 ^ 2)
    (hV : ∀ r i, spec.cV r i 0 ^ 2 - spec.cV r i 2 ^ 2 = spec.cV r i 1 ^ 2 - spec.cV r i 3 ^ 2) :
    IsT2Proper (canonicalMeasure spec.prob) (fun _ : Unit ↦ spec.toModel.x0) ∧
    IsT2Proper (canonicalMeasure spec.prob) spec.toModel.u ∧
    (∀ r, IsT2Proper (canonicalMeasure spec.prob) (spec.toModel.v r)) ∧
    (∀ r, IsCrossT2Proper (canonicalMeasure spec.prob) spec.toModel.u (spec.toModel.v r)) := by
  have hx0_prop : IsT2Proper (canonicalMeasure spec.prob) (fun _ : Unit ↦ spec.x0Vec) := by
    refine isCrossT2Proper_of_realCorr_pattern (fun _ ↦ spec.x0Vec_L2) (fun _ ↦ spec.x0Vec_L2)
      (fun _ _ ↦ Matrix.diagonal fun i ↦ spec.cX0 i 0 ^ 2 + spec.cX0 i 2 ^ 2)
      (fun _ _ ↦ Matrix.diagonal fun i ↦ spec.cX0 i 1 ^ 2 + spec.cX0 i 3 ^ 2)
      (fun _ _ ↦ Matrix.diagonal fun i ↦ spec.cX0 i 0 ^ 2 - spec.cX0 i 2 ^ 2) ?_
    intro _ _ μ ν i j
    rw [spec.realCorr_x0Vec μ ν i j]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Matrix.diagonal_apply_eq, ← hX0 i]
      fin_cases μ <;> fin_cases ν <;> rfl
    · simp only [hij, ↓reduceIte, Matrix.diagonal_apply_ne _ hij]
      fin_cases μ <;> fin_cases ν <;> rfl
  have hv_prop : ∀ r, IsT2Proper (canonicalMeasure spec.prob) (spec.vVec r) := fun r ↦ by
    refine isCrossT2Proper_of_realCorr_pattern (spec.vVec_L2 r) (spec.vVec_L2 r)
      (fun t s ↦ if t = s then Matrix.diagonal fun i ↦ spec.cV r i 0 ^ 2 + spec.cV r i 2 ^ 2 else 0)
      (fun t s ↦ if t = s then Matrix.diagonal fun i ↦ spec.cV r i 1 ^ 2 + spec.cV r i 3 ^ 2 else 0)
      (fun t s ↦ if t = s then Matrix.diagonal fun i ↦ spec.cV r i 0 ^ 2 - spec.cV r i 2 ^ 2 else 0)
      ?_
    intro t s μ ν i j
    rw [spec.realCorr_vVec r t s μ ν i j]
    by_cases hts : t = s
    · subst hts
      by_cases hij : i = j
      · subst hij
        simp only [and_self, ↓reduceIte, Matrix.diagonal_apply_eq, ← hV r i]
        fin_cases μ <;> fin_cases ν <;> rfl
      · simp only [hij, and_false, ↓reduceIte, Matrix.diagonal_apply_ne _ hij]
        fin_cases μ <;> fin_cases ν <;> rfl
    · simp only [hts, false_and, ↓reduceIte, Matrix.zero_apply]
      fin_cases μ <;> fin_cases ν <;> rfl
  have hu0_prop : IsT2Proper (canonicalMeasure spec.prob) spec.u0Vec := by
    refine isCrossT2Proper_of_realCorr_pattern spec.u0Vec_L2 spec.u0Vec_L2
      (fun t s ↦ if t = s then Matrix.diagonal fun i ↦ spec.cU0 i 0 ^ 2 + spec.cU0 i 2 ^ 2 else 0)
      (fun t s ↦ if t = s then Matrix.diagonal fun i ↦ spec.cU0 i 1 ^ 2 + spec.cU0 i 3 ^ 2 else 0)
      (fun t s ↦ if t = s then Matrix.diagonal fun i ↦ spec.cU0 i 0 ^ 2 - spec.cU0 i 2 ^ 2 else 0)
      ?_
    intro t s μ ν i j
    have h := spec.realCorr_mix_eval (spec.cU0 i) (spec.cU0 j)
      (fun k ↦ Sum.inr (Sum.inl (t, k, i))) (fun l ↦ Sum.inr (Sum.inl (s, l, j)))
      (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun k l ↦ by simp [and_left_comm]) μ ν
    have hlhs : realCorr (canonicalMeasure spec.prob)
        (fun ω ↦ realVec (spec.u0Vec t ω)) (fun ω ↦ realVec (spec.u0Vec s ω)) (μ, i) (ν, j) =
        ∫ ω, tessarinePart μ (mixTessarine (spec.cU0 i 0) (spec.cU0 i 1) (spec.cU0 i 2)
          (spec.cU0 i 3) (fun k ↦ ω (Sum.inr (Sum.inl (t, k, i))))) *
          tessarinePart ν (mixTessarine (spec.cU0 j 0) (spec.cU0 j 1) (spec.cU0 j 2)
          (spec.cU0 j 3) (fun l ↦ ω (Sum.inr (Sum.inl (s, l, j)))))
          ∂(canonicalMeasure spec.prob) := rfl
    rw [hlhs, h]
    by_cases hts : t = s
    · subst hts
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Matrix.diagonal_apply_eq, sum_mix_coeff_mul, ← sq, ← hU0 i]
        fin_cases μ <;> fin_cases ν <;> rfl
      · have hne : ((Sum.inr (Sum.inl (t, 0, i)) : CoinIdx R ι) ≠ Sum.inr (Sum.inl (t, 0, j))) := by
          simp [hij]
        simp only [↓reduceIte, Matrix.diagonal_apply_ne _ hij]
        rw [ite_eq_right hne]
        fin_cases μ <;> fin_cases ν <;> rfl
    · have hne : ((Sum.inr (Sum.inl (t, 0, i)) : CoinIdx R ι) ≠ Sum.inr (Sum.inl (s, 0, j))) := by
        simp [hts]
      simp only [hts, ↓reduceIte, Matrix.zero_apply]
      rw [ite_eq_right hne]
      fin_cases μ <;> fin_cases ν <;> rfl
  have huv_prop : ∀ r, IsCrossT2Proper (canonicalMeasure spec.prob) spec.uVec (spec.vVec r) :=
    fun r ↦ by
      rw [isCrossT2Proper_iff_augVec_blockDiag spec.uVec_L2 (spec.vVec_L2 r)]
      intro t s a b i j hab
      rw [spec.pseudoCorr_augVec_u_v_eq r t s, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
        (isT2Proper_iff_augVec_blockDiag (spec.vVec_L2 r)).1 (hv_prop r) t s a b i j hab,
        smul_zero]
  have hu_prop : IsT2Proper (canonicalMeasure spec.prob) spec.uVec := by
    rw [isT2Proper_iff_augVec_blockDiag spec.uVec_L2]
    intro t s a b i j hab
    exact spec.pseudoCorr_uVec_blockDiag_of t s a b i j
      ((isT2Proper_iff_augVec_blockDiag spec.u0Vec_L2).1 hu0_prop t s a b i j hab)
      (fun r ↦ (isCrossT2Proper_iff_augVec_blockDiag spec.uVec_L2 (spec.vVec_L2 r)).1
        (huv_prop r) t s a b i j hab)
  exact ⟨hx0_prop, hu_prop, hv_prop, huv_prop⟩

/-- Cross `𝕋_1`-properness criterion for `(x0, u, v^{(r)})` on `CanonicalSensorSpec`:
whenever `c₀ = c₁` and `c₂ = c₃` for `cX0`, `cU0`, and every `cV r`, `x0` is `𝕋_1`-proper,
`v^{(r)}` is `𝕋_1`-proper, `u` is `𝕋_1`-proper, and `(u, v^{(r)})` is cross `𝕋_1`-proper. -/
theorem proper_T1_of_eq {R ι : Type*} [Fintype R] [DecidableEq R]
    [Fintype ι] [DecidableEq ι] (spec : CanonicalSensorSpec R ι)
    (hX0 : ∀ i, spec.cX0 i 0 = spec.cX0 i 1 ∧ spec.cX0 i 2 = spec.cX0 i 3)
    (hU0 : ∀ i, spec.cU0 i 0 = spec.cU0 i 1 ∧ spec.cU0 i 2 = spec.cU0 i 3)
    (hV : ∀ r i, spec.cV r i 0 = spec.cV r i 1 ∧ spec.cV r i 2 = spec.cV r i 3) :
    IsT1Proper (canonicalMeasure spec.prob) (fun _ : Unit ↦ spec.toModel.x0) ∧
    IsT1Proper (canonicalMeasure spec.prob) spec.toModel.u ∧
    (∀ r, IsT1Proper (canonicalMeasure spec.prob) (spec.toModel.v r)) ∧
    (∀ r, IsCrossT1Proper (canonicalMeasure spec.prob) spec.toModel.u (spec.toModel.v r)) := by
  have hx0_prop : IsT1Proper (canonicalMeasure spec.prob) (fun _ : Unit ↦ spec.x0Vec) := by
    refine isCrossT1Proper_of_realCorr_pattern (fun _ ↦ spec.x0Vec_L2) (fun _ ↦ spec.x0Vec_L2)
      (fun _ _ ↦ Matrix.diagonal fun i ↦ spec.cX0 i 0 ^ 2 + spec.cX0 i 2 ^ 2)
      (fun _ _ ↦ Matrix.diagonal fun i ↦ spec.cX0 i 0 ^ 2 - spec.cX0 i 2 ^ 2) ?_
    intro _ _ μ ν i j
    rw [spec.realCorr_x0Vec μ ν i j]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Matrix.diagonal_apply_eq, ← (hX0 i).1, ← (hX0 i).2]
      fin_cases μ <;> fin_cases ν <;> rfl
    · simp only [hij, ↓reduceIte, Matrix.diagonal_apply_ne _ hij]
      fin_cases μ <;> fin_cases ν <;> rfl
  have hv_prop : ∀ r, IsT1Proper (canonicalMeasure spec.prob) (spec.vVec r) := fun r ↦ by
    refine isCrossT1Proper_of_realCorr_pattern (spec.vVec_L2 r) (spec.vVec_L2 r)
      (fun t s ↦ if t = s then Matrix.diagonal fun i ↦ spec.cV r i 0 ^ 2 + spec.cV r i 2 ^ 2 else 0)
      (fun t s ↦ if t = s then Matrix.diagonal fun i ↦ spec.cV r i 0 ^ 2 - spec.cV r i 2 ^ 2 else 0)
      ?_
    intro t s μ ν i j
    rw [spec.realCorr_vVec r t s μ ν i j]
    by_cases hts : t = s
    · subst hts
      by_cases hij : i = j
      · subst hij
        simp only [and_self, ↓reduceIte, Matrix.diagonal_apply_eq, ← (hV r i).1, ← (hV r i).2]
        fin_cases μ <;> fin_cases ν <;> rfl
      · simp only [hij, and_false, ↓reduceIte, Matrix.diagonal_apply_ne _ hij]
        fin_cases μ <;> fin_cases ν <;> rfl
    · simp only [hts, false_and, ↓reduceIte, Matrix.zero_apply]
      fin_cases μ <;> fin_cases ν <;> rfl
  have hu0_prop : IsT1Proper (canonicalMeasure spec.prob) spec.u0Vec := by
    refine isCrossT1Proper_of_realCorr_pattern spec.u0Vec_L2 spec.u0Vec_L2
      (fun t s ↦ if t = s then Matrix.diagonal fun i ↦ spec.cU0 i 0 ^ 2 + spec.cU0 i 2 ^ 2 else 0)
      (fun t s ↦ if t = s then Matrix.diagonal fun i ↦ spec.cU0 i 0 ^ 2 - spec.cU0 i 2 ^ 2 else 0)
      ?_
    intro t s μ ν i j
    have h := spec.realCorr_mix_eval (spec.cU0 i) (spec.cU0 j)
      (fun k ↦ Sum.inr (Sum.inl (t, k, i))) (fun l ↦ Sum.inr (Sum.inl (s, l, j)))
      (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun k l ↦ by simp [and_left_comm]) μ ν
    have hlhs : realCorr (canonicalMeasure spec.prob)
        (fun ω ↦ realVec (spec.u0Vec t ω)) (fun ω ↦ realVec (spec.u0Vec s ω)) (μ, i) (ν, j) =
        ∫ ω, tessarinePart μ (mixTessarine (spec.cU0 i 0) (spec.cU0 i 1) (spec.cU0 i 2)
          (spec.cU0 i 3) (fun k ↦ ω (Sum.inr (Sum.inl (t, k, i))))) *
          tessarinePart ν (mixTessarine (spec.cU0 j 0) (spec.cU0 j 1) (spec.cU0 j 2)
          (spec.cU0 j 3) (fun l ↦ ω (Sum.inr (Sum.inl (s, l, j)))))
          ∂(canonicalMeasure spec.prob) := rfl
    rw [hlhs, h]
    by_cases hts : t = s
    · subst hts
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Matrix.diagonal_apply_eq, sum_mix_coeff_mul, ← sq,
          ← (hU0 i).1, ← (hU0 i).2]
        fin_cases μ <;> fin_cases ν <;> rfl
      · have hne : ((Sum.inr (Sum.inl (t, 0, i)) : CoinIdx R ι) ≠ Sum.inr (Sum.inl (t, 0, j))) := by
          simp [hij]
        simp only [↓reduceIte, Matrix.diagonal_apply_ne _ hij]
        rw [ite_eq_right hne]
        fin_cases μ <;> fin_cases ν <;> rfl
    · have hne : ((Sum.inr (Sum.inl (t, 0, i)) : CoinIdx R ι) ≠ Sum.inr (Sum.inl (s, 0, j))) := by
        simp [hts]
      simp only [hts, ↓reduceIte, Matrix.zero_apply]
      rw [ite_eq_right hne]
      fin_cases μ <;> fin_cases ν <;> rfl
  have huv_prop : ∀ r, IsCrossT1Proper (canonicalMeasure spec.prob) spec.uVec (spec.vVec r) :=
    fun r ↦ by
      rw [isCrossT1Proper_iff_augVec_blockDiag spec.uVec_L2 (spec.vVec_L2 r)]
      intro t s a b i j hab
      rw [spec.pseudoCorr_augVec_u_v_eq r t s, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
        (isT1Proper_iff_augVec_blockDiag (spec.vVec_L2 r)).1 (hv_prop r) t s a b i j hab,
        smul_zero]
  have hu_prop : IsT1Proper (canonicalMeasure spec.prob) spec.uVec := by
    rw [isT1Proper_iff_augVec_blockDiag spec.uVec_L2]
    intro t s a b i j hab
    exact spec.pseudoCorr_uVec_blockDiag_of t s a b i j
      ((isT1Proper_iff_augVec_blockDiag spec.u0Vec_L2).1 hu0_prop t s a b i j hab)
      (fun r ↦ (isCrossT1Proper_iff_augVec_blockDiag spec.uVec_L2 (spec.vVec_L2 r)).1
        (huv_prop r) t s a b i j hab)
  exact ⟨hx0_prop, hu_prop, hv_prop, huv_prop⟩

/-- When each sensor noise `v^{(r)}(t)` has isotropic real covariance `s_r² I_{4n}` (`cV r i` equal
to `(s_r / √2, s_r / √2, s_r / √2, s_r / √2)`), `R⃗(t) = diag(4 s_r² I_{4n})`. -/
theorem matVecR_eq_diagonal_of_isotropic {R ι : Type*} [Fintype R] [DecidableEq R]
    [Fintype ι] [DecidableEq ι] (spec : CanonicalSensorSpec R ι) (sig : R → ℝ)
    (hcV : ∀ r i μ, spec.cV r i μ = sig r / Real.sqrt 2) (t : ℕ) :
    spec.toModel.matVecR t =
      Matrix.diagonal fun p : R × Fin 4 × ι ↦ algebraMap ℝ Tessarine (4 * sig p.1 ^ 2) := by
  refine Matrix.ext fun ⟨r₁, a, i⟩ ⟨r₂, b, j⟩ ↦ ?_
  by_cases hr : r₁ = r₂
  · subst hr
    have hdiag_real : realCorr (canonicalMeasure spec.prob)
        (fun ω ↦ realVec (spec.vVec r₁ t ω)) (fun ω ↦ realVec (spec.vVec r₁ t ω)) =
        sig r₁ ^ 2 • (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) ℝ) := by
      refine Matrix.ext fun ⟨μ, i'⟩ ⟨ν, j'⟩ ↦ ?_
      rw [spec.realCorr_vVec r₁ t t μ ν i' j']
      have hsum : (sig r₁ / Real.sqrt 2) ^ 2 + (sig r₁ / Real.sqrt 2) ^ 2 = sig r₁ ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      have hsub : (sig r₁ / Real.sqrt 2) ^ 2 - (sig r₁ / Real.sqrt 2) ^ 2 = 0 := sub_self _
      by_cases hij : i' = j'
      · subst hij
        simp only [and_self, ↓reduceIte, hcV, hsum, hsub, Matrix.smul_apply, smul_eq_mul]
        fin_cases μ <;> fin_cases ν <;> simp
      · simp [hij, Matrix.one_apply_ne
          (show (μ, i') ≠ (ν, j') from fun h ↦ hij (Prod.ext_iff.mp h).2)]
    have haug : pseudoCorr (canonicalMeasure spec.prob)
        (fun ω ↦ augVec (spec.vVec r₁ t ω)) (fun ω ↦ augVec (spec.vVec r₁ t ω)) =
        algebraMap ℝ Tessarine (4 * sig r₁ ^ 2) •
          (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine) := by
      rw [pseudoCorr_augVec_eq_realCorr (spec.vVec_L2 r₁ t) (spec.vVec_L2 r₁ t), hdiag_real]
      have hmap : ((sig r₁ ^ 2 • (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) ℝ)).map
          (algebraMap ℝ Tessarine)) =
          sig r₁ ^ 2 • (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine) := by
        refine Matrix.ext fun p q ↦ ?_
        by_cases h : p = q
        · subst h; simp [Algebra.algebraMap_eq_smul_one]
        · rw [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_ne h, smul_zero, map_zero,
            Matrix.smul_apply, Matrix.one_apply_ne h, smul_zero]
      rw [hmap, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, matT_mul_conjTranspose,
        smul_smul, Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
    have hentry : spec.toModel.matVecR t (r₁, a, i) (r₁, b, j) =
        pseudoCorr (canonicalMeasure spec.prob)
          (fun ω ↦ augVec (spec.vVec r₁ t ω)) (fun ω ↦ augVec (spec.vVec r₁ t ω)) (a, i) (b, j) :=
      rfl
    rw [hentry, haug]
    by_cases hab : (a, i) = (b, j)
    · rw [hab]; simp
    · have hne : (r₁, a, i) ≠ (r₁, b, j) := fun h ↦ hab (Prod.ext_iff.mp h).2
      simp [Matrix.one_apply_ne hab, Matrix.diagonal_apply_ne _ hne]
  · have hne : (r₁, a, i) ≠ (r₂, b, j) := fun h ↦ hr (Prod.ext_iff.mp h).1
    rw [Matrix.diagonal_apply_ne _ hne]
    change pseudoCorr (canonicalMeasure spec.prob)
        (fun ω ↦ augVec (spec.vVec r₁ t ω)) (fun ω ↦ augVec (spec.vVec r₂ t ω)) (a, i) (b, j) = 0
    simpa using congrArg (fun A ↦ A (a, i) (b, j))
      (spec.pseudoCorr_augVec_v_v_zero_of_ne r₁ r₂ t t (Or.inl hr))

/-- Cross-covariance entry formula `S⃗(t) ((a, i), (r, b, j))` when
`u(t) = u₀(t) + ∑_r α_r • v^{(r)}(t)`. -/
theorem matVecS_apply {R ι : Type*} [Fintype R] [DecidableEq R]
    [Fintype ι] [DecidableEq ι] (spec : CanonicalSensorSpec R ι) (t : ℕ)
    (a b : Fin 4) (r : R) (i j : ι) :
    spec.toModel.matVecS t (a, i) (r, b, j) =
      algebraMap ℝ Tessarine (spec.alpha r) *
        pseudoCorr (canonicalMeasure spec.prob)
          (fun ω ↦ augVec (spec.vVec r t ω)) (fun ω ↦ augVec (spec.vVec r t ω)) (a, i) (b, j) := by
  change pseudoCorr (canonicalMeasure spec.prob)
      (fun ω ↦ augVec (spec.uVec t ω)) (fun ω ↦ augVec (spec.vVec r t ω)) (a, i) (b, j) = _
  rw [spec.pseudoCorr_augVec_u_v_eq r t t, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
    smul_eq_mul]

/-- Transition matrices of `spec.toModel`. -/
@[simp]
theorem toModel_F {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (spec : CanonicalSensorSpec R ι) : spec.toModel.F = spec.F := by rfl

/-- Initial state vector of `spec.toModel`. -/
@[simp]
theorem toModel_x0 {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (spec : CanonicalSensorSpec R ι) : spec.toModel.x0 = spec.x0Vec := by rfl

/-- State noise process of `spec.toModel`. -/
@[simp]
theorem toModel_u {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (spec : CanonicalSensorSpec R ι) : spec.toModel.u = spec.uVec := by rfl

/-- Measurement noise process of `spec.toModel`. -/
@[simp]
theorem toModel_v {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (spec : CanonicalSensorSpec R ι) : spec.toModel.v = spec.vVec := by rfl

/-- Packet-dropout process of `spec.toModel`. -/
@[simp]
theorem toModel_gamma {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (spec : CanonicalSensorSpec R ι) : spec.toModel.gamma = spec.gammaVec := by rfl

/-- Reception probability parameters of `spec.toModel`. -/
@[simp]
theorem toModel_prob {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (spec : CanonicalSensorSpec R ι) : spec.toModel.prob = spec.prob := by rfl

/-- Coordinatewise evaluation of `spec.x0Vec`. -/
theorem x0Vec_apply {R ι : Type*} (spec : CanonicalSensorSpec R ι)
    (ω : CoinIdx R ι → ℝ) (i : ι) :
    spec.x0Vec ω i =
      mixTessarine (spec.cX0 i 0) (spec.cX0 i 1) (spec.cX0 i 2) (spec.cX0 i 3)
        (fun μ ↦ ω (Sum.inl (μ, i))) := by rfl

/-- Coordinatewise evaluation of `spec.u0Vec`. -/
theorem u0Vec_apply {R ι : Type*} (spec : CanonicalSensorSpec R ι) (t : ℕ)
    (ω : CoinIdx R ι → ℝ) (i : ι) :
    spec.u0Vec t ω i =
      mixTessarine (spec.cU0 i 0) (spec.cU0 i 1) (spec.cU0 i 2) (spec.cU0 i 3)
        (fun μ ↦ ω (Sum.inr (Sum.inl (t, μ, i)))) := by rfl

/-- Coordinatewise evaluation of `spec.vVec`. -/
theorem vVec_apply {R ι : Type*} (spec : CanonicalSensorSpec R ι) (r : R) (t : ℕ)
    (ω : CoinIdx R ι → ℝ) (i : ι) :
    spec.vVec r t ω i =
      mixTessarine (spec.cV r i 0) (spec.cV r i 1) (spec.cV r i 2) (spec.cV r i 3)
        (fun μ ↦ ω (Sum.inr (Sum.inr (Sum.inl (r, t, μ, i))))) := by rfl

/-- Coordinatewise evaluation of `spec.uVec`. -/
theorem uVec_apply {R ι : Type*} [Fintype R] (spec : CanonicalSensorSpec R ι) (t : ℕ)
    (ω : CoinIdx R ι → ℝ) (i : ι) :
    spec.uVec t ω i = spec.u0Vec t ω i + ∑ r : R, spec.alpha r • spec.vVec r t ω i := by rfl

/-- Coordinatewise evaluation of `spec.gammaVec`. -/
theorem gammaVec_apply {R ι : Type*} (spec : CanonicalSensorSpec R ι) (r : R) (t : ℕ)
    (ω : CoinIdx R ι → ℝ) (i : ι) :
    spec.gammaVec r t ω i =
      mkTessarine
        (ω (Sum.inr (Sum.inr (Sum.inr (r, t, 0, i)))))
        (ω (Sum.inr (Sum.inr (Sum.inr (r, t, 1, i)))))
        (ω (Sum.inr (Sum.inr (Sum.inr (r, t, 2, i)))))
        (ω (Sum.inr (Sum.inr (Sum.inr (r, t, 3, i))))) := by rfl

/-- Real correlation pattern of `u0Vec t` against `u0Vec s`. -/
theorem realCorr_u0Vec {R ι : Type*} [DecidableEq ι]
    (spec : CanonicalSensorSpec R ι) (t s : ℕ) (μ ν : Fin 4) (i j : ι) :
    realCorr (canonicalMeasure spec.prob)
      (fun ω ↦ realVec (spec.u0Vec t ω)) (fun ω ↦ realVec (spec.u0Vec s ω)) (μ, i) (ν, j) =
      if t = s ∧ i = j then
        match μ.val, ν.val with
        | 0, 0 => spec.cU0 i 0 ^ 2 + spec.cU0 i 2 ^ 2
        | 2, 2 => spec.cU0 i 0 ^ 2 + spec.cU0 i 2 ^ 2
        | 1, 1 => spec.cU0 i 1 ^ 2 + spec.cU0 i 3 ^ 2
        | 3, 3 => spec.cU0 i 1 ^ 2 + spec.cU0 i 3 ^ 2
        | 0, 2 => spec.cU0 i 0 ^ 2 - spec.cU0 i 2 ^ 2
        | 2, 0 => spec.cU0 i 0 ^ 2 - spec.cU0 i 2 ^ 2
        | 1, 3 => spec.cU0 i 1 ^ 2 - spec.cU0 i 3 ^ 2
        | 3, 1 => spec.cU0 i 1 ^ 2 - spec.cU0 i 3 ^ 2
        | _, _ => 0
      else 0 := by
  let _ : DecidableEq R := Classical.decEq R
  rw [realCorr_apply]
  have h := spec.realCorr_mix_eval (spec.cU0 i) (spec.cU0 j)
    (fun k ↦ Sum.inr (Sum.inl (t, k, i)))
    (fun l ↦ Sum.inr (Sum.inl (s, l, j)))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun k l ↦ by simp [and_left_comm]) μ ν
  change ∫ ω, tessarinePart μ (mixTessarine (spec.cU0 i 0) (spec.cU0 i 1) (spec.cU0 i 2)
      (spec.cU0 i 3) (fun k ↦ ω (Sum.inr (Sum.inl (t, k, i))))) *
      tessarinePart ν (mixTessarine (spec.cU0 j 0) (spec.cU0 j 1) (spec.cU0 j 2)
      (spec.cU0 j 3) (fun l ↦ ω (Sum.inr (Sum.inl (s, l, j)))))
    ∂(canonicalMeasure spec.prob) = _
  rw [h]
  by_cases hti : t = s ∧ i = j
  · rcases hti with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, sum_mix_coeff_mul, sq]
    fin_cases μ <;> fin_cases ν <;> rfl
  · have hne : ((Sum.inr (Sum.inl (t, 0, i)) : CoinIdx R ι) ≠
        Sum.inr (Sum.inl (s, 0, j))) := by simp [hti]
    rw [ite_eq_right hne]
    simp [hti]

end CanonicalSensorSpec

/-- Unfolding formula for `mixTessarine`. -/
theorem mixTessarine_def (c0 c1 c2 c3 : ℝ) (ξ : Fin 4 → ℝ) :
    mixTessarine c0 c1 c2 c3 ξ =
      mkTessarine (c0 * ξ 0 + c2 * ξ 2) (c1 * ξ 1 + c3 * ξ 3)
        (c0 * ξ 0 - c2 * ξ 2) (c1 * ξ 1 - c3 * ξ 3) := by rfl

end CanonicalRealization

end Papers.arxiv_2410_14378


