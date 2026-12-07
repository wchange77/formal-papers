module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Miretti, Giuseppe Caire, Sławomir
   Stańczak, "Robust mmWave/sub-THz multi-connectivity using minimal coordination and coarse
   synchronization", arXiv:2308.02324 (v1), https://arxiv.org/abs/2308.02324. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02324.Model

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Ergodic and Outage Capacity of the Intermittent Block Fading Channel

This module formalizes Section II.C of Miretti, Caire, and Stańczak (`arXiv:2308.02324v1`):

* `ergodicCapacity`: ergodic capacity `E[log (1 + α P)]` under partial or absent CSIT.
* `IsAdmissibleCSITPolicyAE`: almost-surely admissible partial-CSIT transmit covariance policies.
* `integral_prod_blockage_phase`: general Fubini decomposition over independent blockages and
  phases on any abstract probability space.
* `ergodicCapacity_eq_sSup_csit`, `ergodicCapacity_eq_sSup_csit_ae`, and
  `ergodicCapacity_eq_sSup_noCSIT`: optimality of constant scaled-identity transmission `P • I`
  under partial CSIT and without CSIT.
* `outageRate`, `outageRate_comp_activeCount`, `outageCapacity`, and `outageCapacity_eq_max`:
  general outage rate, discrete step-function reduction, and closed-form outage capacity.
* `ergodicCapacity_eq_integral_ccdf`, `outageCapacity_le_ergodicCapacity`, and
  `macrodiversity_outageCapacity_lower_bound`: layer-cake CCDF identity and macrodiversity bounds.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2308_02324

open Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ComplexOrder ENNReal ProbabilityTheory unitInterval

/-! ### Ergodic capacity and binomial representations -/

/-- Ergodic capacity `E[log (1 + α P)]` of the `L`-transmitter intermittent block fading channel
with blockage probability `p_B` and per-transmitter power constraint `P`. -/
noncomputable def ergodicCapacity (L : ℕ) (p_B : unitInterval) (P : ℝ) : ℝ :=
  ∫ b : Fin L → Bool, Real.log (1 + (activeCount b : ℝ) * P)
    ∂(Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B))

/-- Definitional characterization of `ergodicCapacity`. -/
theorem ergodicCapacity_def :
    ergodicCapacity = fun (L : ℕ) (p_B : unitInterval) (P : ℝ) ↦
      ∫ b : Fin L → Bool, Real.log (1 + (activeCount b : ℝ) * P)
        ∂(Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) := by rfl

/-- Evaluation formula for `ergodicCapacity`. -/
@[simp]
theorem ergodicCapacity_apply (L : ℕ) (p_B : unitInterval) (P : ℝ) :
    ergodicCapacity L p_B P =
      ∫ b : Fin L → Bool, Real.log (1 + (activeCount b : ℝ) * P)
        ∂(Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) := by rfl

private lemma iIndepFun_eval_pi_bernoulli (L : ℕ) (p_B : unitInterval) :
    iIndepFun (fun l (b : Fin L → Bool) ↦ b l)
      (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) :=
  iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

private lemma hasLaw_eval_pi_bernoulli (L : ℕ) (p_B : unitInterval) (l : Fin L) :
    HasLaw (fun b : Fin L → Bool ↦ b l) (Ber(false, true, p_B))
      (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) :=
  (measurePreserving_eval (fun _ : Fin L ↦ Ber(false, true, p_B)) l).hasLaw

/-- Binomial integral representation of `ergodicCapacity` using `α ~ Bin(L, 1 - p_B)`. -/
theorem ergodicCapacity_eq_binomial_integral (L : ℕ) (p_B : unitInterval) (P : ℝ) :
    ergodicCapacity L p_B P =
      ∫ k : ℕ, Real.log (1 + (k : ℝ) * P) ∂Bin(L, σ p_B) := by
  rw [ergodicCapacity_apply]
  have hBin : HasLaw (activeCount (L := L)) Bin(L, σ p_B)
      (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) := by
    simpa using hasLaw_activeCount_binomial
      (iIndepFun_eval_pi_bernoulli L p_B) (hasLaw_eval_pi_bernoulli L p_B)
  rw [← hBin.map_eq, integral_map hBin.aemeasurable Measurable.of_discrete.aestronglyMeasurable]

/-- Finite binomial sum representation of `ergodicCapacity`. -/
theorem ergodicCapacity_eq_sum_binomial (L : ℕ) (p_B : unitInterval) (P : ℝ) :
    ergodicCapacity L p_B P =
      ∑ k ∈ Finset.range (L + 1),
        (Nat.choose L k : ℝ) * (1 - (p_B : ℝ)) ^ k * (p_B : ℝ) ^ (L - k) *
          Real.log (1 + (k : ℝ) * P) := by
  rw [ergodicCapacity_apply, integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]
  let μ := Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)
  have hBin : HasLaw (activeCount (L := L)) Bin(L, σ p_B) μ := by
    simpa using hasLaw_activeCount_binomial
      (iIndepFun_eval_pi_bernoulli L p_B) (hasLaw_eval_pi_bernoulli L p_B)
  have hfib :
      ∑ b : Fin L → Bool, μ.real {b} * Real.log (1 + (activeCount b : ℝ) * P) =
        ∑ k ∈ Finset.range (L + 1),
          ∑ b ∈ Finset.univ.filter (fun b : Fin L → Bool ↦ activeCount b = k),
            μ.real {b} * Real.log (1 + (activeCount b : ℝ) * P) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := activeCount) (t := Finset.range (L + 1))]
    intro b _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (activeCount_le b))
  rw [hfib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm :
      ∑ b ∈ Finset.univ.filter (fun b : Fin L → Bool ↦ activeCount b = k),
        μ.real {b} * Real.log (1 + (activeCount b : ℝ) * P) =
        (∑ b ∈ Finset.univ.filter (fun b : Fin L → Bool ↦ activeCount b = k), μ.real {b}) *
          Real.log (1 + (k : ℝ) * P) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [hb]
  rw [hterm]
  congr 1
  have hpre : activeCount ⁻¹' ({k} : Set ℕ) =
      ⋃ b ∈ Finset.univ.filter (fun b : Fin L → Bool ↦ activeCount b = k),
        ({b} : Set (Fin L → Bool)) := by ext b; simp
  have hmeas : μ.real (activeCount ⁻¹' ({k} : Set ℕ)) =
      ∑ b ∈ Finset.univ.filter (fun b : Fin L → Bool ↦ activeCount b = k), μ.real {b} := by
    rw [hpre, measureReal_biUnion_finset (fun a _ b _ hab ↦ by simp [hab])
      fun _ _ ↦ measurableSet_singleton _]
  rw [← hmeas, Measure.real,
    ← Measure.map_apply_of_aemeasurable hBin.aemeasurable (measurableSet_singleton k),
    hBin.map_eq]
  change Bin(L, σ p_B).real {k} = _
  rw [binomial_real_singleton]
  simp only [unitInterval.coe_symm_eq, sub_sub_cancel]

/-- Expression of `ergodicCapacity` as the expectation over any independent Bernoulli blockage
vector on an abstract probability space. -/
theorem ergodicCapacity_eq_integral {L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {p_B : unitInterval} {β : Fin L → Ω → Bool} (hβ_ind : iIndepFun β Pr)
    (hβ_law : ∀ l, HasLaw (β l) Ber(false, true, p_B) Pr) (P : ℝ) :
    ergodicCapacity L p_B P =
      ∫ ω, Real.log (1 + (activeCount (fun l ↦ β l ω) : ℝ) * P) ∂Pr := by
  have : IsProbabilityMeasure Pr := hβ_ind.isProbabilityMeasure
  have hPi : HasLaw (fun ω l ↦ β l ω)
      (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) Pr := hβ_ind.hasLaw_pi hβ_law
  rw [ergodicCapacity_apply, ← hPi.map_eq,
    integral_map hPi.aemeasurable Measurable.of_discrete.aestronglyMeasurable]

/-- Nonnegativity of `ergodicCapacity` when the power constraint `P` is nonnegative. -/
theorem ergodicCapacity_nonneg {L : ℕ} {p_B : unitInterval} {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ ergodicCapacity L p_B P := by
  rw [ergodicCapacity_apply]
  exact integral_nonneg fun b ↦
    Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hP))

/-! ### Almost-surely admissible policies and joint law decomposition -/

/-- Almost-sure admissibility of a partial-CSIT transmit covariance policy under the product
blockage law `Ber(false, true, p_B)^L`. -/
def IsAdmissibleCSITPolicyAE {L : ℕ} (p_B : unitInterval) (Pmax : ℝ)
    (Q : (Fin L → Bool) → Matrix (Fin L) (Fin L) ℂ) : Prop :=
  ∀ᵐ b ∂(Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)),
    (Q b).PosSemidef ∧ ∀ l, (Q b l l).re ≤ Pmax

/-- Definitional characterization of `IsAdmissibleCSITPolicyAE`. -/
theorem isAdmissibleCSITPolicyAE_def {L : ℕ} (p_B : unitInterval) (Pmax : ℝ)
    (Q : (Fin L → Bool) → Matrix (Fin L) (Fin L) ℂ) :
    IsAdmissibleCSITPolicyAE p_B Pmax Q ↔
      ∀ᵐ b ∂(Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)),
        (Q b).PosSemidef ∧ ∀ l, (Q b l l).re ≤ Pmax := by rfl

/-- Every everywhere-admissible CSIT policy is almost-surely admissible. -/
theorem IsAdmissibleCSITPolicy.to_ae {L : ℕ} {p_B : unitInterval} {Pmax : ℝ}
    {Q : (Fin L → Bool) → Matrix (Fin L) (Fin L) ℂ} (hQ : IsAdmissibleCSITPolicy Pmax Q) :
    IsAdmissibleCSITPolicyAE p_B Pmax Q :=
  (isAdmissibleCSITPolicyAE_def p_B Pmax Q).mpr
    (Filter.Eventually.of_forall ((isAdmissibleCSITPolicy_def Pmax Q).mp hQ))

/-- Characterization of almost-sure admissibility on the finite blockage space `Fin L → Bool` as
validity on every state of nonzero probability. -/
theorem isAdmissibleCSITPolicyAE_iff_forall_ne_zero {L : ℕ} (p_B : unitInterval) (Pmax : ℝ)
    (Q : (Fin L → Bool) → Matrix (Fin L) (Fin L) ℂ) :
    IsAdmissibleCSITPolicyAE p_B Pmax Q ↔
      ∀ b : Fin L → Bool, (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) {b} ≠ 0 →
        (Q b).PosSemidef ∧ ∀ l, (Q b l l).re ≤ Pmax := by
  classical
  let μ := Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)
  rw [isAdmissibleCSITPolicyAE_def]
  change (∀ᵐ b ∂μ, (Q b).PosSemidef ∧ ∀ l, (Q b l l).re ≤ Pmax) ↔
    ∀ b : Fin L → Bool, μ {b} ≠ 0 → (Q b).PosSemidef ∧ ∀ l, (Q b l l).re ≤ Pmax
  rw [ae_iff]
  have hunion : {b : Fin L → Bool | ¬((Q b).PosSemidef ∧ ∀ l, (Q b l l).re ≤ Pmax)} =
      ⋃ b ∈ Finset.univ.filter (fun b ↦ ¬((Q b).PosSemidef ∧ ∀ l, (Q b l l).re ≤ Pmax)),
        ({b} : Set (Fin L → Bool)) := by ext b; simp
  constructor
  · intro h0 b hb; by_contra hnot
    have hsub :
        {b} ⊆ {x : Fin L → Bool | ¬((Q x).PosSemidef ∧ ∀ l, (Q x l l).re ≤ Pmax)} := by
      intro x hx; simpa [Set.mem_singleton_iff.mp hx] using hnot
    exact hb (measure_mono_null hsub h0)
  · intro h
    rw [hunion, measure_biUnion_finset (fun a _ b _ hab ↦ by simp [hab])
      fun _ _ ↦ measurableSet_singleton _]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    by_contra hne
    exact hb (h b hne)

/-- Joint law of independent blockage and phase vectors on an abstract probability space coincides
with `modelMeasure L p_B`. -/
theorem hasLaw_joint_blockage_phase {L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {p_B : unitInterval} {β : Fin L → Ω → Bool} {θ : Fin L → Ω → ℝ}
    (hβ_ind : iIndepFun β Pr) (hβ_law : ∀ l, HasLaw (β l) Ber(false, true, p_B) Pr)
    (hθ_ind : iIndepFun θ Pr) (hθ_law : ∀ l, HasLaw (θ l) phaseMeasure Pr)
    (h_ind : IndepFun (fun ω l ↦ β l ω) (fun ω l ↦ θ l ω) Pr) :
    HasLaw (fun ω ↦ (fun l ↦ β l ω, fun l ↦ θ l ω)) (modelMeasure L p_B) Pr := by
  have : IsProbabilityMeasure Pr := hβ_ind.isProbabilityMeasure
  have hβ_pi := hβ_ind.hasLaw_pi hβ_law
  have hθ_pi := hθ_ind.hasLaw_pi hθ_law
  rw [modelMeasure_def]
  exact (indepFun_iff_hasLaw_prodMk_prod hβ_pi hθ_pi).mp h_ind

/-- Decomposition of the expectation of any `modelMeasure`-integrable function of `(β, θ)` into
the blockage-weighted sum of conditional phase expectations. -/
theorem integral_prod_blockage_phase {L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {p_B : unitInterval} {β : Fin L → Ω → Bool} {θ : Fin L → Ω → ℝ}
    (hβ_ind : iIndepFun β Pr) (hβ_law : ∀ l, HasLaw (β l) Ber(false, true, p_B) Pr)
    (hθ_ind : iIndepFun θ Pr) (hθ_law : ∀ l, HasLaw (θ l) phaseMeasure Pr)
    (h_ind : IndepFun (fun ω l ↦ β l ω) (fun ω l ↦ θ l ω) Pr)
    {f : (Fin L → Bool) → (Fin L → ℝ) → ℝ}
    (hf : Integrable (fun p : (Fin L → Bool) × (Fin L → ℝ) ↦ f p.1 p.2) (modelMeasure L p_B)) :
    ∫ ω, f (fun l ↦ β l ω) (fun l ↦ θ l ω) ∂Pr =
      ∑ b : Fin L → Bool, Pr.real {ω | (fun l ↦ β l ω) = b} *
        ∫ t : Fin L → ℝ, f b t ∂(Measure.pi fun _ : Fin L ↦ phaseMeasure) := by
  have : IsProbabilityMeasure Pr := hβ_ind.isProbabilityMeasure
  have hJoint := hasLaw_joint_blockage_phase hβ_ind hβ_law hθ_ind hθ_law h_ind
  have hβ_pi := hβ_ind.hasLaw_pi hβ_law
  have hmap : ∫ ω, f (fun l ↦ β l ω) (fun l ↦ θ l ω) ∂Pr =
      ∫ p : (Fin L → Bool) × (Fin L → ℝ), f p.1 p.2 ∂(modelMeasure L p_B) := by
    have hfs : AEStronglyMeasurable (fun p : (Fin L → Bool) × (Fin L → ℝ) ↦ f p.1 p.2)
        (Pr.map fun ω ↦ (fun l ↦ β l ω, fun l ↦ θ l ω)) := by
      rw [hJoint.map_eq]; exact hf.aestronglyMeasurable
    rw [← hJoint.map_eq]
    exact (integral_map hJoint.aemeasurable hfs).symm
  rw [modelMeasure_def] at hf
  rw [hmap, modelMeasure_def, integral_prod _ hf, integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  have hpre : {ω | (fun l ↦ β l ω) = b} = (fun ω l ↦ β l ω) ⁻¹' {b} := rfl
  rw [hpre, Measure.real, Measure.real, ← hβ_pi.map_eq,
    Measure.map_apply_of_aemeasurable hβ_pi.aemeasurable (measurableSet_singleton b)]

/-- Integrability of `instCapacityRate Q` under `modelMeasure` for any almost-surely admissible
policy `Q` when `0 ≤ Pmax`. -/
theorem integrable_instCapacityRate_modelMeasure_of_ae {L : ℕ} {p_B : unitInterval} {Pmax : ℝ}
    {Q : (Fin L → Bool) → Matrix (Fin L) (Fin L) ℂ} (hP : 0 ≤ Pmax)
    (hQ : IsAdmissibleCSITPolicyAE p_B Pmax Q) :
    Integrable (fun p : (Fin L → Bool) × (Fin L → ℝ) ↦ instCapacityRate Q p.1 p.2)
      (modelMeasure L p_B) := by
  refine Integrable.of_mem_Icc (0 : ℝ) (Real.log (1 + (L : ℝ) ^ 2 * Pmax))
    (measurable_instCapacityRate Q).aemeasurable ?_
  have hfst :
      ∀ᵐ p ∂(modelMeasure L p_B), (Q p.1).PosSemidef ∧ ∀ l, (Q p.1 l l).re ≤ Pmax := by
    rw [modelMeasure_def]
    exact measurePreserving_fst.quasiMeasurePreserving.ae
      ((isAdmissibleCSITPolicyAE_def _ _ _).mp hQ)
  filter_upwards [hfst] with p hp
  have hQ0 : IsAdmissibleCSITPolicy Pmax (fun _ ↦ Q p.1) :=
    (isAdmissibleCSITPolicy_def Pmax _).mpr fun _ ↦ hp
  have hrate_eq : instCapacityRate Q p.1 p.2 = instCapacityRate (fun _ ↦ Q p.1) p.1 p.2 := by
    simp only [instCapacityRate_apply]
  rw [hrate_eq]
  exact ⟨instCapacityRate_nonneg (fun _ ↦ hp.1) p.1 p.2, instCapacityRate_le_bound hP hQ0 p.1 p.2⟩

/-- Integrability of `instCapacityRate Q (β, θ)` on an abstract probability space for an
almost-surely admissible policy `Q` when `0 ≤ Pmax`. -/
theorem integrable_instCapacityRate_of_ae {L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} {p_B : unitInterval} {Pmax : ℝ} {β : Fin L → Ω → Bool} {θ : Fin L → Ω → ℝ}
    {Q : (Fin L → Bool) → Matrix (Fin L) (Fin L) ℂ} (hP : 0 ≤ Pmax)
    (hQ : IsAdmissibleCSITPolicyAE p_B Pmax Q) (hβ_ind : iIndepFun β Pr)
    (hβ_law : ∀ l, HasLaw (β l) Ber(false, true, p_B) Pr) (hθ_ind : iIndepFun θ Pr)
    (hθ_law : ∀ l, HasLaw (θ l) phaseMeasure Pr)
    (h_ind : IndepFun (fun ω l ↦ β l ω) (fun ω l ↦ θ l ω) Pr) :
    Integrable (fun ω ↦ instCapacityRate Q (fun l ↦ β l ω) (fun l ↦ θ l ω)) Pr :=
  (hasLaw_joint_blockage_phase hβ_ind hβ_law hθ_ind hθ_law h_ind).integrable_comp
    (integrable_instCapacityRate_modelMeasure_of_ae hP hQ)

/-- Integrability of `instCapacityRate Q (β, θ)` on an abstract probability space for an
everywhere-admissible policy `Q` when `0 ≤ Pmax`. -/
theorem integrable_instCapacityRate {L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {p_B : unitInterval} {Pmax : ℝ} {β : Fin L → Ω → Bool} {θ : Fin L → Ω → ℝ}
    {Q : (Fin L → Bool) → Matrix (Fin L) (Fin L) ℂ} (hP : 0 ≤ Pmax)
    (hQ : IsAdmissibleCSITPolicy Pmax Q) (hβ_ind : iIndepFun β Pr)
    (hβ_law : ∀ l, HasLaw (β l) Ber(false, true, p_B) Pr) (hθ_ind : iIndepFun θ Pr)
    (hθ_law : ∀ l, HasLaw (θ l) phaseMeasure Pr)
    (h_ind : IndepFun (fun ω l ↦ β l ω) (fun ω l ↦ θ l ω) Pr) :
    Integrable (fun ω ↦ instCapacityRate Q (fun l ↦ β l ω) (fun l ↦ θ l ω)) Pr :=
  integrable_instCapacityRate_of_ae hP hQ.to_ae hβ_ind hβ_law hθ_ind hθ_law h_ind

/-! ### Ergodic capacity optimality (partial CSIT and no CSIT) -/

private lemma norm_channelCoeff_le_one (β : Bool) (θ : ℝ) : ‖channelCoeff β θ‖ ≤ 1 := by
  rw [channelCoeff_apply, norm_mul]
  have hexp : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  rw [hexp, mul_one]
  cases β <;> simp

private lemma norm_quadEntry_le {L : ℕ} (A : Matrix (Fin L) (Fin L) ℂ) (b : Fin L → Bool)
    (t : Fin L → ℝ) (i j : Fin L) :
    ‖star (channelVec b t i) * A i j * channelVec b t j‖ ≤ ‖A i j‖ := by
  rw [norm_mul, norm_mul, Complex.star_def, Complex.norm_conj, channelVec_apply, channelVec_apply]
  have hi := norm_channelCoeff_le_one (b i) (t i)
  have hj := norm_channelCoeff_le_one (b j) (t j)
  calc
    ‖channelCoeff (b i) (t i)‖ * ‖A i j‖ * ‖channelCoeff (b j) (t j)‖
        ≤ 1 * ‖A i j‖ * 1 := by gcongr
    _ = ‖A i j‖ := by ring

private lemma integrable_quadEntry_phasePi {L : ℕ} (A : Matrix (Fin L) (Fin L) ℂ)
    (b : Fin L → Bool) (i j : Fin L) :
    Integrable (fun t : Fin L → ℝ ↦ star (channelVec b t i) * A i j * channelVec b t j)
      (Measure.pi fun _ : Fin L ↦ phaseMeasure) := by
  have hv : ∀ k : Fin L, Measurable (fun t : Fin L → ℝ ↦ channelVec b t k) := fun k ↦
    (measurable_pi_apply k).comp (measurable_channelVec_right b)
  have hm : Measurable
      (fun t : Fin L → ℝ ↦ star (channelVec b t i) * A i j * channelVec b t j) :=
    ((continuous_star.measurable.comp (hv i)).mul measurable_const).mul (hv j)
  exact Integrable.of_bound hm.aestronglyMeasurable ‖A i j‖
    (Filter.Eventually.of_forall fun t ↦ norm_quadEntry_le A b t i j)

/-- Expectation of the Hermitian-type quadratic form `h(b, t)ᴴ A h(b, t)` over independent
uniform phases reduces to the diagonal sum `∑ l, β_l * Re(A_{l,l})`. -/
theorem integral_re_quadForm_channelVec {L : ℕ} (b : Fin L → Bool)
    (A : Matrix (Fin L) (Fin L) ℂ) :
    ∫ t : Fin L → ℝ, (star (channelVec b t) ⬝ᵥ (A *ᵥ channelVec b t)).re
        ∂(Measure.pi fun _ : Fin L ↦ phaseMeasure) =
      ∑ l : Fin L, (if b l then (1 : ℝ) else 0) * (A l l).re := by
  let μ := Measure.pi fun _ : Fin L ↦ phaseMeasure
  have hind : iIndepFun (fun k (t : Fin L → ℝ) ↦ t k) μ :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hexp :
      (fun t : Fin L → ℝ ↦ star (channelVec b t) ⬝ᵥ (A *ᵥ channelVec b t)) =
        fun t ↦ ∑ i : Fin L, ∑ j : Fin L, star (channelVec b t i) * A i j * channelVec b t j := by
    funext t
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
  have hint :
      Integrable (fun t : Fin L → ℝ ↦ star (channelVec b t) ⬝ᵥ (A *ᵥ channelVec b t)) μ := by
    rw [hexp]
    exact integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ integrable_quadEntry_phasePi A b i j
  have hre := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at hre
  have hC :
      ∫ t : Fin L → ℝ, star (channelVec b t) ⬝ᵥ (A *ᵥ channelVec b t) ∂μ =
        ∑ i : Fin L, A i i * (if b i then (1 : ℂ) else 0) := by
    rw [hexp, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ integrable_quadEntry_phasePi A b i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ integrable_quadEntry_phasePi A b i j]
    rw [Finset.sum_eq_single i]
    · have hdiag : (fun t : Fin L → ℝ ↦ star (channelVec b t i) * A i i * channelVec b t i) =
          fun _ ↦ A i i * (if b i then (1 : ℂ) else 0) := by
        funext t
        have h1 : star (channelVec b t i) * A i i * channelVec b t i =
            A i i * (channelVec b t i * star (channelVec b t i)) := by ring
        rw [h1, Complex.star_def, Complex.mul_conj, channelVec_apply, normSq_channelCoeff]
        cases b i <;> simp
      rw [hdiag, integral_const, probReal_univ, one_smul]
    · intro j _ hji
      have hfactor :
          (fun t : Fin L → ℝ ↦ star (channelVec b t i) * A i j * channelVec b t j) =
            fun t ↦ A i j * (star (channelCoeff (b i) (t i)) * channelCoeff (b j) (t j)) := by
        funext t; simp only [channelVec_apply]; ring
      rw [hfactor, integral_const_mul]
      have hij_ind : (fun t : Fin L → ℝ ↦ t i) ⟂ᵢ[μ] (fun t : Fin L → ℝ ↦ t j) :=
        hind.indepFun hji.symm
      have hφm : Measurable (fun θ : ℝ ↦ star (channelCoeff (b i) θ)) :=
        continuous_star.measurable.comp
          (measurable_channelCoeff.comp (measurable_const.prodMk measurable_id))
      have hψm : Measurable (fun θ : ℝ ↦ channelCoeff (b j) θ) :=
        measurable_channelCoeff.comp (measurable_const.prodMk measurable_id)
      have hprod := hij_ind.integral_comp_mul_comp (measurable_pi_apply i).aemeasurable
        (measurable_pi_apply j).aemeasurable hφm.aestronglyMeasurable hψm.aestronglyMeasurable
      have hprod' :
          ∫ t : Fin L → ℝ, star (channelCoeff (b i) (t i)) * channelCoeff (b j) (t j) ∂μ =
            (∫ t : Fin L → ℝ, star (channelCoeff (b i) (t i)) ∂μ) *
              ∫ t : Fin L → ℝ, channelCoeff (b j) (t j) ∂μ := by
        simpa [Function.comp_def] using hprod
      have h0 : ∫ t : Fin L → ℝ, channelCoeff (b j) (t j) ∂μ = 0 := by
        have hlaw_j : HasLaw (fun t : Fin L → ℝ ↦ t j) phaseMeasure μ :=
          (measurePreserving_eval (fun _ : Fin L ↦ phaseMeasure) j).hasLaw
        have hms : AEStronglyMeasurable (fun θ : ℝ ↦ channelCoeff (b j) θ)
            (μ.map fun t : Fin L → ℝ ↦ t j) := by
          rw [hlaw_j.map_eq]; exact hψm.aestronglyMeasurable
        have hmap_j : ∫ t : Fin L → ℝ, channelCoeff (b j) (t j) ∂μ =
            ∫ θ : ℝ, channelCoeff (b j) θ ∂phaseMeasure := by
          have him := integral_map hlaw_j.aemeasurable hms
          rw [hlaw_j.map_eq] at him
          exact him.symm
        have hce : (fun θ : ℝ ↦ channelCoeff (b j) θ) =
            fun θ : ℝ ↦ (if b j then (1 : ℂ) else 0) * Complex.exp (Complex.I * (θ : ℂ)) := by
          funext θ; rw [channelCoeff_apply]
        rw [hmap_j, hce, integral_const_mul, integral_cexp_phaseMeasure, mul_zero]
      change A i j * ∫ t : Fin L → ℝ,
        star (channelCoeff (b i) (t i)) * channelCoeff (b j) (t j) ∂μ = 0
      rw [hprod', h0, mul_zero, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  change ∫ t : Fin L → ℝ, (star (channelVec b t) ⬝ᵥ (A *ᵥ channelVec b t)).re ∂μ = _
  rw [hre, hC, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  cases b l <;> simp

private lemma integral_instCapacityRate_slice_le {L : ℕ} {Pmax : ℝ}
    (A : Matrix (Fin L) (Fin L) ℂ) (hA : A.PosSemidef) (hdiag : ∀ l, (A l l).re ≤ Pmax)
    (b : Fin L → Bool) :
    ∫ t : Fin L → ℝ, instCapacityRate (fun _ ↦ A) b t
        ∂(Measure.pi fun _ : Fin L ↦ phaseMeasure) ≤
      Real.log (1 + (activeCount b : ℝ) * Pmax) := by
  let μ := Measure.pi fun _ : Fin L ↦ phaseMeasure
  have hQ_p : IsAdmissibleCSITPolicy Pmax (fun _ ↦ A) :=
    (isAdmissibleCSITPolicy_def Pmax _).mpr fun _ ↦ ⟨hA, hdiag⟩
  let X : (Fin L → ℝ) → ℝ := fun t ↦ 1 + (star (channelVec b t) ⬝ᵥ (A *ᵥ channelVec b t)).re
  have hX_ge : ∀ t, 1 ≤ X t := fun t ↦ by
    have h0 : 0 ≤ (star (channelVec b t) ⬝ᵥ (A *ᵥ channelVec b t)).re := by
      simpa using hA.re_dotProduct_nonneg (channelVec b t)
    dsimp only [X]; linarith
  have hq_meas : Measurable
      (fun t : Fin L → ℝ ↦ (star (channelVec b t) ⬝ᵥ (A *ᵥ channelVec b t)).re) := by
    have hv : ∀ i : Fin L, Measurable (fun t : Fin L → ℝ ↦ channelVec b t i) := fun i ↦
      (measurable_pi_apply i).comp (measurable_channelVec_right b)
    have heq : (fun t : Fin L → ℝ ↦ (star (channelVec b t) ⬝ᵥ (A *ᵥ channelVec b t)).re) =
        fun t ↦ ∑ i : Fin L, ∑ j : Fin L,
          (star (channelVec b t i) * A i j * channelVec b t j).re := by
      funext t
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum,
        mul_assoc]
    rw [heq]
    refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
    exact Complex.continuous_re.measurable.comp
      (((continuous_star.measurable.comp (hv i)).mul measurable_const).mul (hv j))
  have hquad_int :
      Integrable (fun t : Fin L → ℝ ↦ (star (channelVec b t) ⬝ᵥ (A *ᵥ channelVec b t)).re) μ := by
    refine Integrable.of_bound hq_meas.aestronglyMeasurable
      (∑ i : Fin L, ∑ j : Fin L, ‖A i j‖) (Filter.Eventually.of_forall fun t ↦ ?_)
    have hexp : (star (channelVec b t) ⬝ᵥ (A *ᵥ channelVec b t)).re =
        ∑ i : Fin L, ∑ j : Fin L, (star (channelVec b t i) * A i j * channelVec b t j).re := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum,
        mul_assoc]
    rw [hexp]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦
        (Complex.abs_re_le_norm _).trans (norm_quadEntry_le A b t i j)))
  have hX_int : Integrable X μ := (integrable_const 1).add hquad_int
  have hlog_int : Integrable (fun t : Fin L → ℝ ↦ Real.log (X t)) μ :=
    Integrable.of_mem_Icc 0 (Real.log (1 + (activeCount b : ℝ) ^ 2 * Pmax))
      (Real.measurable_log.comp (measurable_const.add hq_meas)).aemeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        have h1 := instCapacityRate_nonneg (fun _ ↦ hA) b t
        have h2 := instCapacityRate_le_activeCount_sq hQ_p b t
        simpa [instCapacityRate_apply, X] using And.intro h1 h2)
  have hjensen :=
    (strictConcaveOn_log_Ioi.concaveOn.subset (Set.Ici_subset_Ioi.mpr one_pos)
      (convex_Ici 1)).le_map_integral
      (Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt (lt_of_lt_of_le one_pos hx))
      isClosed_Ici (Filter.Eventually.of_forall hX_ge) hX_int hlog_int
  have hX_mean : ∫ t : Fin L → ℝ, X t ∂μ =
      1 + ∑ l : Fin L, (if b l then (1 : ℝ) else 0) * (A l l).re := by
    dsimp only [X]
    rw [integral_add (integrable_const 1) hquad_int, integral_const, probReal_univ, one_smul,
      integral_re_quadForm_channelVec b A]
  have hsum_le : 1 + ∑ l : Fin L, (if b l then (1 : ℝ) else 0) * (A l l).re ≤
      1 + (activeCount b : ℝ) * Pmax := by
    have hterm : ∑ l : Fin L, (if b l then (1 : ℝ) else 0) * (A l l).re ≤
        ∑ l : Fin L, (if b l then (1 : ℝ) else 0) * Pmax :=
      Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hdiag l) (by split_ifs <;> norm_num)
    rw [← Finset.sum_mul, ← activeCount_cast_real] at hterm
    linarith
  have hpos_mean : 0 < ∫ t : Fin L → ℝ, X t ∂μ := by
    rw [hX_mean]
    have hsnn : 0 ≤ ∑ l : Fin L, (if b l then (1 : ℝ) else 0) * (A l l).re :=
      Finset.sum_nonneg fun l _ ↦ mul_nonneg (by split_ifs <;> norm_num)
        (IsAdmissibleCSITPolicy.diag_re_nonneg hQ_p b l)
    linarith
  calc
    ∫ t : Fin L → ℝ, instCapacityRate (fun _ ↦ A) b t ∂μ
        = ∫ t : Fin L → ℝ, Real.log (X t) ∂μ := by simp only [instCapacityRate_apply, X]
    _ ≤ Real.log (∫ t : Fin L → ℝ, X t ∂μ) := hjensen
    _ ≤ Real.log (1 + (activeCount b : ℝ) * Pmax) := by
          rw [hX_mean] at hpos_mean ⊢; exact Real.log_le_log hpos_mean hsum_le

/-- Upper bound on the achievable ergodic rate of any almost-surely admissible partial-CSIT
policy `Q` in terms of `ergodicCapacity`. -/
theorem integral_instCapacityRate_le_ergodicCapacity_of_ae {L : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {Pr : Measure Ω} {p_B : unitInterval} {P : ℝ}
    {β : Fin L → Ω → Bool} {θ : Fin L → Ω → ℝ}
    {Q : (Fin L → Bool) → Matrix (Fin L) (Fin L) ℂ} (hP : 0 ≤ P)
    (hQ : IsAdmissibleCSITPolicyAE p_B P Q) (hβ_ind : iIndepFun β Pr)
    (hβ_law : ∀ l, HasLaw (β l) Ber(false, true, p_B) Pr) (hθ_ind : iIndepFun θ Pr)
    (hθ_law : ∀ l, HasLaw (θ l) phaseMeasure Pr)
    (h_ind : IndepFun (fun ω l ↦ β l ω) (fun ω l ↦ θ l ω) Pr) :
    ∫ ω, instCapacityRate Q (fun l ↦ β l ω) (fun l ↦ θ l ω) ∂Pr ≤
      ergodicCapacity L p_B P := by
  have : IsProbabilityMeasure Pr := hβ_ind.isProbabilityMeasure
  have hint := integrable_instCapacityRate_modelMeasure_of_ae hP hQ
  rw [integral_prod_blockage_phase hβ_ind hβ_law hθ_ind hθ_law h_ind hint,
    ergodicCapacity_apply, integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]
  have hβ_pi := hβ_ind.hasLaw_pi hβ_law
  have hQ_ne := (isAdmissibleCSITPolicyAE_iff_forall_ne_zero p_B P Q).mp hQ
  refine Finset.sum_le_sum fun b _ ↦ ?_
  have hprob : Pr.real {ω | (fun l ↦ β l ω) = b} =
      (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).real {b} := by
    have hpre : {ω | (fun l ↦ β l ω) = b} = (fun ω l ↦ β l ω) ⁻¹' {b} := rfl
    rw [hpre, Measure.real, Measure.real, ← hβ_pi.map_eq,
      Measure.map_apply_of_aemeasurable hβ_pi.aemeasurable (measurableSet_singleton b)]
  rw [hprob]
  by_cases h0 : (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) {b} = 0
  · simp [Measure.real, h0]
  · have hQb := hQ_ne b h0
    have hslice : ∫ t : Fin L → ℝ, instCapacityRate Q b t
          ∂(Measure.pi fun _ : Fin L ↦ phaseMeasure) ≤
        Real.log (1 + (activeCount b : ℝ) * P) := by
      simpa [instCapacityRate_apply] using integral_instCapacityRate_slice_le (Q b) hQb.1 hQb.2 b
    exact mul_le_mul_of_nonneg_left hslice ENNReal.toReal_nonneg

/-- Upper bound on the achievable ergodic rate of any everywhere-admissible partial-CSIT policy
`Q` in terms of `ergodicCapacity`. -/
theorem integral_instCapacityRate_le_ergodicCapacity {L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} {p_B : unitInterval} {P : ℝ} {β : Fin L → Ω → Bool} {θ : Fin L → Ω → ℝ}
    {Q : (Fin L → Bool) → Matrix (Fin L) (Fin L) ℂ} (hP : 0 ≤ P)
    (hQ : IsAdmissibleCSITPolicy P Q) (hβ_ind : iIndepFun β Pr)
    (hβ_law : ∀ l, HasLaw (β l) Ber(false, true, p_B) Pr) (hθ_ind : iIndepFun θ Pr)
    (hθ_law : ∀ l, HasLaw (θ l) phaseMeasure Pr)
    (h_ind : IndepFun (fun ω l ↦ β l ω) (fun ω l ↦ θ l ω) Pr) :
    ∫ ω, instCapacityRate Q (fun l ↦ β l ω) (fun l ↦ θ l ω) ∂Pr ≤
      ergodicCapacity L p_B P :=
  integral_instCapacityRate_le_ergodicCapacity_of_ae hP hQ.to_ae hβ_ind hβ_law hθ_ind hθ_law h_ind

/-- The constant scaled-identity transmit covariance policy `P • I` achieves `ergodicCapacity`. -/
theorem integral_instCapacityRate_const_smul_one {L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} {p_B : unitInterval} {P : ℝ} {β : Fin L → Ω → Bool} (θ : Fin L → Ω → ℝ)
    (hβ_ind : iIndepFun β Pr) (hβ_law : ∀ l, HasLaw (β l) Ber(false, true, p_B) Pr) :
    ∫ ω, instCapacityRate (fun _ ↦ (P : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))
        (fun l ↦ β l ω) (fun l ↦ θ l ω) ∂Pr =
      ergodicCapacity L p_B P := by
  simp only [instCapacityRate_const_smul_one]
  exact (ergodicCapacity_eq_integral hβ_ind hβ_law P).symm

private lemma sSup_eq_of_mem_of_le {S : Set ℝ} {c : ℝ} (hmem : c ∈ S)
    (hle : ∀ r ∈ S, r ≤ c) : sSup S = c :=
  le_antisymm (csSup_le ⟨c, hmem⟩ hle) (le_csSup ⟨c, hle⟩ hmem)

/-- Ergodic capacity with partial CSIT equals `ergodicCapacity`. -/
theorem ergodicCapacity_eq_sSup_csit {L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {p_B : unitInterval} {P : ℝ} {β : Fin L → Ω → Bool} {θ : Fin L → Ω → ℝ} (hP : 0 ≤ P)
    (hβ_ind : iIndepFun β Pr) (hβ_law : ∀ l, HasLaw (β l) Ber(false, true, p_B) Pr)
    (hθ_ind : iIndepFun θ Pr) (hθ_law : ∀ l, HasLaw (θ l) phaseMeasure Pr)
    (h_ind : IndepFun (fun ω l ↦ β l ω) (fun ω l ↦ θ l ω) Pr) :
    sSup {R : ℝ | ∃ Q, IsAdmissibleCSITPolicy P Q ∧
      R = ∫ ω, instCapacityRate Q (fun l ↦ β l ω) (fun l ↦ θ l ω) ∂Pr} =
      ergodicCapacity L p_B P := by
  refine sSup_eq_of_mem_of_le ?_ ?_
  · exact ⟨fun _ ↦ (P : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ),
      isAdmissibleCSITPolicy_const_smul_one hP,
      (integral_instCapacityRate_const_smul_one θ hβ_ind hβ_law).symm⟩
  · rintro R ⟨Q, hQ, rfl⟩
    exact integral_instCapacityRate_le_ergodicCapacity hP hQ hβ_ind hβ_law hθ_ind hθ_law h_ind

/-- Ergodic capacity over almost-surely admissible partial-CSIT policies equals
`ergodicCapacity`. -/
theorem ergodicCapacity_eq_sSup_csit_ae {L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {p_B : unitInterval} {P : ℝ} {β : Fin L → Ω → Bool} {θ : Fin L → Ω → ℝ} (hP : 0 ≤ P)
    (hβ_ind : iIndepFun β Pr) (hβ_law : ∀ l, HasLaw (β l) Ber(false, true, p_B) Pr)
    (hθ_ind : iIndepFun θ Pr) (hθ_law : ∀ l, HasLaw (θ l) phaseMeasure Pr)
    (h_ind : IndepFun (fun ω l ↦ β l ω) (fun ω l ↦ θ l ω) Pr) :
    sSup {R : ℝ | ∃ Q, IsAdmissibleCSITPolicyAE p_B P Q ∧
      R = ∫ ω, instCapacityRate Q (fun l ↦ β l ω) (fun l ↦ θ l ω) ∂Pr} =
      ergodicCapacity L p_B P := by
  refine sSup_eq_of_mem_of_le ?_ ?_
  · exact ⟨fun _ ↦ (P : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ),
      (isAdmissibleCSITPolicy_const_smul_one hP).to_ae,
      (integral_instCapacityRate_const_smul_one θ hβ_ind hβ_law).symm⟩
  · rintro R ⟨Q, hQ, rfl⟩
    exact integral_instCapacityRate_le_ergodicCapacity_of_ae
      hP hQ hβ_ind hβ_law hθ_ind hθ_law h_ind

/-- Ergodic capacity without CSIT (over constant positive semidefinite transmit covariance
matrices) equals `ergodicCapacity`. -/
theorem ergodicCapacity_eq_sSup_noCSIT {L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {p_B : unitInterval} {P : ℝ} {β : Fin L → Ω → Bool} {θ : Fin L → Ω → ℝ} (hP : 0 ≤ P)
    (hβ_ind : iIndepFun β Pr) (hβ_law : ∀ l, HasLaw (β l) Ber(false, true, p_B) Pr)
    (hθ_ind : iIndepFun θ Pr) (hθ_law : ∀ l, HasLaw (θ l) phaseMeasure Pr)
    (h_ind : IndepFun (fun ω l ↦ β l ω) (fun ω l ↦ θ l ω) Pr) :
    sSup {R : ℝ | ∃ Q : Matrix (Fin L) (Fin L) ℂ, Q.PosSemidef ∧ (∀ l, (Q l l).re ≤ P) ∧
      R = ∫ ω, instCapacityRate (fun _ ↦ Q) (fun l ↦ β l ω) (fun l ↦ θ l ω) ∂Pr} =
      ergodicCapacity L p_B P := by
  have hopt := (isAdmissibleCSITPolicy_def P
    (fun _ : Fin L → Bool ↦ (P : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))).mp
    (isAdmissibleCSITPolicy_const_smul_one hP) (fun _ ↦ false)
  refine sSup_eq_of_mem_of_le ?_ ?_
  · exact ⟨(P : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ), hopt.1, hopt.2,
      (integral_instCapacityRate_const_smul_one θ hβ_ind hβ_law).symm⟩
  · rintro R ⟨Q, hQpsd, hQdiag, rfl⟩
    exact integral_instCapacityRate_le_ergodicCapacity hP
      ((isAdmissibleCSITPolicy_def P (fun _ : Fin L → Bool ↦ Q)).mpr fun _ ↦ ⟨hQpsd, hQdiag⟩)
      hβ_ind hβ_law hθ_ind hθ_law h_ind

/-- Non-vacuity witness for the ergodic capacity theorem on the canonical product probability
space `modelMeasure` with `L = 2`, `p_B = 1 / 2`, and `P = 1`. -/
theorem ergodicCapacity_nonvacuity_modelMeasure :
    let p_B : unitInterval := ⟨1 / 2, by norm_num⟩
    0 < ergodicCapacity 2 p_B 1 ∧
      sSup {R : ℝ | ∃ Q, IsAdmissibleCSITPolicy 1 Q ∧
        R = ∫ ω, instCapacityRate Q (fun l ↦ ω.1 l) (fun l ↦ ω.2 l) ∂(modelMeasure 2 p_B)} =
        ergodicCapacity 2 p_B 1 := by
  intro p_B
  refine ⟨?_, ?_⟩
  · rw [ergodicCapacity_eq_sum_binomial]
    have hsum : ∑ k ∈ Finset.range 3,
        (Nat.choose 2 k : ℝ) * (1 - (p_B : ℝ)) ^ k * (p_B : ℝ) ^ (2 - k) *
          Real.log (1 + (k : ℝ) * 1) =
        (1 / 2 : ℝ) * Real.log 2 + (1 / 4 : ℝ) * Real.log 3 := by
      simp [Finset.sum_range_succ, p_B]; norm_num
    rw [hsum]
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  · exact ergodicCapacity_eq_sSup_csit zero_le_one
      (iIndepFun_blockage_modelMeasure 2 p_B) (hasLaw_blockage_modelMeasure 2 p_B)
      (iIndepFun_phase_modelMeasure 2 p_B) (hasLaw_phase_modelMeasure 2 p_B)
      (indepFun_blockage_phase_modelMeasure 2 p_B)

/-! ### Outage rate and outage capacity -/

/-- General outage rate `sup_{r ∈ ℝ} r * Pr(X ≥ r)` of a real-valued random variable `X`. -/
noncomputable def outageRate {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (Pr : Measure Ω) : ℝ :=
  ⨆ r : ℝ, r * Pr.real {ω | r ≤ X ω}

/-- Definitional characterization of `outageRate`. -/
theorem outageRate_def {Ω : Type*} [MeasurableSpace Ω] :
    (outageRate : (Ω → ℝ) → Measure Ω → ℝ) =
      fun X Pr ↦ ⨆ r : ℝ, r * Pr.real {ω | r ≤ X ω} := by rfl

/-- Evaluation formula for `outageRate`. -/
@[simp]
theorem outageRate_apply {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (Pr : Measure Ω) :
    outageRate X Pr = ⨆ r : ℝ, r * Pr.real {ω | r ≤ X ω} := by rfl

/-- Nonnegativity of `outageRate` for any random variable and measure. -/
theorem outageRate_nonneg {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (Pr : Measure Ω) :
    0 ≤ outageRate X Pr := by
  rw [outageRate_apply]
  by_cases hbdd : BddAbove (Set.range fun r : ℝ ↦ r * Pr.real {ω | r ≤ X ω})
  · calc
      (0 : ℝ) = 0 * Pr.real {ω | (0 : ℝ) ≤ X ω} := by simp
      _ ≤ ⨆ r : ℝ, r * Pr.real {ω | r ≤ X ω} := le_ciSup hbdd 0
  · rw [iSup, Real.sSup_of_not_bddAbove hbdd]

/-- For an almost-surely nonnegative integrable random variable, `outageRate X Pr` is bounded
above by `E[X]`. -/
theorem outageRate_le_integral_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {Pr : Measure Ω} (hnn : 0 ≤ᵐ[Pr] X) (hint : Integrable X Pr) :
    outageRate X Pr ≤ ∫ ω, X ω ∂Pr := by
  rw [outageRate_apply]
  exact ciSup_le fun r ↦ mul_meas_ge_le_integral_of_nonneg hnn hint r

/-- Outage rate of a monotone function `g` vanishing at `0` composed with an integer-valued
random variable `a ≤ L` (`1 ≤ L`) reduces to the finite maximum over `i ∈ {1, ..., L}`. -/
theorem outageRate_comp_activeCount {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsFiniteMeasure Pr] {L : ℕ} (hL : 1 ≤ L) {g : ℕ → ℝ} (hg_mono : Monotone g)
    (hg0 : g 0 = 0) {a : Ω → ℕ} (ha : ∀ ω, a ω ≤ L) :
    outageRate (fun ω ↦ g (a ω)) Pr =
      (Finset.Icc 1 L).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩
        (fun i ↦ g i * Pr.real {ω | i ≤ a ω}) := by
  let hne : (Finset.Icc 1 L).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩
  let M : ℝ := (Finset.Icc 1 L).sup' hne fun i ↦ g i * Pr.real {ω | i ≤ a ω}
  have hg_nn : ∀ n : ℕ, 0 ≤ g n := fun n ↦ hg0 ▸ hg_mono (Nat.zero_le n)
  have hM_nn : 0 ≤ M := (mul_nonneg (hg_nn 1) ENNReal.toReal_nonneg).trans
    (Finset.le_sup' (fun i ↦ g i * Pr.real {ω | i ≤ a ω}) (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩))
  have hupper : ∀ r : ℝ, r * Pr.real {ω | r ≤ g (a ω)} ≤ M := by
    intro r
    by_cases hr0 : r ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hr0 ENNReal.toReal_nonneg).trans hM_nn
    · have hrpos : 0 < r := lt_of_not_ge hr0
      by_cases hrL : g L < r
      · have hempty : {ω | r ≤ g (a ω)} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          exact (hg_mono (ha ω)).trans_lt hrL
        rw [hempty, measureReal_empty, mul_zero]; exact hM_nn
      · let S : Finset ℕ := (Finset.Icc 1 L).filter fun i ↦ r ≤ g i
        have hSL : L ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hL, le_rfl⟩, le_of_not_gt hrL⟩
        let i₀ : ℕ := S.min' ⟨L, hSL⟩
        have hi₀S : i₀ ∈ S := S.min'_mem ⟨L, hSL⟩
        have hi₀_mem : i₀ ∈ Finset.Icc 1 L := (Finset.mem_filter.mp hi₀S).1
        have hi₀_r : r ≤ g i₀ := (Finset.mem_filter.mp hi₀S).2
        have hsub : {ω | r ≤ g (a ω)} ⊆ {ω | i₀ ≤ a ω} := by
          intro ω hω
          change r ≤ g (a ω) at hω; change i₀ ≤ a ω
          by_contra hlt
          have hlt' : a ω < i₀ := lt_of_not_ge hlt
          by_cases ha0 : a ω = 0
          · rw [ha0, hg0] at hω; exact absurd hω (not_le_of_gt hrpos)
          · have ha_mem : a ω ∈ S := Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero ha0, ha ω⟩, hω⟩
            exact absurd (S.min'_le (a ω) ha_mem) (not_le_of_gt hlt')
        calc
          r * Pr.real {ω | r ≤ g (a ω)}
              ≤ r * Pr.real {ω | i₀ ≤ a ω} :=
                mul_le_mul_of_nonneg_left (measureReal_mono hsub) hrpos.le
          _ ≤ g i₀ * Pr.real {ω | i₀ ≤ a ω} :=
                mul_le_mul_of_nonneg_right hi₀_r ENNReal.toReal_nonneg
          _ ≤ M := Finset.le_sup' (fun i ↦ g i * Pr.real {ω | i ≤ a ω}) hi₀_mem
  have hbdd : BddAbove (Set.range fun r : ℝ ↦ r * Pr.real {ω | r ≤ g (a ω)}) :=
    ⟨M, Set.forall_mem_range.mpr hupper⟩
  refine le_antisymm (by rw [outageRate_apply]; exact ciSup_le hupper) ?_
  refine Finset.sup'_le hne _ fun i _ ↦ ?_
  have hmeas : Pr.real {ω | i ≤ a ω} ≤ Pr.real {ω | g i ≤ g (a ω)} :=
    measureReal_mono fun _ hω ↦ hg_mono hω
  calc
    g i * Pr.real {ω | i ≤ a ω}
        ≤ g i * Pr.real {ω | g i ≤ g (a ω)} := mul_le_mul_of_nonneg_left hmeas (hg_nn i)
    _ ≤ outageRate (fun ω ↦ g (a ω)) Pr := by rw [outageRate_apply]; exact le_ciSup hbdd (g i)

/-- When `a ω = 0` everywhere and `g 0 = 0`, the outage rate vanishes. -/
theorem outageRate_comp_activeCount_zero {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {g : ℕ → ℝ} (hg0 : g 0 = 0) {a : Ω → ℕ} (ha : ∀ ω, a ω = 0) :
    outageRate (fun ω ↦ g (a ω)) Pr = 0 := by
  have heq : (fun ω ↦ g (a ω)) = fun _ ↦ (0 : ℝ) := by funext ω; rw [ha ω, hg0]
  rw [heq]
  refine le_antisymm ?_ (outageRate_nonneg _ _)
  rw [outageRate_apply]
  refine ciSup_le fun r ↦ ?_
  by_cases hr : r ≤ 0
  · exact mul_nonpos_of_nonpos_of_nonneg hr ENNReal.toReal_nonneg
  · have hempty : {ω : Ω | r ≤ (0 : ℝ)} = ∅ := by
      ext ω; simp [not_le_of_gt (lt_of_not_ge hr)]
    simp [hempty]

/-- Outage capacity `C_out = sup_{r ∈ ℝ} r * Pr(log (1 + α P) ≥ r)` of the `L`-transmitter
intermittent block fading channel with blockage probability `p_B` and power constraint `P`. -/
noncomputable def outageCapacity (L : ℕ) (p_B : unitInterval) (P : ℝ) : ℝ :=
  outageRate (fun b : Fin L → Bool ↦ Real.log (1 + (activeCount b : ℝ) * P))
    (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B))

/-- Definitional characterization of `outageCapacity`. -/
theorem outageCapacity_def :
    outageCapacity = fun (L : ℕ) (p_B : unitInterval) (P : ℝ) ↦
      outageRate (fun b : Fin L → Bool ↦ Real.log (1 + (activeCount b : ℝ) * P))
        (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) := by rfl

/-- Evaluation formula for `outageCapacity`. -/
@[simp]
theorem outageCapacity_apply (L : ℕ) (p_B : unitInterval) (P : ℝ) :
    outageCapacity L p_B P =
      outageRate (fun b : Fin L → Bool ↦ Real.log (1 + (activeCount b : ℝ) * P))
        (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) := by rfl

/-- Nonnegativity of `outageCapacity`. -/
theorem outageCapacity_nonneg (L : ℕ) (p_B : unitInterval) (P : ℝ) :
    0 ≤ outageCapacity L p_B P := by
  rw [outageCapacity_apply]; exact outageRate_nonneg _ _

/-- For `L = 0` transmitters, `outageCapacity` vanishes. -/
theorem outageCapacity_zero (p_B : unitInterval) (P : ℝ) : outageCapacity 0 p_B P = 0 := by
  rw [outageCapacity_apply]
  exact outageRate_comp_activeCount_zero (g := fun k : ℕ ↦ Real.log (1 + (k : ℝ) * P))
    (by simp) (fun b ↦ Nat.le_zero.mp (activeCount_le b))

/-- Expression of `outageCapacity` as the outage rate on any abstract probability space carrying
independent `Ber(false, true, p_B)` blockages. -/
theorem outageCapacity_eq_outageRate {L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {p_B : unitInterval} {β : Fin L → Ω → Bool} (hβ_ind : iIndepFun β Pr)
    (hβ_law : ∀ l, HasLaw (β l) Ber(false, true, p_B) Pr) (P : ℝ) :
    outageCapacity L p_B P =
      outageRate (fun ω ↦ Real.log (1 + (activeCount (fun l ↦ β l ω) : ℝ) * P)) Pr := by
  have : IsProbabilityMeasure Pr := hβ_ind.isProbabilityMeasure
  have hPi := hβ_ind.hasLaw_pi hβ_law
  rw [outageCapacity_apply, outageRate_apply, outageRate_apply]
  refine congrArg iSup (funext fun r ↦ ?_)
  congr 1
  have hpre : {ω | r ≤ Real.log (1 + (activeCount (fun l ↦ β l ω) : ℝ) * P)} =
      (fun ω l ↦ β l ω) ⁻¹' {b : Fin L → Bool | r ≤ Real.log (1 + (activeCount b : ℝ) * P)} :=
    rfl
  rw [hpre, Measure.real, Measure.real, ← hPi.map_eq,
    Measure.map_apply_of_aemeasurable hPi.aemeasurable .of_discrete]

/-- Closed-form maximum formula `max_{i ∈ {1, ..., L}} Pr(α ≥ i) log (1 + i P)` for the
outage capacity when `1 ≤ L` and `0 ≤ P`. -/
theorem outageCapacity_eq_max {L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {p_B : unitInterval} {P : ℝ} {β : Fin L → Ω → Bool} (hL : 1 ≤ L) (hP : 0 ≤ P)
    (hβ_ind : iIndepFun β Pr) (hβ_law : ∀ l, HasLaw (β l) Ber(false, true, p_B) Pr) :
    outageCapacity L p_B P =
      (Finset.Icc 1 L).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩
        (fun i ↦ Pr.real {ω | i ≤ activeCount (fun l ↦ β l ω)} *
          Real.log (1 + (i : ℝ) * P)) := by
  have : IsProbabilityMeasure Pr := hβ_ind.isProbabilityMeasure
  rw [outageCapacity_eq_outageRate hβ_ind hβ_law P]
  let g : ℕ → ℝ := fun i ↦ Real.log (1 + (i : ℝ) * P)
  have hg_mono : Monotone g := fun m n hmn ↦ by
    refine Real.log_le_log
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Nat.cast_nonneg _) hP)) ?_
    have hcast : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    nlinarith
  rw [outageRate_comp_activeCount hL hg_mono (by simp [g]) fun ω ↦ activeCount_le _]
  congr 1; funext i; exact mul_comm _ _

/-! ### Layer-cake CCDF identity and macrodiversity bounds -/

/-- Layer-cake representation of `ergodicCapacity` as the integral of the CCDF of
`log (1 + α P)` over `(0, ∞)`. -/
theorem ergodicCapacity_eq_integral_ccdf {L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {p_B : unitInterval} {P : ℝ} {β : Fin L → Ω → Bool} (hP : 0 ≤ P)
    (hβ_ind : iIndepFun β Pr) (hβ_law : ∀ l, HasLaw (β l) Ber(false, true, p_B) Pr) :
    ergodicCapacity L p_B P =
      ∫ r in Set.Ioi (0 : ℝ),
        Pr.real {ω | r ≤ Real.log (1 + (activeCount (fun l ↦ β l ω) : ℝ) * P)} := by
  have : IsProbabilityMeasure Pr := hβ_ind.isProbabilityMeasure
  let f : Ω → ℝ := fun ω ↦ Real.log (1 + (activeCount (fun l ↦ β l ω) : ℝ) * P)
  have hPi := hβ_ind.hasLaw_pi hβ_law
  have hf_meas : AEMeasurable f Pr :=
    (Measurable.of_discrete (f := fun b : Fin L → Bool ↦
      Real.log (1 + (activeCount b : ℝ) * P))).comp_aemeasurable hPi.aemeasurable
  have hf_int : Integrable f Pr := by
    refine Integrable.of_mem_Icc (0 : ℝ) (Real.log (1 + (L : ℝ) * P))
      hf_meas (Filter.Eventually.of_forall fun ω ↦ ?_)
    refine ⟨Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hP)), ?_⟩
    have hcnt : (activeCount (fun l ↦ β l ω) : ℝ) ≤ L := Nat.cast_le.mpr (activeCount_le _)
    exact Real.log_le_log
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Nat.cast_nonneg _) hP)) (by nlinarith)
  have hf_nn : 0 ≤ᵐ[Pr] f := Filter.Eventually.of_forall fun ω ↦
    Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hP))
  rw [ergodicCapacity_eq_integral hβ_ind hβ_law P, hf_int.integral_eq_integral_meas_lt hf_nn]
  have hae : (fun r : ℝ ↦ Pr.real {ω | r ≤ f ω}) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun r : ℝ ↦ Pr.real {ω | r < f ω} :=
    ae_restrict_of_ae
      ((MeasureTheory.meas_le_ae_eq_meas_lt (μ := Pr) (ν := (volume : Measure ℝ)) f).fun_comp
        ENNReal.toReal)
  exact (integral_congr_ae hae).symm

/-- Outage capacity never exceeds ergodic capacity for nonnegative power `P`. -/
theorem outageCapacity_le_ergodicCapacity {L : ℕ} {p_B : unitInterval} {P : ℝ} (hP : 0 ≤ P) :
    outageCapacity L p_B P ≤ ergodicCapacity L p_B P := by
  rw [outageCapacity_apply, ergodicCapacity_apply]
  exact outageRate_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun b ↦
      Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hP)))
    Integrable.of_finite

/-- Baseline macrodiversity lower bound `(1 - p_B^L) log (1 + P) ≤ outageCapacity L p_B P` for
`1 ≤ L` and `0 ≤ P`. -/
theorem macrodiversity_outageCapacity_lower_bound {L : ℕ} {p_B : unitInterval} {P : ℝ}
    (hL : 1 ≤ L) (hP : 0 ≤ P) :
    (1 - (p_B : ℝ) ^ L) * Real.log (1 + P) ≤ outageCapacity L p_B P := by
  let μ := Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)
  have hind := iIndepFun_eval_pi_bernoulli L p_B
  have hlaw := hasLaw_eval_pi_bernoulli L p_B
  rw [outageCapacity_eq_max hL hP hind hlaw]
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨le_rfl, hL⟩
  have hprob : μ.real {b : Fin L → Bool | 1 ≤ activeCount b} = 1 - (p_B : ℝ) ^ L :=
    prob_activeCount_pos hind hlaw
  calc
    (1 - (p_B : ℝ) ^ L) * Real.log (1 + P)
        = μ.real {b : Fin L → Bool | 1 ≤ activeCount b} * Real.log (1 + ((1 : ℕ) : ℝ) * P) := by
            rw [hprob]; simp
    _ ≤ (Finset.Icc 1 L).sup' ⟨1, h1⟩
          (fun i ↦ μ.real {b : Fin L → Bool | i ≤ activeCount b} *
            Real.log (1 + (i : ℝ) * P)) :=
          Finset.le_sup' (fun i ↦ μ.real {b : Fin L → Bool | i ≤ activeCount b} *
            Real.log (1 + (i : ℝ) * P)) h1

end Papers.arxiv_2308_02324
