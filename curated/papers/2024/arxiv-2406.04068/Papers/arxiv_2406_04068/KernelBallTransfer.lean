module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muthu Chidambaram, Rong Ge, "Reassessing
   How to Compare and Improve the Calibration of Machine Learning Models", arXiv:2406.04068
   (v1), https://arxiv.org/abs/2406.04068v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04068.KernelRegressionDenom

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Superlevel Sets of Antitone Radial Kernels and Uniform Ball–Slab VC Transfer

This module develops the geometric and empirical-process machinery supporting the proof of the
repaired uniform convergence theorem (`theoremdevroye`) in Appendix C (`sec:calsharpproofs`) of
Chidambaram and Ge (2024) (`arXiv:2406.04068v1`):

1. `superlevelSet_antitone_radial`: every superlevel set `{u | t ≤ L ‖σ⁻¹ • (x - u)‖}` of an
   antitone radial profile `L` on `[0, ∞)` is either `∅`, `Set.univ`,
   `Metric.closedBall x (σ * R)`, or `Metric.ball x (σ * R)` for some `R ≥ 0` (without assuming
   continuity of `L`).
2. `errMap` and `integral_indicator_mul_snd_errMap_eq_zero`: residual distribution
   `P.map (errMap m)` and conditional-expectation orthogonality for cylinder indicators.
3. `errVCDiscrepancy`, `ae_tendsto_errVCDiscrepancy_div_sigma_pow`, and
   `uniform_ball_slab_transfer`: almost sure `(σ_n)^d`-scaled VC discrepancy convergence on
   product ball–slab cylinders `prodSetFamily (ratClosedBalls d) A`, and uniform sandwich transfer
   to arbitrary balls and horizontal slabs `E ×ˢ A` without requiring bounded density `p`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2406_04068

section AntitoneSuperlevel

/-- Every superlevel set `{u | t ≤ L ‖σ⁻¹ • (x - u)‖}` of a function `L` that is antitone on
`[0, ∞)` is either empty, `Set.univ`, or an open or closed Euclidean ball centered at `x`. -/
theorem superlevelSet_antitone_radial {d : ℕ} {L : ℝ → ℝ}
    (hL_anti : AntitoneOn L (Set.Ici 0)) {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    let E : Set (EuclideanSpace ℝ (Fin d)) := {u | t ≤ L ‖σ⁻¹ • (x - u)‖}
    E = ∅ ∨ E = Set.univ ∨
      ∃ R ≥ 0, E = Metric.closedBall x (σ * R) ∨ E = Metric.ball x (σ * R) := by
  intro E
  let S_t : Set ℝ := {r : ℝ | 0 ≤ r ∧ t ≤ L r}
  have hnorm_eq : ∀ u : EuclideanSpace ℝ (Fin d), ‖σ⁻¹ • (x - u)‖ = dist u x / σ := fun u ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le), dist_comm, ← dist_eq_norm,
      inv_mul_eq_div]
  have hmem_E : ∀ u, u ∈ E ↔ dist u x / σ ∈ S_t := fun u ↦ by
    simp only [E, S_t, Set.mem_ofPred_eq, hnorm_eq u, div_nonneg dist_nonneg hσ.le, true_and]
  have hdown : ∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ∈ S_t → r₁ ∈ S_t :=
    fun hr₁ hr₁₂ hr₂ ↦ ⟨hr₁, hr₂.2.trans (hL_anti hr₁ hr₂.1 hr₁₂)⟩
  rcases S_t.eq_empty_or_nonempty with hS_empty | hS_ne
  · refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_)
    have hmem := (hmem_E u).mp hu
    rw [hS_empty] at hmem
    exact Set.notMem_empty _ hmem
  · by_cases hbdd : BddAbove S_t
    · let R : ℝ := sSup S_t
      obtain ⟨r₀, hr₀⟩ := hS_ne
      have hR_nn : 0 ≤ R := hr₀.1.trans (le_csSup hbdd hr₀)
      refine Or.inr (Or.inr ⟨R, hR_nn, ?_⟩)
      by_cases hR_mem : R ∈ S_t
      · refine Or.inl (Set.ext fun u ↦ ?_)
        rw [hmem_E u, Metric.mem_closedBall]
        constructor
        · intro hu
          exact (div_le_iff₀ hσ).mp (le_csSup hbdd hu) |>.trans_eq (mul_comm R σ)
        · intro hu
          exact hdown (div_nonneg dist_nonneg hσ.le)
            ((div_le_iff₀ hσ).mpr (hu.trans_eq (mul_comm σ R))) hR_mem
      · refine Or.inr (Set.ext fun u ↦ ?_)
        rw [hmem_E u, Metric.mem_ball]
        constructor
        · intro hu
          have hle : dist u x / σ ≤ R := le_csSup hbdd hu
          have hne : dist u x / σ ≠ R := fun heq ↦ hR_mem (heq ▸ hu)
          exact (div_lt_iff₀ hσ).mp (lt_of_le_of_ne hle hne) |>.trans_eq (mul_comm R σ)
        · intro hu
          have hlt : dist u x / σ < R :=
            (div_lt_iff₀ hσ).mpr (hu.trans_eq (mul_comm σ R))
          obtain ⟨r', hr', hlt'⟩ := exists_lt_of_lt_csSup ⟨r₀, hr₀⟩ hlt
          exact hdown (div_nonneg dist_nonneg hσ.le) hlt'.le hr'
    · refine Or.inr (Or.inl (Set.eq_univ_iff_forall.mpr fun u ↦ ?_))
      rw [hmem_E u]
      have hnot_bdd := not_bddAbove_iff.mp hbdd (dist u x / σ)
      obtain ⟨r', hr', hgt⟩ := hnot_bdd
      exact hdown (div_nonneg dist_nonneg hσ.le) hgt.le hr'

/-- Every superlevel set `{u | t ≤ L ‖σ⁻¹ • (x - u)‖}` of an antitone radial profile `L` on
`[0, ∞)` is Borel measurable. -/
lemma measurableSet_superlevelSet_antitone_radial {d : ℕ} {L : ℝ → ℝ}
    (hL_anti : AntitoneOn L (Set.Ici 0)) {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    MeasurableSet {u : EuclideanSpace ℝ (Fin d) | t ≤ L ‖σ⁻¹ • (x - u)‖} := by
  rcases superlevelSet_antitone_radial hL_anti hσ x t with h0 | hu | ⟨R, _, hcb | hb⟩
  · rw [h0]; exact MeasurableSet.empty
  · rw [hu]; exact MeasurableSet.univ
  · rw [hcb]; exact Metric.isClosed_closedBall.measurableSet
  · rw [hb]; exact Metric.isOpen_ball.measurableSet

end AntitoneSuperlevel

section ErrorDistribution

/-- Residual coordinate transformation `(x, y) ↦ (x, y - m x)` on `ℝ^d × ℝ`. -/
def errMap {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × ℝ :=
  fun z ↦ (z.1, z.2 - m z.1)

lemma errMap_def {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ) :
    errMap m = fun z ↦ (z.1, z.2 - m z.1) :=
  rfl

@[simp]
lemma errMap_apply {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × ℝ) :
    errMap m z = (z.1, z.2 - m z.1) :=
  rfl

lemma measurable_errMap {d : ℕ} {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : Measurable m) :
    Measurable (errMap m) :=
  measurable_fst.prodMk (measurable_snd.sub (hm.comp measurable_fst))

lemma ae_mem_support_fst {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    ∀ᵐ z ∂P, z.1 ∈ (P.map Prod.fst).support := by
  rw [ae_iff]
  have hpre : {z : EuclideanSpace ℝ (Fin d) × ℝ | ¬z.1 ∈ (P.map Prod.fst).support} =
      Prod.fst ⁻¹' (P.map Prod.fst).supportᶜ :=
    rfl
  rw [hpre, ← Measure.map_apply measurable_fst Measure.isClosed_support.measurableSet.compl,
    Measure.measure_compl_support]

lemma integrable_fst_m_of_bdd {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    [IsProbabilityMeasure P] {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_meas : Measurable m)
    {M : ℝ} (hm_bdd : ∀ x ∈ (P.map Prod.fst).support, |m x| ≤ M) :
    Integrable (fun z ↦ m z.1) P := by
  refine (integrable_const M).mono' (hm_meas.comp measurable_fst).aestronglyMeasurable ?_
  filter_upwards [ae_mem_support_fst P] with z hz
  exact (Real.norm_eq_abs _).trans_le (hm_bdd z.1 hz)

lemma integrable_snd_of_noise_bdd {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    [IsProbabilityMeasure P] {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_meas : Measurable m)
    {M B : ℝ} (hm_bdd : ∀ x ∈ (P.map Prod.fst).support, |m x| ≤ M)
    (hnoise : ∀ᵐ z ∂P, |z.2 - m z.1| ≤ B) :
    Integrable (fun z ↦ z.2 - m z.1) P ∧ Integrable Prod.snd P := by
  have hsub : Integrable (fun z ↦ z.2 - m z.1) P := by
    refine (integrable_const B).mono'
      (measurable_snd.sub (hm_meas.comp measurable_fst)).aestronglyMeasurable ?_
    filter_upwards [hnoise] with z hz
    exact (Real.norm_eq_abs _).trans_le hz
  have hm_int := integrable_fst_m_of_bdd P hm_meas hm_bdd
  have hsnd : Integrable Prod.snd P := by
    have heq : (Prod.snd : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) =
        fun z ↦ (z.2 - m z.1) + m z.1 := by
      ext z; ring
    rw [heq]
    exact hsub.add hm_int
  exact ⟨hsub, hsnd⟩

/-- Under `P_err := P.map (errMap m)`, every measurable cylinder indicator `B₀.indicator 1 z.1`
is orthogonal to the centered residual `z.2`. -/
theorem integral_indicator_mul_snd_errMap_eq_zero {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_meas : Measurable m)
    {M B : ℝ} (hm_bdd : ∀ x ∈ (P.map Prod.fst).support, |m x| ≤ M)
    (hm_ce : P[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[P] fun z ↦ m z.1)
    (hnoise : ∀ᵐ z ∂P, |z.2 - m z.1| ≤ B)
    {B₀ : Set (EuclideanSpace ℝ (Fin d))} (hB₀ : MeasurableSet B₀) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
        B₀.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) z.1 * z.2)
      (P.map (errMap m)) ∧
    ∫ z : EuclideanSpace ℝ (Fin d) × ℝ,
      B₀.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) z.1 * z.2 ∂(P.map (errMap m)) = 0 := by
  have herr_meas : Measurable (errMap m) := measurable_errMap hm_meas
  obtain ⟨hsub_int, hsnd_int⟩ := integrable_snd_of_noise_bdd P hm_meas hm_bdd hnoise
  have hm_int := integrable_fst_m_of_bdd P hm_meas hm_bdd
  let f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    fun z ↦ B₀.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) z.1 * z.2
  have hf_meas : Measurable f :=
    ((measurable_one.indicator hB₀).comp measurable_fst).mul measurable_snd
  have hf_comp_int : Integrable (fun z ↦ f (errMap m z)) P := by
    refine hsub_int.norm.mono' (hf_meas.comp herr_meas).aestronglyMeasurable ?_
    filter_upwards with z
    dsimp [f, errMap]
    rw [abs_mul]
    have h1 : |B₀.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) z.1| ≤ 1 := by
      by_cases hz : z.1 ∈ B₀ <;> simp [hz]
    calc |B₀.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) z.1| * |z.2 - m z.1|
        ≤ 1 * |z.2 - m z.1| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = |z.2 - m z.1| := one_mul _
  have hf_int : Integrable f (P.map (errMap m)) :=
    (integrable_map_measure hf_meas.aestronglyMeasurable herr_meas.aemeasurable).mpr hf_comp_int
  refine ⟨hf_int, ?_⟩
  rw [integral_map herr_meas.aemeasurable hf_meas.aestronglyMeasurable]
  have hcomp_eq : (fun z ↦ f (errMap m z)) =
      (Prod.fst ⁻¹' B₀).indicator (fun z ↦ z.2 - m z.1) := by
    ext z
    dsimp [f, errMap]
    by_cases hz : z.1 ∈ B₀
    · simp [hz]
    · simp [hz]
  rw [hcomp_eq, integral_indicator (measurable_fst hB₀)]
  let m_fst : MeasurableSpace (EuclideanSpace ℝ (Fin d) × ℝ) :=
    MeasurableSpace.comap Prod.fst inferInstance
  have hS_m : MeasurableSet[m_fst] (Prod.fst ⁻¹' B₀) := ⟨B₀, hB₀, rfl⟩
  have hce_int := setIntegral_condExp (m := m_fst) measurable_fst.comap_le hsnd_int hS_m
  have hm_eq : ∫ z in Prod.fst ⁻¹' B₀, P[Prod.snd | m_fst] z ∂P =
      ∫ z in Prod.fst ⁻¹' B₀, m z.1 ∂P :=
    setIntegral_congr_ae (measurable_fst hB₀) (hm_ce.mono fun z hz _ ↦ hz)
  rw [integral_sub hsnd_int.integrableOn hm_int.integrableOn, ← hce_int, hm_eq, sub_self]

end ErrorDistribution

section BallSlabVCTransfer

/-- Empirical supremum discrepancy of the residual measure `P.map (errMap m)` over the product
cylinder indicator class `indicatorClass (prodSetFamily (ratClosedBalls d) A)` at sample size
`n`. -/
noncomputable def errVCDiscrepancy {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (A : Set ℝ) (n : ℕ)
    (ω : ℕ → EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  empiricalSupDiscrepancy (P.map (errMap m))
    (indicatorClass (prodSetFamily (ratClosedBalls d) A)) (fun i : Fin n ↦ errMap m (ω i))

lemma errVCDiscrepancy_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (A : Set ℝ) (n : ℕ)
    (ω : ℕ → EuclideanSpace ℝ (Fin d) × ℝ) :
    errVCDiscrepancy P m A n ω =
      empiricalSupDiscrepancy (P.map (errMap m))
        (indicatorClass (prodSetFamily (ratClosedBalls d) A))
        (fun i : Fin n ↦ errMap m (ω i)) :=
  rfl

lemma errVCDiscrepancy_nonneg {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (A : Set ℝ) (n : ℕ)
    (ω : ℕ → EuclideanSpace ℝ (Fin d) × ℝ) :
    0 ≤ errVCDiscrepancy P m A n ω :=
  empiricalSupDiscrepancy_nonneg _ _ _

private lemma eventually_errVCDiscrepancy_lt {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_meas : Measurable m)
    {A : Set ℝ} (hA : MeasurableSet A)
    {σ : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σ n)
    (hbw : Tendsto (fun n : ℕ ↦ (n : ℝ) * (σ n) ^ (2 * d) / Real.log n) atTop atTop)
    {η : ℝ} (hη : 0 < η) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P), ∀ᶠ n : ℕ in atTop,
      errVCDiscrepancy P m A n ω < η * (σ n) ^ d := by
  let P_err : Measure (EuclideanSpace ℝ (Fin d) × ℝ) := P.map (errMap m)
  have herr_meas : Measurable (errMap m) := measurable_errMap hm_meas
  have hP_err_prob : IsProbabilityMeasure P_err :=
    (Measure.isProbabilityMeasure_map_iff herr_meas.aemeasurable).mpr inferInstance
  let μ : Measure (ℕ → EuclideanSpace ℝ (Fin d) × ℝ) := Measure.infinitePi fun _ : ℕ ↦ P
  let 𝒞 : Set (Set (EuclideanSpace ℝ (Fin d) × ℝ)) := prodSetFamily (ratClosedBalls d) A
  have h𝒞_count : 𝒞.Countable := prodSetFamily_countable (ratClosedBalls_countable d) A
  have h𝒞_meas : ∀ S ∈ 𝒞, MeasurableSet S := fun _ hS ↦
    measurableSet_of_mem_prodSetFamily (fun _ hB ↦ measurableSet_of_mem_ratClosedBalls hB) hA hS
  have h𝒞_vc : HasVCDimLe 𝒞 (d + 2) :=
    hasVCDimLe_prodSetFamily (hasVCDimLe_ratClosedBalls d) A
  have hrad_tend : Tendsto (fun n : ℕ ↦
      2 * √(2 * ((d + 2 : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ)) / (σ n) ^ d)
      atTop (𝓝 0) := by
    have hC : Tendsto (fun n : ℕ ↦
        √((8 * (d + 2 : ℝ) + 8) * Real.log ((n : ℝ) + 1) / (n : ℝ)) / (σ n) ^ d)
        atTop (𝓝 0) :=
      tendsto_sqrt_log_div_sigma_pow hσ_pos hbw _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC
      (Eventually.of_forall fun n ↦ div_nonneg
        (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (pow_pos (hσ_pos n) _).le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog2_le : Real.log 2 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log (by norm_num) (by linarith)
    refine div_le_div_of_nonneg_right ?_ (pow_pos (hσ_pos n) _).le
    rw [show (2 : ℝ) * √(2 * ((d + 2 : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ)) =
        √(4 * (2 * ((d + 2 : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ))) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)], mul_div_assoc']
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n))
    nlinarith
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hrad_tend (η / 2) (half_pos hη)
  let N₀ : ℕ := max 1 N₁
  have htail : ∀ k : ℕ, μ {ω | η * (σ (k + N₀)) ^ d ≤ errVCDiscrepancy P m A (k + N₀) ω} ≤
      ENNReal.ofReal
        (Real.exp (-2 * (η / 2) ^ 2 * (k + N₀ : ℕ) * (σ (k + N₀)) ^ (2 * d))) := by
    intro k
    let n : ℕ := k + N₀
    have hn1 : 1 ≤ n := (le_max_left 1 N₁).trans (Nat.le_add_left N₀ k)
    have hnN₁ : N₁ ≤ n := (le_max_right 1 N₁).trans (Nat.le_add_left N₀ k)
    have hrad_lt :
        2 * √(2 * (((d + 2 : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ)) ≤
          (η / 2) * (σ n) ^ d := by
      have h0 := hN₁ n hnN₁
      have hnn : 0 ≤ 2 * √(2 * ((d + 2 : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ)) /
          (σ n) ^ d :=
        div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (pow_pos (hσ_pos n) _).le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h0
      push_cast
      exact (div_lt_iff₀ (pow_pos (hσ_pos n) d)).mp h0 |>.le
    let proj : (ℕ → EuclideanSpace ℝ (Fin d) × ℝ) → (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
      fun ω i ↦ errMap m (ω i)
    have hproj : Measurable proj :=
      measurable_pi_iff.mpr fun i ↦ herr_meas.comp (measurable_pi_apply (i : ℕ))
    let Ev : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
      {x | 2 * √(2 * (((d + 2 : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ)) +
          (η / 2) * (σ n) ^ d ≤
        empiricalSupDiscrepancy P_err (indicatorClass 𝒞) x}
    have hEv_meas : MeasurableSet Ev := measurableSet_le measurable_const
      (measurable_empiricalSupDiscrepancy P_err h𝒞_count.indicatorClass
        fun _ hf ↦ measurable_of_mem_indicatorClass h𝒞_meas hf)
    have hsub : {ω | η * (σ n) ^ d ≤ errVCDiscrepancy P m A n ω} ⊆ proj ⁻¹' Ev := fun ω hω ↦ by
      change η * (σ n) ^ d ≤ empiricalSupDiscrepancy P_err (indicatorClass 𝒞) (proj ω) at hω
      change 2 * √(2 * (((d + 2 : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ)) +
          (η / 2) * (σ n) ^ d ≤
        empiricalSupDiscrepancy P_err (indicatorClass 𝒞) (proj ω)
      linarith
    have hmap_apply : μ (proj ⁻¹' Ev) = (Measure.pi fun _ : Fin n ↦ P_err) Ev := by
      rw [← Measure.map_apply hproj hEv_meas]
      exact congrFun (congrArg DFunLike.coe (map_infinitePi_prefix_map P herr_meas n)) Ev
    have hvc := h𝒞_vc.measureReal_empiricalSupDiscrepancy_indicatorClass_fin_ge_le P_err hn1
      h𝒞_count h𝒞_meas (t := (η / 2) * (σ n) ^ d)
      (mul_nonneg (half_pos hη).le (pow_pos (hσ_pos n) _).le)
    have hprob_le : (Measure.pi fun _ : Fin n ↦ P_err) Ev ≤
        ENNReal.ofReal (Real.exp (-2 * (n : ℝ) * ((η / 2) * (σ n) ^ d) ^ 2)) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ Ev)]
      exact ENNReal.ofReal_le_ofReal hvc
    have hexp_eq : -2 * (n : ℝ) * ((η / 2) * (σ n) ^ d) ^ 2 =
        -2 * (η / 2) ^ 2 * (n : ℝ) * (σ n) ^ (2 * d) := by
      rw [mul_pow, ← pow_mul, mul_comm d 2]; ring
    rw [hexp_eq] at hprob_le
    exact (measure_mono hsub).trans (hmap_apply.trans_le hprob_le)
  have hsum_ne_top :
      (∑' k : ℕ, μ {ω | η * (σ (k + N₀)) ^ d ≤ errVCDiscrepancy P m A (k + N₀) ω}) ≠ ⊤ := by
    have hsum_exp := summable_exp_neg_mul_sigma_pow hbw (c := 2 * (η / 2) ^ 2) (by positivity)
    have hsum_shift : Summable (fun k : ℕ ↦
        Real.exp (-2 * (η / 2) ^ 2 * (k + N₀ : ℕ) * (σ (k + N₀)) ^ (2 * d))) := by
      have hsub := hsum_exp.comp_injective (add_left_injective N₀)
      refine hsub.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      congr 1; push_cast; ring
    have hsum_enn : (∑' k : ℕ, ENNReal.ofReal
        (Real.exp (-2 * (η / 2) ^ 2 * (k + N₀ : ℕ) * (σ (k + N₀)) ^ (2 * d)))) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hsum_shift]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hsum_enn (tsum_le_tsum htail)
  filter_upwards [ae_eventually_notMem hsum_ne_top] with ω hω
  rw [eventually_atTop] at hω ⊢
  obtain ⟨K₀, hK₀⟩ := hω
  refine ⟨K₀ + N₀, fun n hn ↦ ?_⟩
  have hnN₀ : N₀ ≤ n := le_trans (Nat.le_add_left N₀ K₀) hn
  have hsub_eq : (n - N₀) + N₀ = n := Nat.sub_add_cancel hnN₀
  have hk := hK₀ (n - N₀) (by omega)
  rw [hsub_eq] at hk
  exact not_le.mp hk

/-- Almost sure convergence of `(σ_n)⁻ᵈ * errVCDiscrepancy P m A n ω → 0` for any measurable
vertical slab `A : Set ℝ`. -/
theorem ae_tendsto_errVCDiscrepancy_div_sigma_pow {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_meas : Measurable m)
    {A : Set ℝ} (hA : MeasurableSet A)
    {σ : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σ n)
    (hbw : Tendsto (fun n : ℕ ↦ (n : ℝ) * (σ n) ^ (2 * d) / Real.log n) atTop atTop) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P),
      Tendsto (fun n : ℕ ↦ errVCDiscrepancy P m A n ω / (σ n) ^ d) atTop (𝓝 0) := by
  have hall : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P), ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      errVCDiscrepancy P m A n ω < (1 / ((k : ℝ) + 1)) * (σ n) ^ d := by
    rw [ae_all_iff]
    intro k
    exact eventually_errVCDiscrepancy_lt P hm_meas hA hσ_pos hbw (by positivity)
  filter_upwards [hall] with ω hω
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨k, hk⟩ := exists_nat_gt η⁻¹
  have hinv_lt : 1 / ((k : ℝ) + 1) < η := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [one_div, inv_lt_comm₀ hk_pos hη]
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω k)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnn : 0 ≤ errVCDiscrepancy P m A n ω / (σ n) ^ d :=
    div_nonneg (errVCDiscrepancy_nonneg P m A n ω) (pow_pos (hσ_pos n) _).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hlt := (div_lt_iff₀ (pow_pos (hσ_pos n) d)).mpr (hN n hn)
  exact hlt.trans hinv_lt

private lemma errMap_fst_real_mono {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_meas : Measurable m)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : MeasurableSet C) (A : Set ℝ) :
    (P.map (errMap m)).real (C ×ˢ A) ≤ (P.map Prod.fst).real C := by
  have herr_meas : Measurable (errMap m) := measurable_errMap hm_meas
  have hfst_map : (P.map (errMap m)).map Prod.fst = P.map Prod.fst := by
    rw [Measure.map_map measurable_fst herr_meas]
    rfl
  calc (P.map (errMap m)).real (C ×ˢ A)
      ≤ (P.map (errMap m)).real (Prod.fst ⁻¹' C) := measureReal_mono fun z hz ↦ hz.1
    _ = ((P.map (errMap m)).map Prod.fst).real C := (map_measureReal_apply measurable_fst hC).symm
    _ = (P.map Prod.fst).real C := by rw [hfst_map]

private lemma errMap_real_sdiff_le {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_meas : Measurable m)
    {B_lo B_hi : Set (EuclideanSpace ℝ (Fin d))} (hB_lo : MeasurableSet B_lo)
    (hB_hi : MeasurableSet B_hi) (hsub : B_lo ⊆ B_hi)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (P.map (errMap m)).real (B_hi ×ˢ A) - (P.map (errMap m)).real (B_lo ×ˢ A) ≤
      (P.map Prod.fst).real (B_hi \ B_lo) := by
  let P_err : Measure (EuclideanSpace ℝ (Fin d) × ℝ) := P.map (errMap m)
  have hP_err_prob : IsProbabilityMeasure P_err :=
    (Measure.isProbabilityMeasure_map_iff (measurable_errMap hm_meas).aemeasurable).mpr
      inferInstance
  have hsub_prod : B_lo ×ˢ A ⊆ B_hi ×ˢ A := Set.prod_mono_left hsub
  have hdiff_eq : B_hi ×ˢ A \ B_lo ×ˢ A = (B_hi \ B_lo) ×ˢ A := by
    ext ⟨u, y⟩
    simp only [Set.mem_sdiff, Set.mem_prod, not_and]
    tauto
  have hdiff : P_err.real (B_hi ×ˢ A) - P_err.real (B_lo ×ˢ A) =
      P_err.real ((B_hi \ B_lo) ×ˢ A) := by
    rw [Measure.real_def, Measure.real_def, Measure.real_def,
      ← ENNReal.toReal_sub_of_le (measure_mono hsub_prod) (measure_ne_top P_err _),
      ← measure_sdiff hsub_prod (hB_lo.prod hA).nullMeasurableSet (measure_ne_top P_err _),
      hdiff_eq]
  rw [hdiff]
  exact errMap_fst_real_mono P hm_meas (hB_hi.diff hB_lo) A

private lemma errMap_sandwich_abs_le {d n : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_meas : Measurable m)
    (hn : 1 ≤ n) (ω : ℕ → EuclideanSpace ℝ (Fin d) × ℝ)
    {A : Set ℝ} (hA : MeasurableSet A)
    {E B_lo B_hi : Set (EuclideanSpace ℝ (Fin d))}
    (hB_lo : B_lo = ∅ ∨ B_lo ∈ ratClosedBalls d)
    (hB_hi : B_hi ∈ ratClosedBalls d)
    (hsub_lo : B_lo ⊆ E) (hsub_hi : E ⊆ B_hi) :
    |empiricalExpectation (fun i : Fin n ↦ errMap m (ω i)) ((E ×ˢ A).indicator 1) -
        (P.map (errMap m)).real (E ×ˢ A)| ≤
      errVCDiscrepancy P m A n ω + (P.map Prod.fst).real (B_hi \ B_lo) := by
  let P_err : Measure (EuclideanSpace ℝ (Fin d) × ℝ) := P.map (errMap m)
  have herr_meas : Measurable (errMap m) := measurable_errMap hm_meas
  have hP_err_prob : IsProbabilityMeasure P_err :=
    (Measure.isProbabilityMeasure_map_iff herr_meas.aemeasurable).mpr inferInstance
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let emp : Set (EuclideanSpace ℝ (Fin d)) → ℝ := fun B ↦
    empiricalExpectation (fun i : Fin n ↦ errMap m (ω i)) ((B ×ˢ A).indicator 1)
  have hemp_mono : ∀ {B₁ B₂ : Set (EuclideanSpace ℝ (Fin d))}, B₁ ⊆ B₂ → emp B₁ ≤ emp B₂ :=
    fun {B₁ B₂} hB ↦ empiricalExpectation_mono fun i ↦ by
      by_cases hi : errMap m (ω i) ∈ B₁ ×ˢ A
      · have hi2 : errMap m (ω i) ∈ B₂ ×ˢ A := Set.prod_mono_left hB hi
        rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi2]
      · rw [Set.indicator_of_notMem hi]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hpop_mono : ∀ {B₁ B₂ : Set (EuclideanSpace ℝ (Fin d))},
      B₁ ⊆ B₂ → P_err.real (B₁ ×ˢ A) ≤ P_err.real (B₂ ×ˢ A) :=
    fun hB ↦ measureReal_mono (Set.prod_mono_left hB)
  have hbdd_D : BddAbove ((fun f ↦
      |empiricalExpectation (fun i : Fin n ↦ errMap m (ω i)) f - ∫ z, f z ∂P_err|) ''
        indicatorClass (prodSetFamily (ratClosedBalls d) A)) :=
    bddAbove_empiricalSupDiscrepancy_of_osc P_err
      (fun _ hf ↦ (integrable_const (1 : ℝ)).mono'
        (measurable_of_mem_indicatorClass (fun _ hS ↦
          measurableSet_of_mem_prodSetFamily (fun _ hB ↦ measurableSet_of_mem_ratClosedBalls hB)
            hA hS) hf).aestronglyMeasurable
        (ae_of_all _ fun z ↦
          (Real.norm_eq_abs _).trans_le (abs_le_one_of_mem_indicatorClass hf z)))
      (fun _ hf a b ↦ abs_sub_le_one_of_mem_indicatorClass hf a b) _
  have hdisc_hi : |emp B_hi - P_err.real (B_hi ×ˢ A)| ≤ errVCDiscrepancy P m A n ω := by
    have hmem : B_hi ×ˢ A ∈ prodSetFamily (ratClosedBalls d) A := ⟨B_hi, hB_hi, rfl⟩
    have hdisc := abs_sub_le_empiricalSupDiscrepancy hbdd_D (indicator_mem_indicatorClass hmem)
    rwa [integral_indicator_one ((measurableSet_of_mem_ratClosedBalls hB_hi).prod hA)] at hdisc
  have hdisc_lo : |emp B_lo - P_err.real (B_lo ×ˢ A)| ≤ errVCDiscrepancy P m A n ω := by
    rcases hB_lo with rfl | hB_lo_mem
    · have h0 : emp ∅ = 0 := by
        simp [emp, empiricalExpectation_def]
      rw [h0, Set.empty_prod, measureReal_empty, sub_zero, abs_zero]
      exact errVCDiscrepancy_nonneg P m A n ω
    · have hmem : B_lo ×ˢ A ∈ prodSetFamily (ratClosedBalls d) A := ⟨B_lo, hB_lo_mem, rfl⟩
      have hdisc := abs_sub_le_empiricalSupDiscrepancy hbdd_D (indicator_mem_indicatorClass hmem)
      rwa [integral_indicator_one
        ((measurableSet_of_mem_ratClosedBalls hB_lo_mem).prod hA)] at hdisc
  have hB_lo_meas : MeasurableSet B_lo := by
    rcases hB_lo with rfl | hB_lo_mem
    · exact MeasurableSet.empty
    · exact measurableSet_of_mem_ratClosedBalls hB_lo_mem
  have hsdiff := errMap_real_sdiff_le P hm_meas hB_lo_meas
    (measurableSet_of_mem_ratClosedBalls hB_hi) (hsub_lo.trans hsub_hi) hA
  have h1 : emp E - P_err.real (E ×ˢ A) ≤
      errVCDiscrepancy P m A n ω + (P.map Prod.fst).real (B_hi \ B_lo) := by
    have hhi_abs := (abs_sub_le_iff.mp hdisc_hi).1
    calc emp E - P_err.real (E ×ˢ A)
        ≤ emp B_hi - P_err.real (B_lo ×ˢ A) := sub_le_sub (hemp_mono hsub_hi) (hpop_mono hsub_lo)
      _ = (emp B_hi - P_err.real (B_hi ×ˢ A)) +
            (P_err.real (B_hi ×ˢ A) - P_err.real (B_lo ×ˢ A)) := by ring
      _ ≤ errVCDiscrepancy P m A n ω + (P.map Prod.fst).real (B_hi \ B_lo) :=
          add_le_add hhi_abs hsdiff
  have h2 : P_err.real (E ×ˢ A) - emp E ≤
      errVCDiscrepancy P m A n ω + (P.map Prod.fst).real (B_hi \ B_lo) := by
    have hlo_abs := (abs_sub_le_iff.mp hdisc_lo).2
    calc P_err.real (E ×ˢ A) - emp E
        ≤ P_err.real (B_hi ×ˢ A) - emp B_lo := sub_le_sub (hpop_mono hsub_hi) (hemp_mono hsub_lo)
      _ = (P_err.real (B_lo ×ˢ A) - emp B_lo) +
            (P_err.real (B_hi ×ˢ A) - P_err.real (B_lo ×ˢ A)) := by ring
      _ ≤ errVCDiscrepancy P m A n ω + (P.map Prod.fst).real (B_hi \ B_lo) :=
          add_le_add hlo_abs hsdiff
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform ball–slab VC discrepancy transfer on the compact support of `P.map Prod.fst`,
without assuming boundedness of the Lebesgue density `p`. -/
theorem uniform_ball_slab_transfer {d : ℕ} (hd : 1 ≤ d)
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    (hcomp : IsCompact (P.map Prod.fst).support)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp_nn : ∀ x, 0 ≤ p x) (hp_meas : Measurable p)
    (hPX_eq : P.map Prod.fst = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)))
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_meas : Measurable m)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ {A : Set ℝ}, MeasurableSet A → ∀ {n : ℕ}, 1 ≤ n →
      ∀ {ω : ℕ → EuclideanSpace ℝ (Fin d) × ℝ},
        (∀ i : ℕ, (ω i).1 ∈ (P.map Prod.fst).support) →
        ∀ x ∈ (P.map Prod.fst).support,
        ∀ E : Set (EuclideanSpace ℝ (Fin d)),
          (E = ∅ ∨ E = Set.univ ∨
            ∃ r : ℝ, E = Metric.closedBall x r ∨ E = Metric.ball x r) →
          |empiricalExpectation (fun i : Fin n ↦ errMap m (ω i)) ((E ×ˢ A).indicator 1) -
            (P.map (errMap m)).real (E ×ˢ A)| ≤
            errVCDiscrepancy P m A n ω + ε := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let S : Set (EuclideanSpace ℝ (Fin d)) := (P.map Prod.fst).support
  let P_err : Measure (EuclideanSpace ℝ (Fin d) × ℝ) := P.map (errMap m)
  have hPX_prob : IsProbabilityMeasure (P.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have herr_meas : Measurable (errMap m) := measurable_errMap hm_meas
  have hP_err_prob : IsProbabilityMeasure P_err :=
    (Measure.isProbabilityMeasure_map_iff herr_meas.aemeasurable).mpr inferInstance
  obtain ⟨R₀, hR₀⟩ := hcomp.isBounded.subset_closedBall 0
  let R_X : ℝ := max R₀ 1
  have hRX_ge1 : 1 ≤ R_X := le_max_right R₀ 1
  have hS_sub : S ⊆ Metric.closedBall 0 R_X :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  obtain ⟨B_univ, hB_univ_mem, hB_univ_sup, _⟩ :=
    exists_ratClosedBall_superset (0 : EuclideanSpace ℝ (Fin d)) (by positivity : 0 ≤ R_X)
      zero_lt_one
  have hS_univ : S ⊆ B_univ := hS_sub.trans hB_univ_sup
  obtain ⟨δ_n, hδn_pos, hδn_ac⟩ :=
    exists_volume_lt_measureReal_lt (P.map Prod.fst) hp_nn hp_meas hPX_eq hε
  let c_d : ℝ := √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hcd_nn : 0 ≤ c_d := div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
    (Real.Gamma_nonneg_of_nonneg (by positivity))
  let C_shell : ℝ := c_d * d * (2 * R_X + 2) ^ (d - 1)
  have hCshell_nn : 0 ≤ C_shell := mul_nonneg (mul_nonneg hcd_nn (Nat.cast_nonneg d))
    (pow_nonneg (by linarith) _)
  let C_max : ℝ := max c_d C_shell + 1
  have hCmax_pos : 0 < C_max := by positivity
  let δ' : ℝ := min (1 / 2) (δ_n / (4 * C_max))
  have hδ'_pos : 0 < δ' := lt_min (by norm_num) (by positivity)
  have hδ'_half : δ' ≤ 1 / 2 := min_le_left _ _
  have h2δ'_le1 : 2 * δ' ≤ 1 := by linarith
  have h2δ'_bound : C_max * (2 * δ') ≤ δ_n / 2 := by
    have h1 : δ' ≤ δ_n / (4 * C_max) := min_le_right _ _
    calc C_max * (2 * δ') ≤ C_max * (2 * (δ_n / (4 * C_max))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 zero_le_two) hCmax_pos.le
      _ = δ_n / 2 := by field_simp [hCmax_pos.ne']; norm_num
  have hcd_pow_lt : (2 * δ') ^ d * c_d < δ_n := by
    have hpow : (2 * δ') ^ d ≤ 2 * δ' := by
      have := pow_le_pow_of_le_one (by positivity : 0 ≤ 2 * δ') h2δ'_le1 hd
      simpa using this
    have hcd_le : c_d ≤ C_max :=
      (le_max_left c_d C_shell).trans (le_add_of_nonneg_right zero_le_one)
    calc (2 * δ') ^ d * c_d ≤ (2 * δ') * C_max :=
          mul_le_mul hpow hcd_le hcd_nn (by positivity)
      _ = C_max * (2 * δ') := by ring
      _ ≤ δ_n / 2 := h2δ'_bound
      _ < δ_n := half_lt_self hδn_pos
  have hshell_lt : C_shell * (2 * δ') < δ_n := by
    have hcs_le : C_shell ≤ C_max :=
      (le_max_right c_d C_shell).trans (le_add_of_nonneg_right zero_le_one)
    calc C_shell * (2 * δ') ≤ C_max * (2 * δ') :=
          mul_le_mul_of_nonneg_right hcs_le (by positivity)
      _ ≤ δ_n / 2 := h2δ'_bound
      _ < δ_n := half_lt_self hδn_pos
  intro A hA n hn ω hω_supp x hx E hE
  have hsup_eq : ∀ {E' : Set (EuclideanSpace ℝ (Fin d))}, S ⊆ E' →
      |empiricalExpectation (fun i : Fin n ↦ errMap m (ω i)) ((E' ×ˢ A).indicator 1) -
          P_err.real (E' ×ˢ A)| ≤ errVCDiscrepancy P m A n ω + ε := by
    intro E' hS_E'
    have hemp_eq : empiricalExpectation (fun i : Fin n ↦ errMap m (ω i)) ((E' ×ˢ A).indicator 1) =
        empiricalExpectation (fun i : Fin n ↦ errMap m (ω i)) ((B_univ ×ˢ A).indicator 1) := by
      rw [empiricalExpectation_def, empiricalExpectation_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_S : (errMap m (ω i)).1 ∈ S := hω_supp i
      have hi1 : (errMap m (ω i)).1 ∈ E' := hS_E' hi_S
      have hi2 : (errMap m (ω i)).1 ∈ B_univ := hS_univ hi_S
      by_cases hy : (errMap m (ω i)).2 ∈ A
      · have h1 : errMap m (ω i) ∈ E' ×ˢ A := ⟨hi1, hy⟩
        have h2 : errMap m (ω i) ∈ B_univ ×ˢ A := ⟨hi2, hy⟩
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : errMap m (ω i) ∉ E' ×ˢ A := fun h ↦ hy h.2
        have h2 : errMap m (ω i) ∉ B_univ ×ˢ A := fun h ↦ hy h.2
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    have hnull_compl : P_err (Prod.fst ⁻¹' Sᶜ) = 0 := by
      have hfst_map : P_err.map Prod.fst = P.map Prod.fst := by
        rw [Measure.map_map measurable_fst herr_meas]; rfl
      rw [← Measure.map_apply measurable_fst Measure.isClosed_support.measurableSet.compl,
        hfst_map, Measure.measure_compl_support]
    have hreal_compl : P_err.real (Prod.fst ⁻¹' Sᶜ) = 0 := by
      rw [Measure.real_def, hnull_compl, ENNReal.toReal_zero]
    have hpop_eq : P_err.real (E' ×ˢ A) = P_err.real (B_univ ×ˢ A) := by
      have hsub1 : E' ×ˢ A ⊆ B_univ ×ˢ A ∪ Prod.fst ⁻¹' Sᶜ := fun z hz ↦ by
        by_cases hzS : z.1 ∈ S
        · exact Or.inl ⟨hS_univ hzS, hz.2⟩
        · exact Or.inr hzS
      have hsub2 : B_univ ×ˢ A ⊆ E' ×ˢ A ∪ Prod.fst ⁻¹' Sᶜ := fun z hz ↦ by
        by_cases hzS : z.1 ∈ S
        · exact Or.inl ⟨hS_E' hzS, hz.2⟩
        · exact Or.inr hzS
      have h1 : P_err.real (E' ×ˢ A) ≤ P_err.real (B_univ ×ˢ A) := by
        calc P_err.real (E' ×ˢ A) ≤ P_err.real (B_univ ×ˢ A ∪ Prod.fst ⁻¹' Sᶜ) :=
              measureReal_mono hsub1
          _ ≤ P_err.real (B_univ ×ˢ A) + P_err.real (Prod.fst ⁻¹' Sᶜ) :=
              measureReal_union_le _ _
          _ = P_err.real (B_univ ×ˢ A) := by rw [hreal_compl, add_zero]
      have h2 : P_err.real (B_univ ×ˢ A) ≤ P_err.real (E' ×ˢ A) := by
        calc P_err.real (B_univ ×ˢ A) ≤ P_err.real (E' ×ˢ A ∪ Prod.fst ⁻¹' Sᶜ) :=
              measureReal_mono hsub2
          _ ≤ P_err.real (E' ×ˢ A) + P_err.real (Prod.fst ⁻¹' Sᶜ) :=
              measureReal_union_le _ _
          _ = P_err.real (E' ×ˢ A) := by rw [hreal_compl, add_zero]
      exact le_antisymm h1 h2
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hbdd_D : BddAbove ((fun f ↦
        |empiricalExpectation (fun i : Fin n ↦ errMap m (ω i)) f - ∫ z, f z ∂P_err|) ''
          indicatorClass (prodSetFamily (ratClosedBalls d) A)) :=
      bddAbove_empiricalSupDiscrepancy_of_osc P_err
        (fun _ hf ↦ (integrable_const (1 : ℝ)).mono'
          (measurable_of_mem_indicatorClass (fun _ hS ↦
            measurableSet_of_mem_prodSetFamily (fun _ hB ↦ measurableSet_of_mem_ratClosedBalls hB)
              hA hS) hf).aestronglyMeasurable
          (ae_of_all _ fun z ↦
            (Real.norm_eq_abs _).trans_le (abs_le_one_of_mem_indicatorClass hf z)))
        (fun _ hf a b ↦ abs_sub_le_one_of_mem_indicatorClass hf a b) _
    have hmem : B_univ ×ˢ A ∈ prodSetFamily (ratClosedBalls d) A := ⟨B_univ, hB_univ_mem, rfl⟩
    have hdisc := abs_sub_le_empiricalSupDiscrepancy hbdd_D (indicator_mem_indicatorClass hmem)
    rw [integral_indicator_one
      ((measurableSet_of_mem_ratClosedBalls hB_univ_mem).prod hA)] at hdisc
    rw [hemp_eq, hpop_eq]
    exact hdisc.trans (le_add_of_nonneg_right hε.le)
  rcases hE with rfl | rfl | ⟨r, hr_eq⟩
  · have h0 : empiricalExpectation (fun i : Fin n ↦ errMap m (ω i))
        (((∅ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ A).indicator 1) = 0 := by
      simp [empiricalExpectation_def]
    rw [h0, Set.empty_prod, measureReal_empty, sub_zero, abs_zero]
    exact add_nonneg (errVCDiscrepancy_nonneg P m A n ω) hε.le
  · exact hsup_eq (Set.subset_univ S)
  · by_cases hbig : 2 * R_X + 1 < r
    · have hS_ball : S ⊆ Metric.ball x r := fun y hy ↦ by
        rw [Metric.mem_ball]
        have hyR : dist y 0 ≤ R_X := Metric.mem_closedBall.mp (hS_sub hy)
        have hxR : dist x 0 ≤ R_X := Metric.mem_closedBall.mp (hS_sub hx)
        have htri : dist y x ≤ dist y 0 + dist 0 x := dist_triangle y 0 x
        rw [dist_comm 0 x] at htri
        linarith
      have hS_E : S ⊆ E := by
        rcases hr_eq with rfl | rfl
        · exact hS_ball.trans Metric.ball_subset_closedBall
        · exact hS_ball
      exact hsup_eq hS_E
    · have hr_le : r ≤ 2 * R_X + 1 := not_lt.mp hbig
      by_cases hr_neg : r < 0
      · have hE_empty : E = ∅ := by
          rcases hr_eq with rfl | rfl
          · exact Metric.closedBall_eq_empty.mpr hr_neg
          · exact Metric.ball_eq_empty.mpr hr_neg.le
        rw [hE_empty]
        have h0 : empiricalExpectation (fun i : Fin n ↦ errMap m (ω i))
            (((∅ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ A).indicator 1) = 0 := by
          simp [empiricalExpectation_def]
        rw [h0, Set.empty_prod, measureReal_empty, sub_zero, abs_zero]
        exact add_nonneg (errVCDiscrepancy_nonneg P m A n ω) hε.le
      · have hr_nn : 0 ≤ r := not_lt.mp hr_neg
        by_cases hr_small : r ≤ δ'
        · obtain ⟨B_hi, hB_hi_mem, hB_hi_sub, hB_hi_sup⟩ :=
            exists_ratClosedBall_superset x hδ'_pos.le hδ'_pos
          have hE_sub_hi : E ⊆ B_hi := by
            have hE_cb : E ⊆ Metric.closedBall x δ' := by
              rcases hr_eq with rfl | rfl
              · exact Metric.closedBall_subset_closedBall hr_small
              · exact Metric.ball_subset_closedBall.trans
                  (Metric.closedBall_subset_closedBall hr_small)
            exact hE_cb.trans hB_hi_sub
          have hvol_lt : volume B_hi < ENNReal.ofReal δ_n := by
            have hvol_cb : volume (Metric.closedBall x (δ' + δ')) =
                ENNReal.ofReal ((2 * δ') ^ d * c_d) := by
              rw [show δ' + δ' = 2 * δ' by ring, EuclideanSpace.volume_closedBall,
                Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
            exact (measure_mono hB_hi_sup).trans_lt
              (hvol_cb ▸ (ENNReal.ofReal_lt_ofReal_iff hδn_pos).mpr hcd_pow_lt)
          have hPX_lt : (P.map Prod.fst).real B_hi < ε :=
            hδn_ac B_hi (measurableSet_of_mem_ratClosedBalls hB_hi_mem) hvol_lt
          have hs := errMap_sandwich_abs_le P hm_meas hn ω hA (Or.inl rfl) hB_hi_mem
            (Set.empty_subset E) hE_sub_hi
          rw [Set.sdiff_empty] at hs
          exact hs.trans (add_le_add le_rfl hPX_lt.le)
        · have hr_gt : δ' < r := not_le.mp hr_small
          have hr_pos : 0 < r := hδ'_pos.trans hr_gt
          obtain ⟨B_lo, hB_lo_mem, hB_lo_sub, hB_lo_sup⟩ :=
            exists_ratClosedBall_subset_ball x hr_pos hδ'_pos
          obtain ⟨B_hi, hB_hi_mem, hB_hi_sub, hB_hi_sup⟩ :=
            exists_ratClosedBall_superset x hr_pos.le hδ'_pos
          have hlo_sub_E : B_lo ⊆ E := by
            rcases hr_eq with rfl | rfl
            · exact hB_lo_sup.trans Metric.ball_subset_closedBall
            · exact hB_lo_sup
          have hE_sub_hi : E ⊆ B_hi := by
            rcases hr_eq with rfl | rfl
            · exact hB_hi_sub
            · exact Metric.ball_subset_closedBall.trans hB_hi_sub
          have hdiff_sub :
              B_hi \ B_lo ⊆ Metric.closedBall x (r + δ') \ Metric.closedBall x (r - δ') :=
            fun z ⟨hz1, hz2⟩ ↦ ⟨hB_hi_sup hz1, fun hcb ↦ hz2 (hB_lo_sub hcb)⟩
          have hvol_shell := volume_closedBall_diff_le hd x (by linarith : 0 ≤ r - δ')
            (by linarith : r - δ' ≤ r + δ') (by linarith : r + δ' ≤ 2 * R_X + 2)
          have hfin : volume (Metric.closedBall x (r + δ')) ≠ ⊤ := by
            rw [EuclideanSpace.volume_closedBall]
            exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
              ENNReal.ofReal_ne_top
          have hvol_real_lt : volume.real (B_hi \ B_lo) < δ_n := by
            have hshell_fin :
                volume (Metric.closedBall x (r + δ') \ Metric.closedBall x (r - δ')) ≠ ⊤ :=
              ne_top_of_le_ne_top hfin (measure_mono Set.sdiff_subset)
            have hmono_real :
                volume.real (B_hi \ B_lo) ≤
                  volume.real (Metric.closedBall x (r + δ') \ Metric.closedBall x (r - δ')) := by
              rw [Measure.real_def, Measure.real_def]
              exact ENNReal.toReal_mono hshell_fin (measure_mono hdiff_sub)
            calc volume.real (B_hi \ B_lo)
                ≤ volume.real (Metric.closedBall x (r + δ') \ Metric.closedBall x (r - δ')) :=
                  hmono_real
              _ ≤ C_shell * ((r + δ') - (r - δ')) := hvol_shell
              _ = C_shell * (2 * δ') := by ring
              _ < δ_n := hshell_lt
          have hvol_lt : volume (B_hi \ B_lo) < ENNReal.ofReal δ_n := by
            have hfin_diff : volume (B_hi \ B_lo) ≠ ⊤ :=
              ne_top_of_le_ne_top hfin (measure_mono (Set.sdiff_subset.trans hB_hi_sup))
            rw [← ENNReal.ofReal_toReal hfin_diff]
            exact (ENNReal.ofReal_lt_ofReal_iff hδn_pos).mpr hvol_real_lt
          have hPX_lt : (P.map Prod.fst).real (B_hi \ B_lo) < ε :=
            hδn_ac (B_hi \ B_lo)
              ((measurableSet_of_mem_ratClosedBalls hB_hi_mem).diff
                (measurableSet_of_mem_ratClosedBalls hB_lo_mem)) hvol_lt
          have hs := errMap_sandwich_abs_le P hm_meas hn ω hA (Or.inr hB_lo_mem) hB_hi_mem
            hlo_sub_E hE_sub_hi
          exact hs.trans (add_le_add le_rfl hPX_lt.le)

end BallSlabVCTransfer

end Papers.arxiv_2406_04068
