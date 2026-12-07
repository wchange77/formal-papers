module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawei Ge, Debarghya Mukherjee, Jianqing
   Fan, "Optimal Aggregation of Prediction Intervals under Unsupervised Domain Shift",
   arXiv:2405.10302 (v1), https://arxiv.org/abs/2405.10302. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2405_10302.Defs
public import Papers.arxiv_2405_10302.ShrinkageAndChernoff

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Counterexamples and Sharpness Witnesses

Machine-checked counterexamples and sharpness witnesses for the side conditions and constants in
`DensityRatioWidth.lean`, `DensityRatioCoverage.lean`, `ShrinkageAndChernoff.lean`, and
`OptimalTransport.lean` on Ge, Mukherjee, and Fan (`arXiv:2405.10302v1`):

- **Signed-class oscillation sharpness** (`thm:width_known_mean`, `Appendix.tex:55`, when dropping
  the standing convention `0 ≤ f` to signed `|f| ≤ B_ℱ`):
  - `Papers.«arxiv-2405.10302».erratum_width_signed_oscillation_four`
  - `Papers.«arxiv-2405.10302».erratum_width_signed_oscillation_exceeds_two_B`
  - `Papers.«arxiv-2405.10302».erratum_width_signed_tail_violation`
- **Algorithm 1 coverage** (`thm:PI_coverage`, `Density_ratio_3.tex:139`, `Appendix.tex:284, 315`):
  - `Papers.«arxiv-2405.10302».erratum_PI_coverage_atomic_jump`
  - `Papers.«arxiv-2405.10302».erratum_PI_coverage_jump_needs_W_prime`
  - `Papers.«arxiv-2405.10302».erratum_half_sample_hoeffding_exponent`
- **Algorithm 2 shrinkage tail bound** (`lem:lambda_less_1`, `OT_2.tex:97`):
  - `Papers.«arxiv-2405.10302».erratum_lambda_less_1_p_ge_alpha`
  - `Papers.«arxiv-2405.10302».erratum_lambda_less_1_large_deviation`
- **Algorithm 2 target coverage** (`thm:OT_alpha`, `OT_2.tex:113`, `Appendix.tex:525, 562-563`):
  - `Papers.«arxiv-2405.10302».erratum_OT_alpha_bounded_density_not_sq_lipschitz`
  - `Papers.«arxiv-2405.10302».erratum_OT_alpha_empirical_exceeds_alpha`
  - `Papers.«arxiv-2405.10302».erratum_OT_alpha_T2_needs_lambda_le_one`

## Source correspondence

- `Appendix.tex:55` (`thm:width_known_mean`): sharpness of `4 B_ℱ` vs `2 B_ℱ` when dropping
  `0 ≤ f ≤ B_ℱ` (`Preliminary.tex:36-42`) to signed `|f| ≤ B_ℱ`.
- `Density_ratio_3.tex:139`, `Appendix.tex:284, 315` (`thm:PI_coverage`): conditional atomlessness,
  `W' / m` empirical step size, and half-sample Hoeffding factor `√(t / n_S)`.
- `OT_2.tex:97` (`lem:lambda_less_1`): multiplicative Chernoff restriction `p < α ≤ 2 p`.
- `OT_2.tex:113`, `Appendix.tex:525, 562-563` (`thm:OT_alpha`): squared-response conditional CDF
  Lipschitz regularity, `α ≤ G(λ*) ≤ α + 1 / m`, and retaining `λ*` in `T_2`.

See `README.md ## Formalization Notes` for full details on Theorem 2, Lemma 2, and Theorem 4.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2405_10302

public section

/-! ### 0. Shared Helpers -/

section Helpers

private lemma isProb_two_dirac {α : Type*} [MeasurableSpace α] (x y : α) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsProbabilityMeasure
      (ENNReal.ofReal a • Measure.dirac x + ENNReal.ofReal b • Measure.dirac y) :=
  ⟨by simp [← ENNReal.ofReal_add ha hb, hab]⟩

private lemma isCovariateShift_self_prod {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsCovariateShift (μ.prod ν) (μ.prod ν) (fun _ ↦ 1) 1 := by
  let κ : Kernel α ℝ := Kernel.const α ν
  have hPfst : (μ.prod ν).map Prod.fst = μ := by rw [Measure.map_fst_prod]; simp
  have hShared : SharedCondLaw Prod.snd Prod.fst (μ.prod ν) Prod.snd Prod.fst (μ.prod ν) := by
    refine ⟨κ, inferInstance, ?_, ?_⟩ <;>
      rw [show (fun ω : α × ℝ ↦ (ω.1, ω.2)) = id from rfl, Measure.map_id, hPfst,
        Measure.compProd_const]
  rw [isCovariateShift_def]
  exact ⟨inferInstance, inferInstance, measurable_const, hShared, by simp [hPfst],
    fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩

private lemma isTransportShift_dirac_zero (μ_Y : Measure ℝ) [IsProbabilityMeasure μ_Y] :
    IsTransportShift ((Measure.dirac (0 : ℝ)).prod μ_Y)
      ((Measure.dirac (0 : ℝ)).prod μ_Y) (fun _ ↦ 0) := by
  let P : Measure (ℝ × ℝ) := (Measure.dirac (0 : ℝ)).prod μ_Y
  let κ : Kernel ℝ ℝ := Kernel.const ℝ μ_Y
  let T₀ : ℝ → ℝ := fun _ ↦ 0
  have hPfst : P.map Prod.fst = Measure.dirac (0 : ℝ) := by
    dsimp only [P]; rw [Measure.map_fst_prod]; simp
  have hmarg : (P.map Prod.fst).map T₀ = P.map Prod.fst := by
    rw [hPfst, Measure.map_dirac' measurable_const]
  have hcomp : P = (P.map Prod.fst) ⊗ₘ κ := by
    dsimp only [P] at hPfst ⊢; rw [hPfst, Measure.compProd_const]
  have hkeq : κ.comap T₀ measurable_const = κ := by
    ext x s _; rw [Kernel.comap_apply]; rfl
  rw [isTransportShift_def]
  exact ⟨inferInstance, inferInstance, measurable_const, κ, inferInstance, hmarg, hcomp,
    hkeq.symm ▸ hcomp⟩

private lemma pi_dirac_measureReal_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} {z₀ : Ω} {E : Set (Fin m → Ω)} (hmem : (fun _ : Fin m ↦ z₀) ∈ E) :
    (Measure.pi fun _ : Fin m ↦ Measure.dirac z₀).real E = 1 := by
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin m ↦ Measure.dirac z₀) := inferInstance
  have hpi : (Measure.pi fun _ : Fin m ↦ Measure.dirac z₀) {fun _ : Fin m ↦ z₀} = 1 := by
    rw [Measure.pi_singleton]; simp
  exact le_antisymm measureReal_le_one (by
    calc (1 : ℝ) = (Measure.pi fun _ : Fin m ↦ Measure.dirac z₀).real {fun _ : Fin m ↦ z₀} := by
          rw [measureReal_def, hpi, ENNReal.toReal_one]
      _ ≤ _ := measureReal_mono (Set.singleton_subset_iff.mpr hmem))

private lemma alg2ShrinkageLevel_fin1_const {β : Type*} {m₀ fInit : β → ℝ} {δ α_cov : ℝ}
    {z₀ : β × ℝ} (hc : 0 < fInit z₀.1 + δ) (hr : 0 < resSq m₀ z₀)
    (hα0 : 0 ≤ α_cov) (hα1 : α_cov < 1) :
    alg2ShrinkageLevel m₀ δ α_cov fInit (fun _ : Fin 1 ↦ z₀) =
      resSq m₀ z₀ / (fInit z₀.1 + δ) := by
  let r : ℝ := resSq m₀ z₀ / (fInit z₀.1 + δ)
  have hr_pos : 0 < r := div_pos hr hc
  rw [alg2ShrinkageLevel_def]
  have hset : {lam : ℝ | 0 < lam ∧ empiricalExpectation (fun _ : Fin 1 ↦ z₀)
      (fun z ↦ if lam * (fInit z.1 + δ) ≤ resSq m₀ z then (1 : ℝ) else 0) ≤ α_cov} =
      Set.Ioi r := by
    ext lam; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, empiricalExpectation_const_sample]
    have hle_iff : lam * (fInit z₀.1 + δ) ≤ resSq m₀ z₀ ↔ lam ≤ r := (le_div_iff₀ hc).symm
    split_ifs with h
    · exact ⟨fun h' ↦ False.elim (by linarith [h'.2]),
        fun hgt ↦ False.elim (not_le.mpr hgt (hle_iff.mp h))⟩
    · have hgt : r < lam := not_le.mp (hle_iff.not.mp h)
      exact ⟨fun _ ↦ hgt, fun _ ↦ ⟨hr_pos.trans hgt, hα0⟩⟩
  rw [hset, csInf_Ioi]

end Helpers

/-! ### 1. Signed-Class Oscillation and Tail Violation (`thm:width_known_mean`) -/

section WidthCounterexamples

/-- On a two-point space, two signed functions bounded by `1` in absolute value can have difference
`fStar - f` with oscillation `4 = 4 * 1 > 2 * 1`. -/
theorem erratum_width_signed_oscillation_four :
    ∃ fStar f : Bool → ℝ,
      let ℱ : Set (Bool → ℝ) := {fStar, f}
      (∀ g ∈ ℱ, ∀ x, |g x| ≤ 1) ∧
        |(fStar true - f true) - (fStar false - f false)| = 4 * 1 ∧
        2 * (1 : ℝ) < |(fStar true - f true) - (fStar false - f false)| := by
  let fStar : Bool → ℝ := fun b ↦ if b then 1 else -1
  let f : Bool → ℝ := fun b ↦ if b then -1 else 1
  exact ⟨fStar, f, fun g hg x ↦ by rcases hg with rfl | rfl <;> cases x <;> norm_num [fStar, f],
    by norm_num [fStar, f], by norm_num [fStar, f]⟩

/-- Even when `Y ≡ 0` almost surely and `resSq 0 ≤ fStar` holds everywhere on the support, a
signed class `|f| ≤ 1` can produce oscillation `|(fStar true - f true) - (fStar false - f false)|
= 3 > 2 * 1`. -/
theorem erratum_width_signed_oscillation_exceeds_two_B :
    ∃ (P : Measure (Bool × ℝ)) (fStar f : Bool → ℝ),
      let ℱ : Set (Bool → ℝ) := {fStar, f}
      IsCovariateShift P P (fun _ ↦ 1) 1 ∧
        (∀ g ∈ ℱ, ∀ x, |g x| ≤ 1) ∧
        (∀ᵐ z ∂P, z.2 = 0 ∧ resSq (fun _ ↦ 0) z ≤ fStar z.1) ∧
        (∀ x, resSq (fun _ ↦ 0) (x, 0) ≤ fStar x) ∧
        |(fStar true - f true) - (fStar false - f false)| = 3 ∧
        2 * (1 : ℝ) < |(fStar true - f true) - (fStar false - f false)| := by
  let μ_X : Measure Bool :=
    ENNReal.ofReal (1 / 2) • Measure.dirac true + ENNReal.ofReal (1 / 2) • Measure.dirac false
  have hμ_prob : IsProbabilityMeasure μ_X :=
    isProb_two_dirac true false (by norm_num) (by norm_num) (by norm_num)
  let P : Measure (Bool × ℝ) := μ_X.prod (Measure.dirac 0)
  let fStar : Bool → ℝ := fun b ↦ if b then 1 else 0
  let f : Bool → ℝ := fun b ↦ if b then -1 else 1
  refine ⟨P, fStar, f, isCovariateShift_self_prod μ_X (Measure.dirac 0),
    fun g hg x ↦ by rcases hg with rfl | rfl <;> cases x <;> norm_num [fStar, f], ?_,
    fun x ↦ by cases x <;> norm_num [resSq_apply, fStar], by norm_num [fStar, f],
    by norm_num [fStar, f]⟩
  have hae_snd : ∀ᵐ z : Bool × ℝ ∂P, z.2 = 0 := by
    rw [ae_iff]
    have hE : MeasurableSet {z : Bool × ℝ | z.2 ≠ (0 : ℝ)} :=
      (measurableSet_eq_fun measurable_snd measurable_const).compl
    dsimp only [P]; rw [Measure.prod_apply hE]
    refine lintegral_eq_zero_iff' (measurable_measure_prodMk_left hE).aemeasurable |>.mpr
      (ae_of_all μ_X fun x ↦ ?_)
    have hpre : Prod.mk x ⁻¹' {z : Bool × ℝ | z.2 ≠ (0 : ℝ)} = {(0 : ℝ)}ᶜ := by ext y; simp
    simp [hpre]
  filter_upwards [hae_snd] with z hz
  exact ⟨hz, by rw [resSq_zero, hz]; cases z.1 <;> norm_num [fStar]⟩

/-- Concrete tail violation for McDiarmid's inequality with `B_ℱ = 1` on `n_T = 2` i.i.d. uniform
`Bool` draws at `t = 4 / 5`: the empirical supremum discrepancy of `ℱ - f*` exceeds
`2 * R_2(ℱ - f*) + 2 * 1 * √(t / (2 * 2))` with probability `1 / 2 > exp (-4 / 5)`. -/
theorem erratum_width_signed_tail_violation :
    ∃ (P_X : Measure Bool) (fStar f : Bool → ℝ),
      let ℱ : Set (Bool → ℝ) := {fStar, f}
      let 𝒢 : Set (Bool → ℝ) := (fun h x ↦ h x - fStar x) '' ℱ
      IsProbabilityMeasure P_X ∧
        (∀ g ∈ ℱ, ∀ x, |g x| ≤ 1) ∧
        paperRademacher 2 P_X 𝒢 = 1 / 2 ∧
        Real.exp (-(4 / 5 : ℝ)) <
          (Measure.pi fun _ : Fin 2 ↦ P_X).real
            {dT : Fin 2 → Bool |
              2 * paperRademacher 2 P_X 𝒢 + 2 * 1 * √((4 / 5 : ℝ) / (2 * (2 : ℕ))) <
                empiricalSupDiscrepancy P_X 𝒢 dT} := by
  let P_X : Measure Bool :=
    ENNReal.ofReal (1 / 2) • Measure.dirac true + ENNReal.ofReal (1 / 2) • Measure.dirac false
  have hP_prob : IsProbabilityMeasure P_X :=
    isProb_two_dirac true false (by norm_num) (by norm_num) (by norm_num)
  let fStar : Bool → ℝ := fun b ↦ if b then 1 else -1
  let f : Bool → ℝ := fun b ↦ if b then -1 else 1
  let ℱ : Set (Bool → ℝ) := {fStar, f}
  let g₀ : Bool → ℝ := fun b ↦ if b then -2 else 2
  let 𝒢 : Set (Bool → ℝ) := (fun h x ↦ h x - fStar x) '' ℱ
  have h𝒢_eq : 𝒢 = {0, g₀} := by
    ext u; simp only [𝒢, ℱ, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, rfl | rfl, rfl⟩
      · exact Or.inl (by funext b; simp)
      · exact Or.inr (by funext b; cases b <;> norm_num [fStar, f, g₀])
    · rintro (rfl | rfl)
      · exact ⟨fStar, Or.inl rfl, by funext b; simp⟩
      · exact ⟨f, Or.inr rfl, by funext b; cases b <;> norm_num [fStar, f, g₀]⟩
  have hrad_pt : ∀ x : Fin 2 → Bool,
      (let _ := Classical.decEq (Fin 2)
       𝔼 ε : Fin 2 → ℤˣ, sSup ((fun h : Bool → ℝ ↦
         ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, ((ε i : ℤ) : ℝ) * h (x i)) '' 𝒢)) = 1 / 2 := by
    intro x; let _ := Classical.decEq (Fin 2)
    have hsSup_eq : ∀ ε : Fin 2 → ℤˣ,
        sSup ((fun h : Bool → ℝ ↦
          ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, ((ε i : ℤ) : ℝ) * h (x i)) '' 𝒢) =
          max 0 ((2 : ℝ)⁻¹ *
            (((ε 0 : ℤ) : ℝ) * g₀ (x 0) + ((ε 1 : ℤ) : ℝ) * g₀ (x 1))) := fun ε ↦ by
      rw [h𝒢_eq, Set.image_pair]
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, Fin.sum_univ_two, Nat.cast_ofNat]
      exact csSup_pair _ _
    have huniv_eps : (Finset.univ : Finset (Fin 2 → ℤˣ)) =
        {![1, 1], ![1, -1], ![-1, 1], ![-1, -1]} := by
      ext ε; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases Int.units_eq_one_or (ε 0) with h0 | h0 <;>
        rcases Int.units_eq_one_or (ε 1) with h1 | h1 <;>
        simp [funext_iff, Fin.forall_fin_two, h0, h1]
    simp_rw [hsSup_eq]
    rw [Fintype.expect_eq_sum_div_card, show (Fintype.card (Fin 2 → ℤˣ) : ℝ) = 4 by
      norm_num [Fintype.card_pi], huniv_eps,
      Finset.sum_insert (by simp [funext_iff, Fin.forall_fin_two]),
      Finset.sum_insert (by simp [funext_iff, Fin.forall_fin_two]),
      Finset.sum_insert (by simp [funext_iff, Fin.forall_fin_two]), Finset.sum_singleton]
    cases x 0 <;> cases x 1 <;> norm_num [g₀]
  have hrad_val : paperRademacher 2 P_X 𝒢 = 1 / 2 := by
    rw [paperRademacher_eq_integral_expect]; simp_rw [hrad_pt]
    have : IsProbabilityMeasure (Measure.pi fun _ : Fin 2 ↦ P_X) := inferInstance
    simp [integral_const, probReal_univ]
  refine ⟨P_X, fStar, f, hP_prob, fun g hg x ↦ by rcases hg with rfl | rfl <;> cases x <;>
      norm_num [fStar, f], hrad_val, ?_⟩
  have hint_g0 : ∫ x, g₀ x ∂P_X = 0 := by
    have hfin : (ENNReal.ofReal (1 / 2) : ℝ≥0∞) ≠ ⊤ := ENNReal.ofReal_ne_top
    dsimp only [P_X]
    rw [integral_add_measure ((integrable_dirac (by simp [g₀])).smul_measure hfin)
      ((integrable_dirac (by simp [g₀])).smul_measure hfin),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    norm_num [g₀]
  have hdisc_val : ∀ dT : Fin 2 → Bool, (dT = (fun _ ↦ true) ∨ dT = (fun _ ↦ false)) →
      empiricalSupDiscrepancy P_X 𝒢 dT = 2 := fun dT hdT ↦ by
    rw [empiricalSupDiscrepancy_def, h𝒢_eq, Set.image_pair]
    simp only [Pi.zero_apply, empiricalExpectation_zero, integral_zero, sub_zero, abs_zero]
    have habs : |empiricalExpectation dT g₀ - ∫ x, g₀ x ∂P_X| = 2 := by
      rw [hint_g0, sub_zero, empiricalExpectation_def, Fintype.card_fin, Fin.sum_univ_two]
      rcases hdT with rfl | rfl <;> norm_num [g₀]
    rw [habs, csSup_pair]; norm_num
  have hrhs_lt : 2 * paperRademacher 2 P_X 𝒢 + 2 * 1 * √((4 / 5 : ℝ) / (2 * (2 : ℕ))) < 2 := by
    have hsqrt_lt : √((4 / 5 : ℝ) / (2 * (2 : ℕ))) < 1 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [hrad_val]; linarith
  let d_t : Fin 2 → Bool := fun _ ↦ true
  let d_f : Fin 2 → Bool := fun _ ↦ false
  let E : Set (Fin 2 → Bool) := {dT : Fin 2 → Bool |
    2 * paperRademacher 2 P_X 𝒢 + 2 * 1 * √((4 / 5 : ℝ) / (2 * (2 : ℕ))) <
      empiricalSupDiscrepancy P_X 𝒢 dT}
  have hsub : {d_t, d_f} ⊆ E := fun dT hdT ↦ by
    rcases hdT with rfl | rfl
    · simpa [E, hdisc_val d_t (Or.inl rfl)] using hrhs_lt
    · simpa [E, hdisc_val d_f (Or.inr rfl)] using hrhs_lt
  have hne_tf : d_t ≠ d_f := fun h ↦ by have h0 := congrFun h 0; simp [d_t, d_f] at h0
  have hpi_pt : ∀ b : Bool, (Measure.pi fun _ : Fin 2 ↦ P_X) {fun _ ↦ b} =
      ENNReal.ofReal (1 / 4) := fun b ↦ by
    rw [Measure.pi_singleton, Fin.prod_univ_two]
    have hPX_b : P_X {b} = ENNReal.ofReal (1 / 2) := by cases b <;> simp [P_X]
    rw [hPX_b, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hpair_meas : (Measure.pi fun _ : Fin 2 ↦ P_X).real {d_t, d_f} = 1 / 2 := by
    rw [measureReal_def, Set.insert_eq,
      measure_union (Set.disjoint_singleton.mpr hne_tf) (measurableSet_singleton d_f),
      hpi_pt true, hpi_pt false, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hexp_lt : Real.exp (-(4 / 5 : ℝ)) < 1 / 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) 3
    have hval : ∑ i ∈ Finset.range 3, (4 / 5 : ℝ) ^ i / (i.factorial : ℝ) = 53 / 25 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt zero_lt_two (by linarith)
  exact hexp_lt.trans_le (hpair_meas ▸ measureReal_mono hsub)

end WidthCounterexamples

/-! ### 2. Coverage Discrepancies for Algorithm 1 (`thm:PI_coverage`) -/

section DensityRatioCounterexamples

/-- Without conditional atomlessness of `(Y - m₀(X))^2 | X`, a Dirac point mass at `(0, 1)` gives
`alg1ShrinkageLevel = 1` with empirical and target miscoverage both equal to `0`, so
`|P_T_miscov - α_cov| = 1 / 2` with probability `1` for every `m ≥ 1`. -/
theorem erratum_PI_coverage_atomic_jump {m : ℕ} (hm : 0 < m) :
    let P : Measure (ℝ × ℝ) := Measure.dirac ((0 : ℝ), (1 : ℝ))
    let w₀ : ℝ → ℝ := fun _ ↦ 1
    let wHat : ℝ → ℝ := fun _ ↦ 1
    let m₀ : ℝ → ℝ := fun _ ↦ 0
    let fInit : ℝ → ℝ := fun _ ↦ 1
    let α_cov : ℝ := 1 / 2
    let dS2 : Fin m → ℝ × ℝ := fun _ ↦ (0, 1)
    IsCovariateShift P P w₀ 1 ∧
      alg1ShrinkageLevel m₀ wHat α_cov fInit dS2 = 1 ∧
      empiricalExpectation dS2
        (fun z ↦ if 1 * fInit z.1 < resSq m₀ z then wHat z.1 else 0) = 0 ∧
      P.real {z : ℝ × ℝ | 1 * fInit z.1 < resSq m₀ z} = 0 ∧
      (Measure.pi fun _ : Fin m ↦ P).real
        {d : Fin m → ℝ × ℝ |
          |P.real {z : ℝ × ℝ |
            alg1ShrinkageLevel m₀ wHat α_cov fInit d * fInit z.1 < resSq m₀ z} - α_cov| =
            1 / 2} = 1 := by
  intro P w₀ wHat m₀ fInit α_cov dS2
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hP_eq : P = (Measure.dirac (0 : ℝ)).prod (Measure.dirac (1 : ℝ)) := by
    simp [P, Measure.dirac_prod_dirac]
  have hshift : IsCovariateShift P P w₀ 1 :=
    hP_eq ▸ isCovariateShift_self_prod (Measure.dirac 0) (Measure.dirac 1)
  have hlam : alg1ShrinkageLevel m₀ wHat α_cov fInit dS2 = 1 := by
    rw [alg1ShrinkageLevel_def]
    have hset : {lam : ℝ | 0 ≤ lam ∧
        empiricalExpectation dS2
          (fun z ↦ if lam * fInit z.1 < resSq m₀ z then wHat z.1 else 0) ≤ α_cov} =
        Set.Ici (1 : ℝ) := by
      ext lam; simp only [Set.mem_ofPred_eq, Set.mem_Ici, fInit, wHat, m₀, mul_one]
      have hemp : empiricalExpectation dS2
          (fun z ↦ if lam < resSq (fun _ ↦ 0) z then (1 : ℝ) else 0) =
          if lam < 1 then 1 else 0 := by simp [dS2]
      rw [hemp]; split_ifs with h
      · exact ⟨fun h' ↦ False.elim (by norm_num [α_cov] at h'), fun _ ↦ False.elim (by linarith)⟩
      · exact ⟨fun _ ↦ not_lt.mp h, fun hge ↦ ⟨by linarith, by norm_num [α_cov]⟩⟩
    rw [hset, csInf_Ici]
  have hemp0 : empiricalExpectation dS2
      (fun z ↦ if 1 * fInit z.1 < resSq m₀ z then wHat z.1 else 0) = 0 := by
    simp [dS2, fInit, m₀, wHat]
  have hPT0 : P.real {z : ℝ × ℝ | 1 * fInit z.1 < resSq m₀ z} = 0 := by
    rw [measureReal_def]; dsimp only [P]; simp [fInit, m₀]
  have hmem : dS2 ∈ {d : Fin m → ℝ × ℝ |
      |P.real {z : ℝ × ℝ |
        alg1ShrinkageLevel m₀ wHat α_cov fInit d * fInit z.1 < resSq m₀ z} - α_cov| = 1 / 2} := by
    rw [Set.mem_ofPred_eq, hlam, hPT0]; norm_num [α_cov]
  exact ⟨hshift, hlam, hemp0, hPT0, pi_dirac_measureReal_eq_one hmem⟩

/-- On a tie-free calibration sample of size `m = 2` with `wHat` bounded by `W' = 10` and
`α_cov = 3 / 4`, the Step 2 empirical risk `F(λ*) = 0` drops strictly below `α_cov - 1 / m = 1 / 4`,
demonstrating why the empirical step size in the lower sandwich is `W' / m` rather than `1 / m`. -/
theorem erratum_PI_coverage_jump_needs_W_prime :
    let dS2 : Fin 2 → ℝ × ℝ := ![(0, 1), (1, 2)]
    let m₀ : ℝ → ℝ := fun _ ↦ 0
    let fInit : ℝ → ℝ := fun _ ↦ 1
    let wHat : ℝ → ℝ := fun x ↦ if x = 0 then 10 else 0
    let W' : ℝ := 10
    let α_cov : ℝ := 3 / 4
    let lamStar := alg1ShrinkageLevel m₀ wHat α_cov fInit dS2
    let F := empiricalExpectation dS2
      (fun z ↦ if lamStar * fInit z.1 < resSq m₀ z then wHat z.1 else 0)
    (0 < α_cov ∧ α_cov < 1) ∧
      (∀ x, 0 ≤ wHat x ∧ wHat x ≤ W') ∧
      (∀ i j : Fin 2, i ≠ j →
        resSq m₀ (dS2 i) / fInit (dS2 i).1 ≠ resSq m₀ (dS2 j) / fInit (dS2 j).1) ∧
      lamStar = 1 ∧ F = 0 ∧ F < α_cov - 1 / (2 : ℝ) ∧ α_cov - W' / (2 : ℝ) ≤ F := by
  intro dS2 m₀ fInit wHat W' α_cov lamStar F
  have hties : ∀ i j : Fin 2, i ≠ j →
      resSq m₀ (dS2 i) / fInit (dS2 i).1 ≠ resSq m₀ (dS2 j) / fInit (dS2 j).1 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact False.elim (hij rfl) | norm_num [dS2, m₀, fInit, resSq_apply]
  have hlam : lamStar = 1 := by
    change alg1ShrinkageLevel m₀ wHat α_cov fInit dS2 = 1
    rw [alg1ShrinkageLevel_def]
    have hset : {lam : ℝ | 0 ≤ lam ∧
        empiricalExpectation dS2
          (fun z ↦ if lam * fInit z.1 < resSq m₀ z then wHat z.1 else 0) ≤ α_cov} =
        Set.Ici (1 : ℝ) := by
      ext lam
      simp only [Set.mem_ofPred_eq, Set.mem_Ici, empiricalExpectation_def, Fintype.card_fin,
        Fin.sum_univ_two, dS2, Matrix.cons_val_zero, Matrix.cons_val_one, fInit, m₀, resSq_apply,
        sub_zero, one_pow, mul_one]
      have h0 : wHat 0 = 10 := by simp [wHat]
      have h1 : wHat 1 = 0 := by simp [wHat]
      rw [h0, h1]; simp only [ite_self, add_zero]
      split_ifs with h
      · exact ⟨fun h' ↦ False.elim (by norm_num [α_cov] at h'), fun _ ↦ False.elim (by linarith)⟩
      · exact ⟨fun _ ↦ not_lt.mp h, fun hge ↦ ⟨by linarith, by norm_num [α_cov]⟩⟩
    rw [hset, csInf_Ici]
  have hF : F = 0 := by
    dsimp only [F]; rw [hlam, empiricalExpectation_def, Fintype.card_fin, Fin.sum_univ_two]
    simp [dS2, fInit, m₀, wHat]
  refine ⟨by norm_num [α_cov], fun x ↦ by by_cases hx : x = 0 <;> norm_num [wHat, W', hx],
    hties, hlam, hF, by rw [hF]; norm_num [α_cov], by rw [hF]; norm_num [α_cov, W']⟩

/-- On a calibration half-sample of size `m = n_S / 2`, Hoeffding's inequality gives exponent
`√(t / (2 m)) = √(t / n_S) = √2 * √(t / (2 n_S))`, strictly exceeding `√(t / (2 n_S))`. -/
theorem erratum_half_sample_hoeffding_exponent {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    let n_S : ℕ := 2 * m
    √(t / (2 * (n_S : ℝ))) < √(t / (2 * (m : ℝ))) ∧
      √(t / (2 * (m : ℝ))) = √(t / (n_S : ℝ)) ∧
      √(t / (n_S : ℝ)) = √2 * √(t / (2 * (n_S : ℝ))) := by
  intro n_S
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_eq : (n_S : ℝ) = 2 * (m : ℝ) := by dsimp [n_S]; push_cast; ring
  have h1 : √(t / (2 * (n_S : ℝ))) < √(t / (2 * (m : ℝ))) := by
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    rw [hn_eq]; exact div_lt_div_of_pos_left ht (by positivity) (by linarith)
  have h3 : √(t / (n_S : ℝ)) = √2 * √(t / (2 * (n_S : ℝ))) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hn_eq, hm_pos.ne']
  exact ⟨h1, by rw [hn_eq], h3⟩

end DensityRatioCounterexamples

/-! ### 3. Multiplicative Binomial Chernoff Scope (`lem:lambda_less_1`) -/

section ChernoffCounterexamples

/-- When `p ≥ α_cov`, the event `1 < alg2ShrinkageLevel ...` can have probability `1` while the
multiplicative Chernoff formula `exp (- (α_cov - p)^2 * n_S / (6 p))` is strictly less than `1`. -/
theorem erratum_lambda_less_1_p_ge_alpha :
    let P_S : Measure (ℝ × ℝ) := Measure.dirac ((0 : ℝ), (2 : ℝ))
    let m₀ : ℝ → ℝ := fun _ ↦ 0
    let fInit : ℝ → ℝ := fun _ ↦ 0
    let δ : ℝ := 1
    let α_cov : ℝ := 1 / 2
    let p : ℝ := P_S.real {z : ℝ × ℝ | fInit z.1 + δ ≤ z.2 ^ 2}
    IsProbabilityMeasure P_S ∧
      p = 1 ∧
      α_cov ≤ p ∧
      (Measure.pi fun _ : Fin 1 ↦ P_S).real
        {dS2 : Fin 1 → ℝ × ℝ | 1 < alg2ShrinkageLevel m₀ δ α_cov fInit dS2} = 1 ∧
      Real.exp (-((α_cov - p) ^ 2 * (2 : ℝ)) / (6 * p)) <
        (Measure.pi fun _ : Fin 1 ↦ P_S).real
          {dS2 : Fin 1 → ℝ × ℝ | 1 < alg2ShrinkageLevel m₀ δ α_cov fInit dS2} := by
  intro P_S m₀ fInit δ α_cov p
  have hE_meas : MeasurableSet {z : ℝ × ℝ | fInit z.1 + δ ≤ z.2 ^ 2} :=
    measurableSet_le ((measurable_const.comp measurable_fst).add measurable_const)
      (measurable_snd.pow_const 2)
  have hp_eq : p = 1 := by
    have hmem : ((0 : ℝ), (2 : ℝ)) ∈ {z : ℝ × ℝ | fInit z.1 + δ ≤ z.2 ^ 2} := by
      norm_num [fInit, δ]
    dsimp only [p, P_S]
    rw [measureReal_def, Measure.dirac_apply' _ hE_meas, Set.indicator_of_mem hmem]; simp
  let d₀ : Fin 1 → ℝ × ℝ := fun _ ↦ (0, 2)
  have hlam : alg2ShrinkageLevel m₀ δ α_cov fInit d₀ = 4 := by
    have h1 := alg2ShrinkageLevel_fin1_const (m₀ := m₀) (fInit := fInit) (δ := δ) (α_cov := α_cov)
      (z₀ := (0, 2)) (by norm_num [fInit, δ]) (by norm_num [m₀, resSq_apply])
      (by norm_num [α_cov]) (by norm_num [α_cov])
    simpa [d₀, fInit, δ, m₀, resSq_apply] using h1.trans (by norm_num [fInit, δ, m₀, resSq_apply])
  have hprob1 : (Measure.pi fun _ : Fin 1 ↦ P_S).real
      {dS2 : Fin 1 → ℝ × ℝ | 1 < alg2ShrinkageLevel m₀ δ α_cov fInit dS2} = 1 :=
    pi_dirac_measureReal_eq_one (by rw [Set.mem_ofPred_eq, hlam]; norm_num)
  have hexp_lt : Real.exp (-((α_cov - p) ^ 2 * (2 : ℝ)) / (6 * p)) < 1 := by
    rw [hp_eq, Real.exp_lt_one_iff]; norm_num [α_cov]
  exact ⟨inferInstance, hp_eq, by norm_num [hp_eq, α_cov], hprob1, hprob1.symm ▸ hexp_lt⟩

/-- Even when `p < α_cov`, the moderate-deviation Chernoff formula
`exp (- (α_cov - p)^2 * n_S / (6 p))` fails in the large-deviation regime `α_cov > 2 p`: for
`m = 1` (`n_S = 2`), `p = 1 / 100`, and `α_cov = 1 / 2`, the true probability is `1 / 100`,
whereas the `6 p` exponent gives `exp (-2401 / 300) < exp (-8) < 1 / 256 < 1 / 100`. -/
theorem erratum_lambda_less_1_large_deviation :
    let P_S : Measure (ℝ × ℝ) :=
      ENNReal.ofReal (1 / 100) • Measure.dirac ((0 : ℝ), (2 : ℝ)) +
        ENNReal.ofReal (99 / 100) • Measure.dirac ((0 : ℝ), (0 : ℝ))
    let m₀ : ℝ → ℝ := fun _ ↦ 0
    let fInit : ℝ → ℝ := fun _ ↦ 0
    let δ : ℝ := 1
    let α_cov : ℝ := 1 / 2
    let p : ℝ := P_S.real {z : ℝ × ℝ | fInit z.1 + δ ≤ z.2 ^ 2}
    IsProbabilityMeasure P_S ∧
      p = 1 / 100 ∧
      p < α_cov ∧
      2 * p < α_cov ∧
      (Measure.pi fun _ : Fin 1 ↦ P_S).real
        {dS2 : Fin 1 → ℝ × ℝ | 1 < alg2ShrinkageLevel m₀ δ α_cov fInit dS2} = 1 / 100 ∧
      Real.exp (-((α_cov - p) ^ 2 * (2 : ℝ)) / (6 * p)) <
        (Measure.pi fun _ : Fin 1 ↦ P_S).real
          {dS2 : Fin 1 → ℝ × ℝ | 1 < alg2ShrinkageLevel m₀ δ α_cov fInit dS2} := by
  intro P_S m₀ fInit δ α_cov p
  have hP_prob : IsProbabilityMeasure P_S :=
    isProb_two_dirac ((0 : ℝ), (2 : ℝ)) ((0 : ℝ), (0 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hE_meas : MeasurableSet {z : ℝ × ℝ | fInit z.1 + δ ≤ z.2 ^ 2} :=
    measurableSet_le ((measurable_const.comp measurable_fst).add measurable_const)
      (measurable_snd.pow_const 2)
  have hp_eq : p = 1 / 100 := by
    have hmem2 : ((0 : ℝ), (2 : ℝ)) ∈ {z : ℝ × ℝ | fInit z.1 + δ ≤ z.2 ^ 2} := by
      norm_num [fInit, δ]
    have hnot0 : ((0 : ℝ), (0 : ℝ)) ∉ {z : ℝ × ℝ | fInit z.1 + δ ≤ z.2 ^ 2} := by
      norm_num [fInit, δ]
    dsimp only [p, P_S]
    rw [measureReal_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ hE_meas, Measure.dirac_apply' _ hE_meas,
      Set.indicator_of_mem hmem2, Set.indicator_of_notMem hnot0]
    simp
  let d₀ : Fin 1 → ℝ × ℝ := fun _ ↦ (0, 2)
  have hlam_d0 : alg2ShrinkageLevel m₀ δ α_cov fInit d₀ = 4 := by
    have h1 := alg2ShrinkageLevel_fin1_const (m₀ := m₀) (fInit := fInit) (δ := δ) (α_cov := α_cov)
      (z₀ := (0, 2)) (by norm_num [fInit, δ]) (by norm_num [m₀, resSq_apply])
      (by norm_num [α_cov]) (by norm_num [α_cov])
    simpa [d₀, fInit, δ, m₀, resSq_apply] using h1.trans (by norm_num [fInit, δ, m₀, resSq_apply])
  have hset_sub : {dS2 : Fin 1 → ℝ × ℝ | 1 < alg2ShrinkageLevel m₀ δ α_cov fInit dS2} ⊆
      {dS2 : Fin 1 → ℝ × ℝ | dS2 0 ∈ {z : ℝ × ℝ | fInit z.1 + δ ≤ z.2 ^ 2}} := by
    intro dS2 hdS2; rw [Set.mem_ofPred_eq] at hdS2 ⊢; by_contra hnot
    have hle : alg2ShrinkageLevel m₀ δ α_cov fInit dS2 ≤ 1 := by
      rw [alg2ShrinkageLevel_def]
      refine csInf_le ⟨0, fun _ hx ↦ hx.1.le⟩ ⟨zero_lt_one, ?_⟩
      have hemp0 : empiricalExpectation dS2
          (fun z ↦ if 1 * (fInit z.1 + δ) ≤ resSq m₀ z then (1 : ℝ) else 0) = 0 := by
        rw [empiricalExpectation_def, Fintype.card_fin, Fin.sum_univ_one]
        have hlt : resSq m₀ (dS2 0) < 1 * (fInit (dS2 0).1 + δ) := by
          simpa [fInit, δ, m₀, resSq_apply] using hnot
        split_ifs with h
        · exact False.elim (not_le.mpr hlt h)
        · exact mul_zero _
      rw [hemp0]; norm_num [α_cov]
    linarith
  have hne20 : ((0 : ℝ), (2 : ℝ)) ≠ ((0 : ℝ), (0 : ℝ)) := by norm_num
  have hpi_d0 : (Measure.pi fun _ : Fin 1 ↦ P_S).real {d₀} = 1 / 100 := by
    rw [measureReal_def, Measure.pi_singleton, Fin.prod_univ_one]
    change (P_S {((0 : ℝ), (2 : ℝ))}).toReal = 1 / 100
    dsimp only [P_S]
    rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem rfl,
      Set.indicator_of_notMem hne20.symm]
    simp
  have hpi_eval : (Measure.pi fun _ : Fin 1 ↦ P_S).real
      {dS2 : Fin 1 → ℝ × ℝ | dS2 0 ∈ {z : ℝ × ℝ | fInit z.1 + δ ≤ z.2 ^ 2}} = 1 / 100 := by
    have hmp := (measurePreserving_eval (fun _ : Fin 1 ↦ P_S) 0).map_eq
    have hpre : {dS2 : Fin 1 → ℝ × ℝ | dS2 0 ∈ {z : ℝ × ℝ | fInit z.1 + δ ≤ z.2 ^ 2}} =
        (fun dS2 : Fin 1 → ℝ × ℝ ↦ dS2 0) ⁻¹' {z : ℝ × ℝ | fInit z.1 + δ ≤ z.2 ^ 2} := rfl
    rw [measureReal_def, hpre, ← Measure.map_apply (measurable_pi_apply 0) hE_meas, hmp,
      ← measureReal_def]
    exact hp_eq
  have hprob_eq : (Measure.pi fun _ : Fin 1 ↦ P_S).real
      {dS2 : Fin 1 → ℝ × ℝ | 1 < alg2ShrinkageLevel m₀ δ α_cov fInit dS2} = 1 / 100 :=
    le_antisymm ((measureReal_mono hset_sub).trans_eq hpi_eval)
      (hpi_d0.symm.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr (by
        rw [Set.mem_ofPred_eq, hlam_d0]; norm_num))))
  have hexp8 : Real.exp (-8 : ℝ) < 1 / 100 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hgt : (256 : ℝ) < Real.exp 8 := by
      have hpow : (2 : ℝ) ^ 8 < (Real.exp 1) ^ 8 := by gcongr
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      exact hpow
    rw [Real.exp_neg, inv_eq_one_div]
    exact (one_div_lt_one_div_of_lt (by norm_num) hgt).trans (by norm_num)
  have hexp_lt : Real.exp (-((α_cov - p) ^ 2 * (2 : ℝ)) / (6 * p)) < 1 / 100 :=
    (Real.exp_le_exp.mpr (by rw [hp_eq]; norm_num [α_cov] :
      -((α_cov - p) ^ 2 * (2 : ℝ)) / (6 * p) ≤ -8)).trans_lt hexp8
  exact ⟨hP_prob, hp_eq, by rw [hp_eq]; norm_num [α_cov], by rw [hp_eq]; norm_num [α_cov],
    hprob_eq, hprob_eq.symm ▸ hexp_lt⟩

end ChernoffCounterexamples

/-! ### 4. Target Coverage Discrepancies for Algorithm 2 (`thm:OT_alpha`) -/

section CoverageOTCounterexamples

/-- A uniform density `f_S(y | x) ≤ 1` on `[-1 / 2, 1 / 2]` does NOT make the conditional CDF of
`Y^2` Lipschitz near `0`: at `a = 0, b = 1 / 16`, `P(0 ≤ Y^2 < 1 / 16) = 1 / 2 > 1 * (1 / 16)`,
and in fact no finite `G_sq` satisfies `HasCondSqLipschitzCDF`. -/
theorem erratum_OT_alpha_bounded_density_not_sq_lipschitz :
    let μ_Y : Measure ℝ := volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))
    let P_S : Measure (ℝ × ℝ) := (Measure.dirac (0 : ℝ)).prod μ_Y
    let κ : Kernel ℝ ℝ := Kernel.const ℝ μ_Y
    IsProbabilityMeasure μ_Y ∧
      (∀ A : Set ℝ, MeasurableSet A → μ_Y A ≤ volume A) ∧
      μ_Y.real {y : ℝ | 0 ≤ y ^ 2 ∧ y ^ 2 < 1 / 16} = 1 / 2 ∧
      (1 : ℝ) * (1 / 16 - 0) < μ_Y.real {y : ℝ | 0 ≤ y ^ 2 ∧ y ^ 2 < 1 / 16} ∧
      (¬ ∃ G_sq : ℝ, ∀ b : ℝ, 0 < b →
        μ_Y.real {y : ℝ | 0 ≤ y ^ 2 ∧ y ^ 2 < b} ≤ G_sq * b) ∧
      (∀ G_sq : ℝ, ¬ HasCondSqLipschitzCDF P_S κ G_sq) := by
  intro μ_Y P_S κ
  have hμ_prob : IsProbabilityMeasure μ_Y := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hμ_le_vol : ∀ A : Set ℝ, MeasurableSet A → μ_Y A ≤ volume A := fun A _ ↦ by
    dsimp only [μ_Y]; exact Measure.restrict_le_self A
  have hmeas_sq_lt : ∀ b : ℝ, 0 < b → b ≤ 1 / 4 →
      μ_Y.real {y : ℝ | 0 ≤ y ^ 2 ∧ y ^ 2 < b} = 2 * √b := fun b hb_pos hb_le ↦ by
    have hsqrt_le : √b ≤ 1 / 2 := (Real.sqrt_le_sqrt hb_le).trans_eq (by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    have hset : {y : ℝ | 0 ≤ y ^ 2 ∧ y ^ 2 < b} = Set.Ioo (-√b) (√b) := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, sq_nonneg, true_and]
      conv_lhs => rw [← Real.sq_sqrt hb_pos.le, sq_lt_sq,
        abs_of_nonneg (Real.sqrt_nonneg b), abs_lt]
    have hsub : Set.Ioo (-√b) (√b) ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) := fun y hy ↦
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [hset, measureReal_def, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr hsub, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.sqrt_nonneg b])]
    ring
  have hval_16 : μ_Y.real {y : ℝ | 0 ≤ y ^ 2 ∧ y ^ 2 < 1 / 16} = 1 / 2 := by
    rw [hmeas_sq_lt (1 / 16) (by norm_num) (by norm_num),
      show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hno_lip : ¬ ∃ G_sq : ℝ, ∀ b : ℝ, 0 < b →
      μ_Y.real {y : ℝ | 0 ≤ y ^ 2 ∧ y ^ 2 < b} ≤ G_sq * b := by
    rintro ⟨G_sq, hG⟩
    let C : ℝ := max G_sq 1
    have hC_ge1 : 1 ≤ C := le_max_right G_sq 1
    have hC_pos : 0 < C := by linarith
    let b : ℝ := 1 / (4 * (C ^ 2 + 1))
    have hb_pos : 0 < b := by positivity
    have hb_le : b ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith : (4 : ℝ) ≤ 4 * (C ^ 2 + 1))
    have hle_Cb : 2 * √b ≤ C * b := by
      rw [← hmeas_sq_lt b hb_pos hb_le]
      exact (hG b hb_pos).trans (mul_le_mul_of_nonneg_right (le_max_left G_sq 1) hb_pos.le)
    have hsq_le : 4 * b ≤ (C * b) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hle_Cb 2
      rwa [mul_pow, Real.sq_sqrt hb_pos.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
    have hCb_lt1 : C ^ 2 * b < 1 := by
      dsimp [b]; rw [mul_one_div, div_lt_one (by positivity)]; nlinarith
    have hrhs_lt : (C * b) ^ 2 < 4 * b := by
      calc (C * b) ^ 2 = (C ^ 2 * b) * b := by ring
        _ < 1 * b := mul_lt_mul_of_pos_right hCb_lt1 hb_pos
        _ < 4 * b := by linarith
    linarith
  have hno_has : ∀ G_sq : ℝ, ¬ HasCondSqLipschitzCDF P_S κ G_sq := fun G_sq hκ ↦ by
    rw [hasCondSqLipschitzCDF_def] at hκ
    obtain ⟨_, h0⟩ := hκ.2.2.exists
    exact hno_lip ⟨G_sq, fun b hb ↦ by
      simpa only [sub_zero, κ, Kernel.const_apply] using h0 0 b le_rfl hb.le⟩
  exact ⟨hμ_prob, hμ_le_vol, hval_16, by rw [hval_16]; norm_num, hno_lip, hno_has⟩

/-- Because `alg2ShrinkageLevel` uses `sInf {lam > 0 | G(lam) ≤ α_cov}` with non-strict `≤` inside
the indicator, `G(λ*)` is left-continuous rather than right-continuous and can equal `α_cov + 1 / m`
at `λ*`: for `m = 2`, `dS2 = ![(0, 1), (0, 2)]`, `fInit = 0`, `δ = 1`, `α_cov = 1 / 2`, we get
`λ* = 1` and `G(λ*) = 1 = α_cov + 1 / 2 > α_cov`. -/
theorem erratum_OT_alpha_empirical_exceeds_alpha :
    let dS2 : Fin 2 → ℝ × ℝ := ![(0, 1), (0, 2)]
    let m₀ : ℝ → ℝ := fun _ ↦ 0
    let fInit : ℝ → ℝ := fun _ ↦ 0
    let δ : ℝ := 1
    let α_cov : ℝ := 1 / 2
    let lamStar := alg2ShrinkageLevel m₀ δ α_cov fInit dS2
    let G_emp := empiricalExpectation dS2
      (fun z ↦ if lamStar * (fInit z.1 + δ) ≤ resSq m₀ z then (1 : ℝ) else 0)
    lamStar = 1 ∧ G_emp = 1 ∧ α_cov < G_emp ∧ G_emp = α_cov + 1 / (2 : ℝ) := by
  intro dS2 m₀ fInit δ α_cov lamStar G_emp
  have hlam : lamStar = 1 := by
    change alg2ShrinkageLevel m₀ δ α_cov fInit dS2 = 1
    rw [alg2ShrinkageLevel_def]
    have hset : {lam : ℝ | 0 < lam ∧
        empiricalExpectation dS2
          (fun z ↦ if lam * (fInit z.1 + δ) ≤ resSq m₀ z then (1 : ℝ) else 0) ≤ α_cov} =
        Set.Ioi (1 : ℝ) := by
      ext lam
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi, empiricalExpectation_def, Fintype.card_fin,
        Fin.sum_univ_two, dS2, Matrix.cons_val_zero, Matrix.cons_val_one, fInit, δ, m₀,
        resSq_apply, sub_zero, zero_add, mul_one]
      by_cases h1 : lam ≤ 1 ^ 2
      · have h4 : lam ≤ (2 : ℝ) ^ 2 := h1.trans (by norm_num)
        simp only [h1, ↓reduceIte, h4]
        exact ⟨fun h ↦ False.elim (by norm_num [α_cov] at h), fun hgt ↦ False.elim (by linarith)⟩
      · have hgt : 1 < lam := not_le.mp (by simpa using h1)
        simp only [h1, ↓reduceIte]
        split_ifs <;> exact ⟨fun _ ↦ hgt, fun _ ↦ ⟨by linarith, by norm_num [α_cov]⟩⟩
    rw [hset, csInf_Ioi]
  have hG : G_emp = 1 := by
    dsimp only [G_emp]; rw [hlam, empiricalExpectation_def, Fintype.card_fin, Fin.sum_univ_two]
    norm_num [dS2, fInit, δ, m₀, resSq_apply]
  exact ⟨hlam, hG, by rw [hG]; norm_num [α_cov], by rw [hG]; norm_num [α_cov]⟩

/-- Dropping `λ*` from the transport perturbation term `T_2` fails when `λ* > 1`: on `m = 1`
under `IsTransportShift` and `HasCondSqLipschitzCDF` with `G = 2`, `L_ℱ = 1`, `δ = 1 / 16`,
`fInit x = min 1 (max 0 x)`, `T₀ ≡ 0`, `THat ≡ 1 / 16`, and `dS2 0 = (0, 3 / 4)`, we have
`λ* = 9 > 1` and `|P_T(Y^2 ≥ λ*(fInit(THat X) + δ)) - P_T(Y^2 ≥ λ*(fInit(T₀ X) + δ))| = 1 / 2
> 1 / 8 = G * L_ℱ * E_T|THat X - T₀ X|`. -/
theorem erratum_OT_alpha_T2_needs_lambda_le_one :
    let μ_Y : Measure ℝ := ENNReal.ofReal 2 • volume.restrict (Set.Icc (1 / 2 : ℝ) 1)
    let P_S : Measure (ℝ × ℝ) := (Measure.dirac (0 : ℝ)).prod μ_Y
    let P_T : Measure (ℝ × ℝ) := (Measure.dirac (0 : ℝ)).prod μ_Y
    let κ : Kernel ℝ ℝ := Kernel.const ℝ μ_Y
    let T₀ : ℝ → ℝ := fun _ ↦ 0
    let THat : ℝ → ℝ := fun _ ↦ 1 / 16
    let fInit : ℝ → ℝ := fun x ↦ min 1 (max 0 x)
    let δ : ℝ := 1 / 16
    let α_cov : ℝ := 1 / 2
    let dS2 : Fin 1 → ℝ × ℝ := fun _ ↦ (0, 3 / 4)
    let lamStar := alg2ShrinkageLevel (fun _ ↦ 0) δ α_cov fInit dS2
    IsTransportShift P_S P_T T₀ ∧
      HasCondSqLipschitzCDF P_S κ 2 ∧
      (∀ x, 0 ≤ fInit x ∧ fInit x ≤ 1) ∧
      (∀ x y, |fInit x - fInit y| ≤ 1 * dist x y) ∧
      lamStar = 9 ∧
      1 < lamStar ∧
      2 * 1 * (∫ z, dist (THat z.1) (T₀ z.1) ∂P_T) <
        |P_T.real {z : ℝ × ℝ | lamStar * (fInit (THat z.1) + δ) ≤ z.2 ^ 2} -
          P_T.real {z : ℝ × ℝ | lamStar * (fInit (T₀ z.1) + δ) ≤ z.2 ^ 2}| := by
  intro μ_Y P_S P_T κ T₀ THat fInit δ α_cov dS2 lamStar
  have hμ_prob : IsProbabilityMeasure μ_Y := ⟨by
    simp only [μ_Y, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num⟩
  have hshift : IsTransportShift P_S P_T T₀ := isTransportShift_dirac_zero μ_Y
  have hκ_lip : HasCondSqLipschitzCDF P_S κ 2 := by
    have hPfst : P_S.map Prod.fst = Measure.dirac (0 : ℝ) := by
      dsimp only [P_S]; rw [Measure.map_fst_prod]; simp
    have hcomp : P_S = (P_S.map Prod.fst) ⊗ₘ κ := by
      dsimp only [P_S] at hPfst ⊢; rw [hPfst, Measure.compProd_const]
    rw [hasCondSqLipschitzCDF_def]
    refine ⟨inferInstance, hcomp, ae_of_all _ fun _ a b ha hab ↦ ?_⟩
    change μ_Y.real {y : ℝ | a ≤ y ^ 2 ∧ y ^ 2 < b} ≤ 2 * (b - a)
    let u : ℝ := max (1 / 2) (√a)
    let v : ℝ := min 1 (√b)
    have hsub : {y : ℝ | a ≤ y ^ 2 ∧ y ^ 2 < b} ∩ Set.Icc (1 / 2 : ℝ) 1 ⊆ Set.Icc u v :=
      fun y ⟨⟨hay, hyb⟩, hy_half, hy_1⟩ ↦ by
        have hy_nn : 0 ≤ y := by linarith
        refine ⟨max_le hy_half ((Real.sqrt_le_sqrt hay).trans_eq (Real.sqrt_sq hy_nn)),
          le_min hy_1 ((Real.sqrt_lt_sqrt (sq_nonneg y) hyb).le.trans_eq' (Real.sqrt_sq hy_nn))⟩
    have hvol_fin : ENNReal.ofReal 2 * volume (Set.Icc u v) ≠ ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hm_le : μ_Y.real {y : ℝ | a ≤ y ^ 2 ∧ y ^ 2 < b} ≤ 2 * max 0 (v - u) := by
      rw [measureReal_def]
      have hres : μ_Y {y : ℝ | a ≤ y ^ 2 ∧ y ^ 2 < b} ≤
          ENNReal.ofReal 2 * volume (Set.Icc u v) := by
        simp only [μ_Y, smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Icc]
        gcongr
      have hle_toReal := ENNReal.toReal_mono hvol_fin hres
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), Real.volume_Icc,
        ENNReal.toReal_ofReal', max_comm (v - u) 0] at hle_toReal
      exact hle_toReal
    have hmax_le : max 0 (v - u) ≤ b - a := max_le (sub_nonneg.mpr hab) (by
      by_cases huv : u < v
      · have hu_half : 1 / 2 ≤ u := le_max_left _ _
        have hv_half : 1 / 2 ≤ v := hu_half.trans huv.le
        have hu_sq : a ≤ u ^ 2 := by
          rw [← Real.sq_sqrt ha]; exact pow_le_pow_left₀ (Real.sqrt_nonneg a) (le_max_right _ _) 2
        have hv_sq : v ^ 2 ≤ b := by
          rw [← Real.sq_sqrt (ha.trans hab)]
          exact pow_le_pow_left₀ (by positivity) (min_le_right _ _) 2
        calc v - u = (v - u) * 1 := (mul_one _).symm
          _ ≤ (v - u) * (v + u) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ = v ^ 2 - u ^ 2 := by ring
          _ ≤ b - a := by linarith
      · linarith)
    linarith
  have hf_bdd : ∀ x, 0 ≤ fInit x ∧ fInit x ≤ 1 := fun x ↦
    ⟨le_min zero_le_one (le_max_left 0 x), min_le_left 1 _⟩
  have hf_lip : ∀ x y, |fInit x - fInit y| ≤ 1 * dist x y := fun x y ↦ by
    have h1 : |min (1 : ℝ) (max 0 x) - min 1 (max 0 y)| ≤ |max (0 : ℝ) x - max 0 y| :=
      (abs_min_sub_min_le_max 1 (max 0 x) 1 (max 0 y)).trans_eq (by simp)
    have h2 : |max (0 : ℝ) x - max 0 y| ≤ |x - y| :=
      (abs_max_sub_max_le_max 0 x 0 y).trans_eq (by simp)
    rw [one_mul, Real.dist_eq]; exact h1.trans h2
  have hlam : lamStar = 9 := by
    have hf0 : fInit 0 = 0 := by norm_num [fInit]
    have h1 := alg2ShrinkageLevel_fin1_const (m₀ := fun _ ↦ 0) (fInit := fInit) (δ := δ)
      (α_cov := α_cov) (z₀ := (0, 3 / 4)) (by norm_num [hf0, δ])
      (by norm_num [resSq_apply]) (by norm_num [α_cov]) (by norm_num [α_cov])
    simpa [lamStar, dS2, hf0, δ, resSq_apply] using h1.trans (by norm_num [hf0, δ, resSq_apply])
  have hp_hat : P_T.real {z : ℝ × ℝ | lamStar * (fInit (THat z.1) + δ) ≤ z.2 ^ 2} = 0 := by
    have hf16 : fInit (1 / 16) = 1 / 16 := by norm_num [fInit]
    have hset : {z : ℝ × ℝ | lamStar * (fInit (THat z.1) + δ) ≤ z.2 ^ 2} =
        univ ×ˢ {y : ℝ | (9 / 8 : ℝ) ≤ y ^ 2} := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, hlam, THat,
        hf16, δ]; norm_num
    rw [hset, measureReal_def]; dsimp only [P_T]
    rw [Measure.prod_prod, measure_univ, one_mul]
    simp only [μ_Y, smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Icc]
    have hemp : {y : ℝ | (9 / 8 : ℝ) ≤ y ^ 2} ∩ Set.Icc (1 / 2 : ℝ) 1 = ∅ := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hy_sq hy_half hy_1; nlinarith
    rw [hemp, measure_empty, mul_zero, ENNReal.toReal_zero]
  have hp_zero : P_T.real {z : ℝ × ℝ | lamStar * (fInit (T₀ z.1) + δ) ≤ z.2 ^ 2} = 1 / 2 := by
    have hf0 : fInit 0 = 0 := by norm_num [fInit]
    have hset : {z : ℝ × ℝ | lamStar * (fInit (T₀ z.1) + δ) ≤ z.2 ^ 2} =
        univ ×ˢ {y : ℝ | (9 / 16 : ℝ) ≤ y ^ 2} := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, hlam, T₀, hf0,
        zero_add, δ]; norm_num
    rw [hset, measureReal_def]; dsimp only [P_T]
    rw [Measure.prod_prod, measure_univ, one_mul]
    simp only [μ_Y, smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Icc]
    have hinter : {y : ℝ | (9 / 16 : ℝ) ≤ y ^ 2} ∩ Set.Icc (1 / 2 : ℝ) 1 =
        Set.Icc (3 / 4 : ℝ) 1 := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
      exact ⟨fun ⟨_, _, _⟩ ↦ ⟨by nlinarith, by linarith⟩,
        fun ⟨_, _⟩ ↦ ⟨by nlinarith, by linarith, by linarith⟩⟩
    rw [hinter, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hint_dist : ∫ z, dist (THat z.1) (T₀ z.1) ∂P_T = 1 / 16 := by
    have hconst : (fun z : ℝ × ℝ ↦ dist (THat z.1) (T₀ z.1)) = fun _ ↦ (1 / 16 : ℝ) := by
      funext z; simp [THat, T₀]
    rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine ⟨hshift, hκ_lip, hf_bdd, hf_lip, hlam, by linarith, ?_⟩
  rw [hp_hat, hp_zero, hint_dist]; norm_num

end CoverageOTCounterexamples

end

end Papers.arxiv_2405_10302
