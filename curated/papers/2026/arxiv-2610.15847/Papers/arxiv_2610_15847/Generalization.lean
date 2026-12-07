module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirreza Zamani, Parastoo Sadeghi, Mikael
   Skoglund, "Residual-Information Generalization Bounds Under Selective Privacy: Extended
   Version", arXiv:2610.15847 (v1), https://arxiv.org/abs/2610.15847v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15847.Transfer
public import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Mutual-Information Generalization and Selective-Privacy Bounds

This module formalizes the i.i.d. sample model, expected and individual-sample mutual-information
generalization bounds (Lemma 1 and `\eqref{eq:ismi}`), selective-privacy generalization bound
(Theorem 1), task-compression refinement (Theorem 3), coordinatewise selective-privacy refinement
(Theorem 4), and block-to-coordinate mutual-information superadditivity
(`\eqref{eq:block-individual}`) for general standard Borel hypothesis spaces $\mathcal{W}$ from
Sections II–IV and Appendices A, C, E, and F of Amirreza Zamani, Parastoo Sadeghi, and Mikael
Skoglund, *"Residual-Information Generalization Bounds Under Selective Privacy: Extended Version"*
(`arXiv:2610.15847v1`), under standard Lean axioms.

## Main declarations

- `IsIIDSample`, `IsIIDSample.iIndepFun`, `IsIIDSample.map_eq`, `IsIIDSample.comp`,
  `IsIIDSample.fst`, `IsIIDSample.snd`: i.i.d. sample predicate and measurable projections.
- `hasSubgaussianMGF_centeredEmpiricalAvg`, `hasSubgaussianMGF_genError`,
  `integral_exp_mul_centeredEmpiricalAvg_le`, `integral_exp_mul_genError_le`,
  `integral_centeredEmpiricalAvg_le_div_add`, `integral_genError_le_div_add`,
  `integral_genError_le_sqrt_mutualInfoRV`, `integral_centeredEmpiricalAvg_le_sqrt_mutualInfoRV`,
  `abs_integral_genError_le_sqrt_mutualInfoRV`, `abs_integral_single_genError_le_sqrt_mutualInfoRV`,
  `abs_integral_genError_le_sum_sqrt_mutualInfoRV`: decoupled MGF bounds, Donsker–Varadhan
  variational step, and expected and individual-sample mutual-information generalization bounds for
  general standard Borel learners.
- `IsSelectivelyPrivate`, `shannonEntropyRVReal_pi_of_iIndepFun`,
  `shannonEntropyRVReal_iid_single_eq`, `shannonEntropyRVReal_iid_eq`, `condEntropyRVReal_iid_eq`,
  `thm_main_info_le`, `thm_main_gen_le`, `thm_compression_info_le`, `thm_compression_gen_le`,
  `thm_individual_coord_info_le`, `thm_individual_gen_le`, `sum_toReal_mutualInfoRV_le_block`:
  selective-privacy, task-compression, and coordinatewise generalization bounds, and
  block-to-coordinate mutual-information superadditivity.

## Source correspondence

- `\label{lem:mi-gen}`, `\label{eq:app-ismi}`:
  `IsIIDSample`, `integral_exp_mul_centeredEmpiricalAvg_le`, `integral_exp_mul_genError_le`,
  `integral_centeredEmpiricalAvg_le_div_add`, `integral_genError_le_div_add`,
  `abs_integral_genError_le_sqrt_mutualInfoRV`, `abs_integral_genError_le_sum_sqrt_mutualInfoRV`.
- `\label{eq:intro-privacy}`, `\label{eq:app-main-final}`: `IsSelectivelyPrivate`,
  `shannonEntropyRVReal_iid_eq`, `condEntropyRVReal_iid_eq`, `thm_main_info_le`, `thm_main_gen_le`.
- `\label{eq:task-rate}`,
  `\label{eq:app-block-sum}`: `thm_compression_info_le`, `thm_compression_gen_le`,
  `thm_individual_coord_info_le`, `thm_individual_gen_le`, `sum_toReal_mutualInfoRV_le_block`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2610_15847

section MIGeneralization
variable {Ω W X Y Z Z' : Type*} [MeasurableSpace Ω]

/-- An $n$-sample $Z_{\mathrm{seq}} : \mathrm{Fin}\; n \to \Omega \to Z$ is i.i.d. with marginal
law $P_Z$ under $P$ if the coordinates are mutually independent (`iIndepFun Z_seq P`) and each
coordinate has pushforward law $P_Z$. -/
def IsIIDSample [MeasurableSpace Z] {n : ℕ} (Z_seq : Fin n → Ω → Z) (P : Measure Ω)
    (P_Z : Measure Z) : Prop :=
  ProbabilityTheory.iIndepFun Z_seq P ∧ ∀ i : Fin n, P.map (Z_seq i) = P_Z

/-- Definitional unfolding of `IsIIDSample`. -/
theorem isIIDSample_def [MeasurableSpace Z] {n : ℕ} (Z_seq : Fin n → Ω → Z) (P : Measure Ω)
    (P_Z : Measure Z) :
    IsIIDSample Z_seq P P_Z =
      (ProbabilityTheory.iIndepFun Z_seq P ∧ ∀ i : Fin n, P.map (Z_seq i) = P_Z) := by
  unfold IsIIDSample; rfl

/-- Characterization of `IsIIDSample`. -/
@[simp, grind =]
theorem isIIDSample_iff [MeasurableSpace Z] {n : ℕ} (Z_seq : Fin n → Ω → Z) (P : Measure Ω)
    (P_Z : Measure Z) :
    IsIIDSample Z_seq P P_Z ↔
      ProbabilityTheory.iIndepFun Z_seq P ∧ ∀ i : Fin n, P.map (Z_seq i) = P_Z := by
  unfold IsIIDSample; rfl

/-- Mutual independence of the coordinates of an `IsIIDSample`. -/
theorem IsIIDSample.iIndepFun [MeasurableSpace Z] {n : ℕ} {Z_seq : Fin n → Ω → Z} {P : Measure Ω}
    {P_Z : Measure Z} (h : IsIIDSample Z_seq P P_Z) :
    ProbabilityTheory.iIndepFun Z_seq P := h.1

/-- Marginal law identity for each coordinate of an `IsIIDSample`. -/
theorem IsIIDSample.map_eq [MeasurableSpace Z] {n : ℕ} {Z_seq : Fin n → Ω → Z} {P : Measure Ω}
    {P_Z : Measure Z} (h : IsIIDSample Z_seq P P_Z) (i : Fin n) :
    P.map (Z_seq i) = P_Z := h.2 i

/-- Composing an i.i.d. sample with a measurable map $g : Z \to Z'$ produces an i.i.d. sample with
marginal law $(P_Z).\mathrm{map}\; g$. -/
theorem IsIIDSample.comp [MeasurableSpace Z] [MeasurableSpace Z'] {n : ℕ}
    {Z_seq : Fin n → Ω → Z} {P : Measure Ω} {P_Z : Measure Z}
    (h : IsIIDSample Z_seq P P_Z) (hZ : ∀ i : Fin n, AEMeasurable (Z_seq i) P)
    {g : Z → Z'} (hg : Measurable g) :
    IsIIDSample (fun i ω ↦ g (Z_seq i ω)) P (P_Z.map g) :=
  ⟨h.1.comp (fun _ ↦ g) (fun _ ↦ hg), fun i ↦ by
    rw [← h.2 i, AEMeasurable.map_map_of_aemeasurable hg.aemeasurable (hZ i)]; rfl⟩

/-- First-coordinate projection of an i.i.d. paired sample
$(X_i, Y_i)_{i=1}^n \sim P_{XY}^{\otimes n}$. -/
theorem IsIIDSample.fst [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}
    {XY_seq : Fin n → Ω → X × Y} {P : Measure Ω} {P_XY : Measure (X × Y)}
    (h : IsIIDSample XY_seq P P_XY) (hXY : ∀ i : Fin n, AEMeasurable (XY_seq i) P) :
    IsIIDSample (fun i ω ↦ (XY_seq i ω).1) P P_XY.fst :=
  h.comp hXY measurable_fst

/-- Second-coordinate projection of an i.i.d. paired sample
$(X_i, Y_i)_{i=1}^n \sim P_{XY}^{\otimes n}$. -/
theorem IsIIDSample.snd [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}
    {XY_seq : Fin n → Ω → X × Y} {P : Measure Ω} {P_XY : Measure (X × Y)}
    (h : IsIIDSample XY_seq P P_XY) (hXY : ∀ i : Fin n, AEMeasurable (XY_seq i) P) :
    IsIIDSample (fun i ω ↦ (XY_seq i ω).2) P P_XY.snd :=
  h.comp hXY measurable_snd

/-- For an i.i.d. task sample $Y^n \sim P_Y^{\otimes n}$ and a $\sigma^2$-sub-Gaussian loss $\ell$,
the centered empirical average $F(w, Y^n)$ has a sub-Gaussian MGF under $P$ with parameter
$n^{-2} \cdot (n \sigma^2)$ for every fixed $w \in W$. -/
theorem hasSubgaussianMGF_centeredEmpiricalAvg [MeasurableSpace Y] {n : ℕ} (hn : 0 < n)
    {Y_seq : Fin n → Ω → Y} {P : Measure Ω} {P_Y : Measure Y}
    {ℓ : W → Y → ℝ} {σSq : ℝ≥0} (hY_meas : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hY : IsIIDSample Y_seq P P_Y) (hsubG : IsSubgaussianLoss P_Y ℓ σSq) (w : W) :
    HasSubgaussianMGF (fun ω ↦ centeredEmpiricalAvg P_Y ℓ w (fun i ↦ Y_seq i ω))
      (⟨((n : ℝ)⁻¹) ^ 2, sq_nonneg _⟩ * (n • σSq)) P := by
  let ξ : Y → ℝ := fun y ↦ ℓ w y - populationRisk P_Y ℓ w
  have hsubGw : HasSubgaussianMGF ξ σSq P_Y := (isSubgaussianLoss_iff _ _ _).1 hsubG w
  have hξ_ae : AEMeasurable ξ P_Y := hsubGw.aemeasurable
  let ξ_mk : Y → ℝ := hξ_ae.mk ξ
  have hξ_mk_subG : HasSubgaussianMGF ξ_mk σSq P_Y := hsubGw.congr hξ_ae.ae_eq_mk
  have hind_mk : iIndepFun (fun i ω ↦ ξ_mk (Y_seq i ω)) P :=
    hY.1.comp (fun _ ↦ ξ_mk) (fun _ ↦ hξ_ae.measurable_mk)
  have hsubG_mk : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasSubgaussianMGF (fun ω ↦ ξ_mk (Y_seq i ω)) σSq P := fun i _ ↦ by
    have hmap : HasSubgaussianMGF ξ_mk σSq (P.map (Y_seq i)) := by rw [hY.2 i]; exact hξ_mk_subG
    exact hmap.of_map (hY_meas i)
  have hsum_mk : HasSubgaussianMGF (fun ω ↦ ∑ i : Fin n, ξ_mk (Y_seq i ω)) (n • σSq) P := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using
      HasSubgaussianMGF.sum_of_iIndepFun hind_mk hsubG_mk
  have hae_each : ∀ i : Fin n,
      (fun ω ↦ ξ_mk (Y_seq i ω)) =ᵐ[P] (fun ω ↦ ξ (Y_seq i ω)) := fun i ↦ by
    have hae_map : ξ_mk =ᵐ[P.map (Y_seq i)] ξ := by rw [hY.2 i]; exact hξ_ae.ae_eq_mk.symm
    exact ae_eq_comp (hY_meas i) hae_map
  have hae_sum : (fun ω ↦ ∑ i : Fin n, ξ_mk (Y_seq i ω)) =ᵐ[P]
      (fun ω ↦ ∑ i : Fin n, ξ (Y_seq i ω)) := by
    filter_upwards [ae_all_iff.2 hae_each] with ω hω
    exact Finset.sum_congr rfl fun i _ ↦ hω i
  exact ((hsum_mk.congr hae_sum).const_mul (n : ℝ)⁻¹).congr
    (ae_of_all _ fun ω ↦ (centeredEmpiricalAvg_eq_sum hn P_Y ℓ w (fun i ↦ Y_seq i ω)).symm)

/-- For an i.i.d. task sample $Y^n \sim P_Y^{\otimes n}$ and a $\sigma^2$-sub-Gaussian loss $\ell$,
the generalization error $\mathrm{gen}(w, Y^n)$ has a sub-Gaussian MGF under $P$ with parameter
$n^{-2} \cdot (n \sigma^2)$ for every fixed $w \in W$. -/
theorem hasSubgaussianMGF_genError [MeasurableSpace Y] {n : ℕ} (hn : 0 < n)
    {Y_seq : Fin n → Ω → Y} {P : Measure Ω} {P_Y : Measure Y}
    {ℓ : W → Y → ℝ} {σSq : ℝ≥0} (hY_meas : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hY : IsIIDSample Y_seq P P_Y) (hsubG : IsSubgaussianLoss P_Y ℓ σSq) (w : W) :
    HasSubgaussianMGF (fun ω ↦ genError P_Y ℓ w (fun i ↦ Y_seq i ω))
      (⟨((n : ℝ)⁻¹) ^ 2, sq_nonneg _⟩ * (n • σSq)) P :=
  ((hasSubgaussianMGF_centeredEmpiricalAvg hn hY_meas hY hsubG w).neg).congr
    (ae_of_all _ fun _ ↦ by simp [Pi.neg_apply])

private lemma subgaussian_exponent_eq {n : ℕ} (hn : 0 < n) (σSq : ℝ≥0) (lam : ℝ) :
    (((⟨((n : ℝ)⁻¹) ^ 2, sq_nonneg _⟩ * (n • σSq) : ℝ≥0) : ℝ) * lam ^ 2 / 2) =
      lam ^ 2 * (σSq : ℝ) / (2 * (n : ℝ)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  change ((n : ℝ)⁻¹ ^ 2 * ((n • σSq : ℝ≥0) : ℝ)) * lam ^ 2 / 2 =
    lam ^ 2 * (σSq : ℝ) / (2 * (n : ℝ))
  rw [NNReal.coe_nsmul, nsmul_eq_mul]
  field_simp

/-- Decoupled MGF bound for the centered empirical average: for fixed $w \in W$ and every
$\lambda \in \mathbb{R}$,
$\mathbb{E}[\exp(\lambda F(w, Y^n))] \le \exp(\lambda^2 \sigma^2 / (2n))$. -/
theorem integral_exp_mul_centeredEmpiricalAvg_le [MeasurableSpace Y] {n : ℕ} (hn : 0 < n)
    {Y_seq : Fin n → Ω → Y} {P : Measure Ω} {P_Y : Measure Y}
    {ℓ : W → Y → ℝ} {σSq : ℝ≥0} (hY_meas : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hY : IsIIDSample Y_seq P P_Y) (hsubG : IsSubgaussianLoss P_Y ℓ σSq) (w : W) (lam : ℝ) :
    ∫ ω, Real.exp (lam * centeredEmpiricalAvg P_Y ℓ w (fun i ↦ Y_seq i ω)) ∂P ≤
      Real.exp (lam ^ 2 * (σSq : ℝ) / (2 * (n : ℝ))) := by
  have h := (hasSubgaussianMGF_centeredEmpiricalAvg hn hY_meas hY hsubG w).mgf_le lam
  rwa [mgf, subgaussian_exponent_eq hn σSq lam] at h

/-- Decoupled MGF bound for the generalization error: for fixed $w \in W$ and every
$\lambda \in \mathbb{R}$,
$\mathbb{E}[\exp(\lambda \mathrm{gen}(w, Y^n))] \le \exp(\lambda^2 \sigma^2 / (2n))$. -/
theorem integral_exp_mul_genError_le [MeasurableSpace Y] {n : ℕ} (hn : 0 < n)
    {Y_seq : Fin n → Ω → Y} {P : Measure Ω} {P_Y : Measure Y}
    {ℓ : W → Y → ℝ} {σSq : ℝ≥0} (hY_meas : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hY : IsIIDSample Y_seq P P_Y) (hsubG : IsSubgaussianLoss P_Y ℓ σSq) (w : W) (lam : ℝ) :
    ∫ ω, Real.exp (lam * genError P_Y ℓ w (fun i ↦ Y_seq i ω)) ∂P ≤
      Real.exp (lam ^ 2 * (σSq : ℝ) / (2 * (n : ℝ))) := by
  have h := (hasSubgaussianMGF_genError hn hY_meas hY hsubG w).mgf_le lam
  rwa [mgf, subgaussian_exponent_eq hn σSq lam] at h

private lemma measurable_uncurry_of_finite_right {B : Type*}
    [MeasurableSpace W] [Finite B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {Φ : W → B → ℝ} (hΦ : ∀ b : B, Measurable (fun w ↦ Φ w b)) :
    Measurable (fun z : W × B ↦ Φ z.1 z.2) := by
  classical
  let _ : Fintype B := Fintype.ofFinite B
  have heq : (fun z : W × B ↦ Φ z.1 z.2) =
      fun z : W × B ↦ ∑ b : B, if z.2 = b then Φ z.1 b else 0 := by
    funext ⟨w, b₀⟩
    rw [Finset.sum_eq_single b₀ (fun b _ hb ↦ ite_eq_right_iff.2 fun h ↦ absurd h.symm hb)
      (fun h ↦ absurd (Finset.mem_univ b₀) h), ite_eq_left_iff.2 fun h ↦ absurd rfl h]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun b _ ↦ ?_
  exact Measurable.ite (measurable_snd (measurableSet_singleton b))
    ((hΦ b).comp measurable_fst) measurable_const

private lemma measurable_populationRisk [MeasurableSpace W] [Finite Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (P_Y : Measure Y) [IsFiniteMeasure P_Y] {ℓ : W → Y → ℝ}
    (hℓ : ∀ y : Y, Measurable (fun w ↦ ℓ w y)) :
    Measurable (populationRisk P_Y ℓ) := by
  let _ : Fintype Y := Fintype.ofFinite Y
  have heq : populationRisk P_Y ℓ = fun w ↦ ∑ y : Y, P_Y.real {y} * ℓ w y := by
    funext w
    rw [populationRisk_def, integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun y _ ↦ smul_eq_mul _ _
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun y _ ↦ measurable_const.mul (hℓ y)

private lemma measurable_genError [MeasurableSpace W] [Finite Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {n : ℕ} (P_Y : Measure Y) [IsFiniteMeasure P_Y] {ℓ : W → Y → ℝ}
    (hℓ : ∀ y : Y, Measurable (fun w ↦ ℓ w y)) (y : Fin n → Y) :
    Measurable (fun w ↦ genError P_Y ℓ w y) := by
  have heq : (fun w ↦ genError P_Y ℓ w y) =
      fun w ↦ populationRisk P_Y ℓ w - (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ w (y i) := by
    funext w; rw [genError_def, empiricalRisk_def]
  rw [heq]
  exact (measurable_populationRisk P_Y hℓ).sub
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ hℓ (y i)))

private lemma measurable_centeredEmpiricalAvg [MeasurableSpace W] [Finite Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {n : ℕ} (P_Y : Measure Y) [IsFiniteMeasure P_Y] {ℓ : W → Y → ℝ}
    (hℓ : ∀ y : Y, Measurable (fun w ↦ ℓ w y)) (y : Fin n → Y) :
    Measurable (fun w ↦ centeredEmpiricalAvg P_Y ℓ w y) := by
  have heq : (fun w ↦ centeredEmpiricalAvg P_Y ℓ w y) = fun w ↦ -genError P_Y ℓ w y := by
    funext w; exact centeredEmpiricalAvg_eq_neg_genError P_Y ℓ w y
  rw [heq]
  exact (measurable_genError P_Y hℓ y).neg

private lemma integrable_exp_prod_of_mgf_le {B : Type*}
    [MeasurableSpace W] [Finite B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {μ₁ : Measure W} {μ₂ : Measure B} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {g : W × B → ℝ} (hg : Measurable g) {C : ℝ}
    (hbound : ∀ w : W, ∫ b, Real.exp (g (w, b)) ∂μ₂ ≤ Real.exp C) :
    Integrable (fun z : W × B ↦ Real.exp (g z)) (μ₁.prod μ₂) := by
  refine ⟨(Real.measurable_exp.comp hg).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  rw [lintegral_prod (f := fun z ↦ ENNReal.ofReal (Real.exp (g z)))
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hg)).aemeasurable]
  have hinner : ∀ w : W,
      ∫⁻ b, ENNReal.ofReal (Real.exp (g (w, b))) ∂μ₂ ≤ ENNReal.ofReal (Real.exp C) := fun w ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (hbound w)
  calc ∫⁻ w, ∫⁻ b, ENNReal.ofReal (Real.exp (g (w, b))) ∂μ₂ ∂μ₁
      ≤ ∫⁻ _, ENNReal.ofReal (Real.exp C) ∂μ₁ := lintegral_mono hinner
    _ = ENNReal.ofReal (Real.exp C) := by simp
    _ < ∞ := ENNReal.ofReal_lt_top

/-- Automatic integrability under the coupled law $\mu = P_{WB}$ whenever $I(W; B) < \infty$ and
$\Phi(w, B)$ has finite two-sided exponential moments under the decoupled law $\nu = P_W \otimes
P_B$. -/
private lemma integrable_coupled_of_two_sided_mgf {B : Type*}
    [MeasurableSpace W] [StandardBorelSpace W]
    [Finite B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {W_rv : Ω → W} {B_rv : Ω → B} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hB : AEMeasurable B_rv P)
    {Φ : W → B → ℝ} (hΦ_meas : ∀ b : B, Measurable (fun w ↦ Φ w b)) {C₁ : ℝ}
    (hmgf_pos : ∀ w : W, ∫ ω, Real.exp (Φ w (B_rv ω)) ∂P ≤ Real.exp C₁)
    (hmgf_neg : ∀ w : W, ∫ ω, Real.exp (-Φ w (B_rv ω)) ∂P ≤ Real.exp C₁) :
    Integrable (fun z : W × B ↦ Φ z.1 z.2) (P.map fun ω ↦ (W_rv ω, B_rv ω)) := by
  have : DiscreteMeasurableSpace B := ⟨fun s ↦ (Set.toFinite s).measurableSet⟩
  let μ : Measure (W × B) := P.map fun ω ↦ (W_rv ω, B_rv ω)
  let ν : Measure (W × B) := μ.fst.prod μ.snd
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (hW.prodMk hB) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hfin : klDiv μ ν ≠ ∞ := by
    rw [← mutualInfo_def, ← mutualInfoRV_def]
    exact mutualInfoRV_ne_top_of_finite_right hW hB
  obtain ⟨hac, hklInt⟩ := klDiv_ne_top_iff.1 hfin
  have hklFun_int : Integrable (fun z : W × B ↦ klFun (μ.rnDeriv ν z).toReal) ν :=
    (integrable_klFun_rnDeriv_iff hac).2 hklInt
  have hΦ : Measurable (fun z : W × B ↦ Φ z.1 z.2) := measurable_uncurry_of_finite_right hΦ_meas
  have h_eq_snd : ∀ (w : W) (c : ℝ),
      ∫ b, Real.exp (c * Φ w b) ∂μ.snd = ∫ ω, Real.exp (c * Φ w (B_rv ω)) ∂P := fun w c ↦ by
    rw [Measure.snd_map_prodMk₀ hW hB,
      integral_map hB (Measurable.of_discrete.aestronglyMeasurable)]
  have hexp_pos : Integrable (fun z : W × B ↦ Real.exp (Φ z.1 z.2)) ν :=
    integrable_exp_prod_of_mgf_le hΦ fun w ↦ by
      have h := h_eq_snd w 1; simp only [one_mul] at h; rw [h]; exact hmgf_pos w
  have hexp_neg : Integrable (fun z : W × B ↦ Real.exp (-Φ z.1 z.2)) ν :=
    integrable_exp_prod_of_mgf_le hΦ.neg fun w ↦ by
      have h := h_eq_snd w (-1); simp only [neg_one_mul] at h; rw [h]; exact hmgf_neg w
  have hexp_abs : Integrable (fun z : W × B ↦ Real.exp |Φ z.1 z.2|) ν := by
    refine (hexp_pos.add hexp_neg).mono'
      (Real.measurable_exp.comp (continuous_abs.measurable.comp hΦ)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    change Real.exp |Φ z.1 z.2| ≤ Real.exp (Φ z.1 z.2) + Real.exp (-Φ z.1 z.2)
    rcases le_total 0 (Φ z.1 z.2) with h0 | h0
    · rw [abs_of_nonneg h0]; linarith [Real.exp_pos (-Φ z.1 z.2)]
    · rw [abs_of_nonpos h0]; linarith [Real.exp_pos (Φ z.1 z.2)]
  have hrn_smul : Integrable (fun z : W × B ↦ (μ.rnDeriv ν z).toReal • Φ z.1 z.2) ν := by
    have hdom : Integrable
        (fun z : W × B ↦ klFun (μ.rnDeriv ν z).toReal + (Real.exp |Φ z.1 z.2| - 1)) ν :=
      hklFun_int.add (hexp_abs.sub (integrable_const 1))
    refine hdom.mono'
      (((Measure.measurable_rnDeriv μ ν).ennreal_toReal.smul hΦ).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    have hkl := TauCeti.mul_sub_exp_sub_one_le_klFun
      (x := (μ.rnDeriv ν z).toReal) ENNReal.toReal_nonneg |Φ z.1 z.2|
    linarith
  change Integrable (fun z : W × B ↦ Φ z.1 z.2) μ
  rw [← Measure.withDensity_rnDeriv_eq μ ν hac]
  exact (integrable_withDensity_iff (Measure.measurable_rnDeriv μ ν)
    (Measure.rnDeriv_lt_top μ ν)).2
    (hrn_smul.congr (ae_of_all _ fun z ↦ by simp [smul_eq_mul, mul_comm]))

/-- General change-of-measure variational step (Donsker–Varadhan) for any standard Borel learner
space $W$ and finite-alphabet block $B$: if $\Phi : W \times B \to \mathbb{R}$ is measurable in $w$
and satisfies a uniform decoupled MGF bound $\mathbb{E}[\exp(\lambda \Phi(w, B))] \le \exp(C)$
together with finite two-sided exponential moments, then
$\lambda \mathbb{E}[\Phi(W, B)] \le I(W; B) + C$. -/
private theorem mul_integral_le_toReal_mutualInfoRV_add {B : Type*}
    [MeasurableSpace W] [StandardBorelSpace W]
    [Finite B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {W_rv : Ω → W} {B_rv : Ω → B} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hB : AEMeasurable B_rv P)
    (Φ : W → B → ℝ) (hΦ_meas : ∀ b : B, Measurable (fun w ↦ Φ w b)) (lam C C₁ : ℝ)
    (hmgf : ∀ w : W, ∫ ω, Real.exp (lam * Φ w (B_rv ω)) ∂P ≤ Real.exp C)
    (hmgf_pos : ∀ w : W, ∫ ω, Real.exp (Φ w (B_rv ω)) ∂P ≤ Real.exp C₁)
    (hmgf_neg : ∀ w : W, ∫ ω, Real.exp (-Φ w (B_rv ω)) ∂P ≤ Real.exp C₁) :
    lam * ∫ ω, Φ (W_rv ω) (B_rv ω) ∂P ≤ (mutualInfoRV W_rv B_rv P).toReal + C := by
  have : DiscreteMeasurableSpace B := ⟨fun s ↦ (Set.toFinite s).measurableSet⟩
  let μ : Measure (W × B) := P.map fun ω ↦ (W_rv ω, B_rv ω)
  let ν : Measure (W × B) := μ.fst.prod μ.snd
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (hW.prodMk hB) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let f : W × B → ℝ := fun z ↦ lam * Φ z.1 z.2
  have hΦ : Measurable (fun z : W × B ↦ Φ z.1 z.2) := measurable_uncurry_of_finite_right hΦ_meas
  have hf_meas : Measurable f := measurable_const.mul hΦ
  have hf_int_μ : Integrable f μ :=
    (integrable_coupled_of_two_sided_mgf hW hB hΦ_meas hmgf_pos hmgf_neg).const_mul lam
  have hinner : ∀ w : W, ∫ b, Real.exp (f (w, b)) ∂μ.snd ≤ Real.exp C := fun w ↦ by
    rw [Measure.snd_map_prodMk₀ hW hB,
      integral_map hB (Measurable.of_discrete.aestronglyMeasurable)]
    exact hmgf w
  have hexp_int_ν : Integrable (fun z ↦ Real.exp (f z)) ν :=
    integrable_exp_prod_of_mgf_le hf_meas hinner
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := μ) (ν := ν)
    (f := f) hf_int_μ hexp_int_ν
  have hkl : klDiv μ ν = mutualInfoRV W_rv B_rv P := by rw [mutualInfoRV_def, mutualInfo_def]
  rw [hkl] at hdv
  have hfin : mutualInfoRV W_rv B_rv P ≠ ∞ := mutualInfoRV_ne_top_of_finite_right hW hB
  have hdv_real : ∫ z, f z ∂μ - Real.log (∫ z, Real.exp (f z) ∂ν) ≤
      (mutualInfoRV W_rv B_rv P).toReal := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hdv
  have hint_μ : ∫ z, f z ∂μ = lam * ∫ ω, Φ (W_rv ω) (B_rv ω) ∂P := by
    rw [integral_map (hW.prodMk hB) hf_meas.aestronglyMeasurable]
    exact integral_const_mul lam _
  have hint_ν_pos : 0 < ∫ z, Real.exp (f z) ∂ν := integral_exp_pos hexp_int_ν
  have hint_ν_le : ∫ z, Real.exp (f z) ∂ν ≤ Real.exp C := by
    rw [integral_prod _ hexp_int_ν]
    exact (integral_mono hexp_int_ν.integral_prod_left (integrable_const _) hinner).trans_eq
      (by simp)
  have hlog_le : Real.log (∫ z, Real.exp (f z) ∂ν) ≤ C :=
    (Real.log_le_log hint_ν_pos hint_ν_le).trans_eq (Real.log_exp C)
  linarith

/-- Donsker–Varadhan variational step for the centered empirical average: for any standard Borel
learner space $W$, $\lambda > 0$, and measurable $\sigma^2$-sub-Gaussian loss $\ell$,
$\mathbb{E}[F(W, Y^n)] \le \frac{I(W; Y^n)}{\lambda} + \frac{\lambda \sigma^2}{2n}$. -/
theorem integral_centeredEmpiricalAvg_le_div_add
    [MeasurableSpace W] [StandardBorelSpace W]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n : ℕ} (hn : 0 < n) {W_rv : Ω → W} {Y_seq : Fin n → Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] {P_Y : Measure Y} [IsProbabilityMeasure P_Y]
    {ℓ : W → Y → ℝ} {σSq : ℝ≥0} (hW : AEMeasurable W_rv P)
    (hY_meas : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hY : IsIIDSample Y_seq P P_Y) (hℓ : ∀ y : Y, Measurable (fun w ↦ ℓ w y))
    (hsubG : IsSubgaussianLoss P_Y ℓ σSq) {lam : ℝ} (hlam : 0 < lam) :
    ∫ ω, centeredEmpiricalAvg P_Y ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P ≤
      (mutualInfoRV W_rv (fun ω i ↦ Y_seq i ω) P).toReal / lam +
        lam * (σSq : ℝ) / (2 * (n : ℝ)) := by
  have hmul := mul_integral_le_toReal_mutualInfoRV_add hW (AEMeasurable.of_eval hY_meas)
    (centeredEmpiricalAvg P_Y ℓ) (measurable_centeredEmpiricalAvg P_Y hℓ)
    lam (lam ^ 2 * (σSq : ℝ) / (2 * (n : ℝ))) ((σSq : ℝ) / (2 * (n : ℝ)))
    (fun w ↦ integral_exp_mul_centeredEmpiricalAvg_le hn hY_meas hY hsubG w lam)
    (fun w ↦ by
      simpa using integral_exp_mul_centeredEmpiricalAvg_le hn hY_meas hY hsubG w 1)
    (fun w ↦ by
      simpa using integral_exp_mul_centeredEmpiricalAvg_le hn hY_meas hY hsubG w (-1))
  rw [← le_div_iff₀' hlam] at hmul
  refine hmul.trans_eq ?_; have := hlam.ne'; field_simp

/-- Donsker–Varadhan variational step for the generalization error: for any standard Borel learner
space $W$, $\lambda > 0$, and measurable $\sigma^2$-sub-Gaussian loss $\ell$,
$\mathbb{E}[\mathrm{gen}(W, Y^n)] \le \frac{I(W; Y^n)}{\lambda} + \frac{\lambda \sigma^2}{2n}$. -/
theorem integral_genError_le_div_add
    [MeasurableSpace W] [StandardBorelSpace W]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n : ℕ} (hn : 0 < n) {W_rv : Ω → W} {Y_seq : Fin n → Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] {P_Y : Measure Y} [IsProbabilityMeasure P_Y]
    {ℓ : W → Y → ℝ} {σSq : ℝ≥0} (hW : AEMeasurable W_rv P)
    (hY_meas : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hY : IsIIDSample Y_seq P P_Y) (hℓ : ∀ y : Y, Measurable (fun w ↦ ℓ w y))
    (hsubG : IsSubgaussianLoss P_Y ℓ σSq) {lam : ℝ} (hlam : 0 < lam) :
    ∫ ω, genError P_Y ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P ≤
      (mutualInfoRV W_rv (fun ω i ↦ Y_seq i ω) P).toReal / lam +
        lam * (σSq : ℝ) / (2 * (n : ℝ)) := by
  have hmul := mul_integral_le_toReal_mutualInfoRV_add hW (AEMeasurable.of_eval hY_meas)
    (genError P_Y ℓ) (measurable_genError P_Y hℓ)
    lam (lam ^ 2 * (σSq : ℝ) / (2 * (n : ℝ))) ((σSq : ℝ) / (2 * (n : ℝ)))
    (fun w ↦ integral_exp_mul_genError_le hn hY_meas hY hsubG w lam)
    (fun w ↦ by simpa using integral_exp_mul_genError_le hn hY_meas hY hsubG w 1)
    (fun w ↦ by simpa using integral_exp_mul_genError_le hn hY_meas hY hsubG w (-1))
  rw [← le_div_iff₀' hlam] at hmul
  refine hmul.trans_eq ?_; have := hlam.ne'; field_simp

private lemma le_sqrt_four_mul_of_forall_pos_le {a I c : ℝ} (hI : 0 ≤ I) (hc : 0 ≤ c)
    (h : ∀ lam : ℝ, 0 < lam → a ≤ I / lam + lam * c) :
    a ≤ Real.sqrt (4 * c * I) := by
  rcases hI.eq_or_lt with rfl | hI_pos
  · rw [mul_zero, Real.sqrt_zero]
    rcases hc.eq_or_lt with rfl | hc_pos
    · simpa using h 1 zero_lt_one
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h1 := h (ε / c) (div_pos hε hc_pos)
      rw [zero_div, zero_add, div_mul_cancel₀ _ hc_pos.ne'] at h1; linarith
  · rcases hc.eq_or_lt with rfl | hc_pos
    · rw [mul_zero, zero_mul, Real.sqrt_zero]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h1 := h (I / ε) (div_pos hI_pos hε)
      rw [mul_zero, add_zero, div_div_cancel₀ hI_pos.ne'] at h1; linarith
    · let lam := Real.sqrt (I / c)
      have hlam_pos : 0 < lam := Real.sqrt_pos.2 (div_pos hI_pos hc_pos)
      have hlam_ne : lam ≠ 0 := hlam_pos.ne'
      have hI_eq : I = c * lam ^ 2 := by
        rw [Real.sq_sqrt (div_nonneg hI hc), mul_div_cancel₀ _ hc_pos.ne']
      refine (h lam hlam_pos).trans_eq ?_
      have hsum : I / lam + lam * c = 2 * c * lam := by rw [hI_eq]; field_simp; ring
      rw [hsum, ← Real.sqrt_sq (by positivity : 0 ≤ 2 * c * lam), hI_eq]
      congr 1; ring

/-- One-sided expected mutual-information generalization bound:
$\mathbb{E}[\mathrm{gen}(W, Y^n)] \le \sqrt{\frac{2\sigma^2}{n} I(W; Y^n)}$. -/
theorem integral_genError_le_sqrt_mutualInfoRV
    [MeasurableSpace W] [StandardBorelSpace W]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n : ℕ} (hn : 0 < n) {W_rv : Ω → W} {Y_seq : Fin n → Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] {P_Y : Measure Y} [IsProbabilityMeasure P_Y]
    {ℓ : W → Y → ℝ} {σSq : ℝ≥0} (hW : AEMeasurable W_rv P)
    (hY_meas : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hY : IsIIDSample Y_seq P P_Y) (hℓ : ∀ y : Y, Measurable (fun w ↦ ℓ w y))
    (hsubG : IsSubgaussianLoss P_Y ℓ σSq) :
    ∫ ω, genError P_Y ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P ≤
      Real.sqrt ((2 * (σSq : ℝ) / (n : ℝ)) *
        (mutualInfoRV W_rv (fun ω i ↦ Y_seq i ω) P).toReal) := by
  have hc : 0 ≤ (σSq : ℝ) / (2 * (n : ℝ)) := by positivity
  refine (le_sqrt_four_mul_of_forall_pos_le ENNReal.toReal_nonneg hc fun lam hlam ↦ ?_).trans_eq
    (by congr 1; ring)
  simpa only [mul_div_assoc] using integral_genError_le_div_add hn hW hY_meas hY hℓ hsubG hlam

/-- One-sided expected mutual-information bound for the centered empirical average:
$\mathbb{E}[F(W, Y^n)] \le \sqrt{\frac{2\sigma^2}{n} I(W; Y^n)}$. -/
theorem integral_centeredEmpiricalAvg_le_sqrt_mutualInfoRV
    [MeasurableSpace W] [StandardBorelSpace W]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n : ℕ} (hn : 0 < n) {W_rv : Ω → W} {Y_seq : Fin n → Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] {P_Y : Measure Y} [IsProbabilityMeasure P_Y]
    {ℓ : W → Y → ℝ} {σSq : ℝ≥0} (hW : AEMeasurable W_rv P)
    (hY_meas : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hY : IsIIDSample Y_seq P P_Y) (hℓ : ∀ y : Y, Measurable (fun w ↦ ℓ w y))
    (hsubG : IsSubgaussianLoss P_Y ℓ σSq) :
    ∫ ω, centeredEmpiricalAvg P_Y ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P ≤
      Real.sqrt ((2 * (σSq : ℝ) / (n : ℝ)) *
        (mutualInfoRV W_rv (fun ω i ↦ Y_seq i ω) P).toReal) := by
  have hc : 0 ≤ (σSq : ℝ) / (2 * (n : ℝ)) := by positivity
  refine (le_sqrt_four_mul_of_forall_pos_le ENNReal.toReal_nonneg hc fun lam hlam ↦ ?_).trans_eq
    (by congr 1; ring)
  simpa only [mul_div_assoc] using
    integral_centeredEmpiricalAvg_le_div_add hn hW hY_meas hY hℓ hsubG hlam

/-- Expected mutual-information generalization bound (Lemma 1): for any standard Borel learner
space $W$, i.i.d. task sample $Y^n \sim P_Y^{\otimes n}$, and measurable $\sigma^2$-sub-Gaussian
loss $\ell$,
$|\mathbb{E}[\mathrm{gen}(W, Y^n)]| \le \sqrt{\frac{2\sigma^2}{n} I(W; Y^n)}$. -/
theorem abs_integral_genError_le_sqrt_mutualInfoRV
    [MeasurableSpace W] [StandardBorelSpace W]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n : ℕ} (hn : 0 < n) {W_rv : Ω → W} {Y_seq : Fin n → Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] {P_Y : Measure Y} [IsProbabilityMeasure P_Y]
    {ℓ : W → Y → ℝ} {σSq : ℝ≥0} (hW : AEMeasurable W_rv P)
    (hY_meas : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hY : IsIIDSample Y_seq P P_Y) (hℓ : ∀ y : Y, Measurable (fun w ↦ ℓ w y))
    (hsubG : IsSubgaussianLoss P_Y ℓ σSq) :
    |∫ ω, genError P_Y ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P| ≤
      Real.sqrt ((2 * (σSq : ℝ) / (n : ℝ)) *
        (mutualInfoRV W_rv (fun ω i ↦ Y_seq i ω) P).toReal) := by
  rw [abs_le]
  refine ⟨?_, integral_genError_le_sqrt_mutualInfoRV hn hW hY_meas hY hℓ hsubG⟩
  have hneg : -(∫ ω, genError P_Y ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P) =
      ∫ ω, centeredEmpiricalAvg P_Y ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P := by
    rw [← integral_neg]
    exact integral_congr_ae
      (ae_of_all _ fun ω ↦ (centeredEmpiricalAvg_eq_neg_genError _ _ _ _).symm)
  linarith [integral_centeredEmpiricalAvg_le_sqrt_mutualInfoRV hn hW hY_meas hY hℓ hsubG]

/-- Single-record mutual-information deviation bound: for any standard Borel learner space $W$ and
a single task variable $Y_i \sim P_Y$,
$|\mathbb{E}[L_P(W) - \ell(W, Y_i)]| \le \sqrt{2\sigma^2 I(W; Y_i)}$. -/
theorem abs_integral_single_genError_le_sqrt_mutualInfoRV
    [MeasurableSpace W] [StandardBorelSpace W]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {W_rv : Ω → W} {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    {P_Y : Measure Y} [IsProbabilityMeasure P_Y] {ℓ : W → Y → ℝ} {σSq : ℝ≥0}
    (hW : AEMeasurable W_rv P) (hY : AEMeasurable Y_rv P) (hY_map : P.map Y_rv = P_Y)
    (hℓ : ∀ y : Y, Measurable (fun w ↦ ℓ w y))
    (hsubG : IsSubgaussianLoss P_Y ℓ σSq) :
    |∫ ω, (populationRisk P_Y ℓ (W_rv ω) - ℓ (W_rv ω) (Y_rv ω)) ∂P| ≤
      Real.sqrt (2 * (σSq : ℝ) * (mutualInfoRV W_rv Y_rv P).toReal) := by
  have hΦ_pos_meas : ∀ y : Y, Measurable (fun w ↦ populationRisk P_Y ℓ w - ℓ w y) :=
    fun y ↦ (measurable_populationRisk P_Y hℓ).sub (hℓ y)
  have hΦ_neg_meas : ∀ y : Y, Measurable (fun w ↦ ℓ w y - populationRisk P_Y ℓ w) :=
    fun y ↦ (hℓ y).sub (measurable_populationRisk P_Y hℓ)
  have hmgf_pos : ∀ (lam : ℝ) (w : W),
      ∫ ω, Real.exp (lam * (populationRisk P_Y ℓ w - ℓ w (Y_rv ω))) ∂P ≤
        Real.exp (lam ^ 2 * (σSq : ℝ) / 2) := fun lam w ↦ by
    have hmap : HasSubgaussianMGF (fun y ↦ populationRisk P_Y ℓ w - ℓ w y) σSq (P.map Y_rv) := by
      rw [hY_map]; exact hsubG.hasSubgaussianMGF_sub_left w
    have h := (hmap.of_map hY).mgf_le lam
    rwa [mgf, show (σSq : ℝ) * lam ^ 2 / 2 = lam ^ 2 * (σSq : ℝ) / 2 by ring] at h
  have hmgf_neg : ∀ (lam : ℝ) (w : W),
      ∫ ω, Real.exp (lam * (ℓ w (Y_rv ω) - populationRisk P_Y ℓ w)) ∂P ≤
        Real.exp (lam ^ 2 * (σSq : ℝ) / 2) := fun lam w ↦ by
    have hmap : HasSubgaussianMGF (fun y ↦ ℓ w y - populationRisk P_Y ℓ w) σSq (P.map Y_rv) := by
      rw [hY_map]; exact (isSubgaussianLoss_iff _ _ _).1 hsubG w
    have h := (hmap.of_map hY).mgf_le lam
    rwa [mgf, show (σSq : ℝ) * lam ^ 2 / 2 = lam ^ 2 * (σSq : ℝ) / 2 by ring] at h
  have hc : 0 ≤ (σSq : ℝ) / 2 := by positivity
  have h1 : ∫ ω, (populationRisk P_Y ℓ (W_rv ω) - ℓ (W_rv ω) (Y_rv ω)) ∂P ≤
      Real.sqrt (2 * (σSq : ℝ) * (mutualInfoRV W_rv Y_rv P).toReal) := by
    refine (le_sqrt_four_mul_of_forall_pos_le ENNReal.toReal_nonneg hc fun lam hlam ↦ ?_).trans_eq
      (by congr 1; ring)
    have hmul := mul_integral_le_toReal_mutualInfoRV_add hW hY
      (fun w y ↦ populationRisk P_Y ℓ w - ℓ w y) hΦ_pos_meas lam (lam ^ 2 * (σSq : ℝ) / 2)
      ((σSq : ℝ) / 2) (hmgf_pos lam)
      (fun w ↦ by simpa using hmgf_pos 1 w)
      (fun w ↦ by simpa using hmgf_pos (-1) w)
    rw [← le_div_iff₀' hlam] at hmul
    refine hmul.trans_eq ?_; have := hlam.ne'; field_simp
  have h2 : ∫ ω, (ℓ (W_rv ω) (Y_rv ω) - populationRisk P_Y ℓ (W_rv ω)) ∂P ≤
      Real.sqrt (2 * (σSq : ℝ) * (mutualInfoRV W_rv Y_rv P).toReal) := by
    refine (le_sqrt_four_mul_of_forall_pos_le ENNReal.toReal_nonneg hc fun lam hlam ↦ ?_).trans_eq
      (by congr 1; ring)
    have hmul := mul_integral_le_toReal_mutualInfoRV_add hW hY
      (fun w y ↦ ℓ w y - populationRisk P_Y ℓ w) hΦ_neg_meas lam (lam ^ 2 * (σSq : ℝ) / 2)
      ((σSq : ℝ) / 2) (hmgf_neg lam)
      (fun w ↦ by simpa using hmgf_neg 1 w)
      (fun w ↦ by simpa using hmgf_neg (-1) w)
    rw [← le_div_iff₀' hlam] at hmul
    refine hmul.trans_eq ?_; have := hlam.ne'; field_simp
  rw [abs_le]
  refine ⟨?_, h1⟩
  have hneg : -(∫ ω, (populationRisk P_Y ℓ (W_rv ω) - ℓ (W_rv ω) (Y_rv ω)) ∂P) =
      ∫ ω, (ℓ (W_rv ω) (Y_rv ω) - populationRisk P_Y ℓ (W_rv ω)) ∂P := by
    rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  linarith

/-- Individual-sample mutual-information generalization bound (`\eqref{eq:ismi}`): for any standard
Borel learner space $W$, if each task record $Y_i$ has marginal law $P_Y$ (not requiring
independence across $i$) and $\ell$ is measurable and $\sigma^2$-sub-Gaussian under $P_Y$, then
$|\mathbb{E}[\mathrm{gen}(W, Y^n)]| \le \frac{1}{n} \sum_{i=1}^n \sqrt{2\sigma^2 I(W; Y_i)}$. -/
theorem abs_integral_genError_le_sum_sqrt_mutualInfoRV
    [MeasurableSpace W] [StandardBorelSpace W]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n : ℕ} (hn : 0 < n) {W_rv : Ω → W} {Y_seq : Fin n → Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] {P_Y : Measure Y} [IsProbabilityMeasure P_Y]
    {ℓ : W → Y → ℝ} {σSq : ℝ≥0} (hW : AEMeasurable W_rv P)
    (hY_meas : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hY_id : ∀ i : Fin n, P.map (Y_seq i) = P_Y)
    (hℓ : ∀ y : Y, Measurable (fun w ↦ ℓ w y))
    (hsubG : IsSubgaussianLoss P_Y ℓ σSq) :
    |∫ ω, genError P_Y ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P| ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        Real.sqrt (2 * (σSq : ℝ) * (mutualInfoRV W_rv (Y_seq i) P).toReal) := by
  have hint_each : ∀ i : Fin n,
      Integrable (fun ω ↦ populationRisk P_Y ℓ (W_rv ω) - ℓ (W_rv ω) (Y_seq i ω)) P := fun i ↦ by
    have hΦ_meas : ∀ y : Y, Measurable (fun w ↦ populationRisk P_Y ℓ w - ℓ w y) :=
      fun y ↦ (measurable_populationRisk P_Y hℓ).sub (hℓ y)
    have hmgf_pos : ∀ w : W,
        ∫ ω, Real.exp (populationRisk P_Y ℓ w - ℓ w (Y_seq i ω)) ∂P ≤
          Real.exp ((σSq : ℝ) / 2) := fun w ↦ by
      have hmap : HasSubgaussianMGF (fun y ↦ populationRisk P_Y ℓ w - ℓ w y) σSq
          (P.map (Y_seq i)) := by rw [hY_id i]; exact hsubG.hasSubgaussianMGF_sub_left w
      have h := (hmap.of_map (hY_meas i)).mgf_le 1
      simpa [mgf] using h
    have hmgf_neg : ∀ w : W,
        ∫ ω, Real.exp (-(populationRisk P_Y ℓ w - ℓ w (Y_seq i ω))) ∂P ≤
          Real.exp ((σSq : ℝ) / 2) := fun w ↦ by
      have hmap : HasSubgaussianMGF (fun y ↦ populationRisk P_Y ℓ w - ℓ w y) σSq
          (P.map (Y_seq i)) := by rw [hY_id i]; exact hsubG.hasSubgaussianMGF_sub_left w
      have h := (hmap.of_map (hY_meas i)).mgf_le (-1)
      simpa [mgf] using h
    have hmap := integrable_coupled_of_two_sided_mgf hW (hY_meas i) hΦ_meas hmgf_pos hmgf_neg
    exact (integrable_map_measure hmap.aestronglyMeasurable (hW.prodMk (hY_meas i))).1 hmap
  have heq : ∫ ω, genError P_Y ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        ∫ ω, (populationRisk P_Y ℓ (W_rv ω) - ℓ (W_rv ω) (Y_seq i ω)) ∂P := by
    rw [integral_congr_ae (ae_of_all _ fun ω ↦ genError_eq_sum hn P_Y ℓ (W_rv ω) _),
      integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_each i]
  rw [heq, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
  exact Finset.sum_le_sum fun i _ ↦
    abs_integral_single_genError_le_sqrt_mutualInfoRV hW (hY_meas i) (hY_id i) hℓ hsubG

end MIGeneralization

section SelectivePrivacy
variable {Ω W X Y Z : Type*} [MeasurableSpace Ω]

/-- A randomized learner $W$ is $(X, \epsilon)$-selectively private if its mutual information with
the protected variable $X$ is finite and at most $\epsilon$. -/
def IsSelectivelyPrivate [MeasurableSpace W] [MeasurableSpace X]
    (W_rv : Ω → W) (X_rv : Ω → X) (P : Measure Ω) (ε : ℝ) : Prop :=
  mutualInfoRV W_rv X_rv P ≠ ⊤ ∧ (mutualInfoRV W_rv X_rv P).toReal ≤ ε

/-- Definitional unfolding of `IsSelectivelyPrivate`. -/
theorem isSelectivelyPrivate_def [MeasurableSpace W] [MeasurableSpace X]
    (W_rv : Ω → W) (X_rv : Ω → X) (P : Measure Ω) (ε : ℝ) :
    IsSelectivelyPrivate W_rv X_rv P ε =
      (mutualInfoRV W_rv X_rv P ≠ ⊤ ∧ (mutualInfoRV W_rv X_rv P).toReal ≤ ε) := by
  unfold IsSelectivelyPrivate; rfl

/-- Characterization of `IsSelectivelyPrivate`. -/
@[simp, grind =]
theorem isSelectivelyPrivate_iff [MeasurableSpace W] [MeasurableSpace X]
    (W_rv : Ω → W) (X_rv : Ω → X) (P : Measure Ω) (ε : ℝ) :
    IsSelectivelyPrivate W_rv X_rv P ε ↔
      mutualInfoRV W_rv X_rv P ≠ ⊤ ∧ (mutualInfoRV W_rv X_rv P).toReal ≤ ε := by
  unfold IsSelectivelyPrivate; rfl

/-- A selectively private learner has finite mutual information with the protected variable. -/
theorem IsSelectivelyPrivate.ne_top [MeasurableSpace W] [MeasurableSpace X]
    {W_rv : Ω → W} {X_rv : Ω → X} {P : Measure Ω} {ε : ℝ}
    (h : IsSelectivelyPrivate W_rv X_rv P ε) :
    mutualInfoRV W_rv X_rv P ≠ ⊤ :=
  ((isSelectivelyPrivate_iff W_rv X_rv P ε).1 h).1

/-- A selectively private learner satisfies the real-valued mutual-information bound
$I(W; X) \le \epsilon$. -/
theorem IsSelectivelyPrivate.toReal_le [MeasurableSpace W] [MeasurableSpace X]
    {W_rv : Ω → W} {X_rv : Ω → X} {P : Measure Ω} {ε : ℝ}
    (h : IsSelectivelyPrivate W_rv X_rv P ε) :
    (mutualInfoRV W_rv X_rv P).toReal ≤ ε :=
  ((isSelectivelyPrivate_iff W_rv X_rv P ε).1 h).2

/-- For a standard Borel learner $W$ and a finite-alphabet protected variable $X$, any real bound
$(I(W; X)).\mathrm{toReal} \le \epsilon$ establishes $(X, \epsilon)$-selective privacy. -/
theorem isSelectivelyPrivate_of_finite_right
    [MeasurableSpace W] [StandardBorelSpace W]
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {W_rv : Ω → W} {X_rv : Ω → X} {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℝ}
    (hW : AEMeasurable W_rv P) (hX : AEMeasurable X_rv P)
    (hle : (mutualInfoRV W_rv X_rv P).toReal ≤ ε) :
    IsSelectivelyPrivate W_rv X_rv P ε :=
  (isSelectivelyPrivate_iff W_rv X_rv P ε).2 ⟨mutualInfoRV_ne_top_of_finite_right hW hX, hle⟩

/-- For finite-alphabet random variables $W$ and $X$, any real bound
$(I(W; X)).\mathrm{toReal} \le \epsilon$ establishes $(X, \epsilon)$-selective privacy. -/
theorem isSelectivelyPrivate_of_finite
    [Finite W] [MeasurableSpace W] [MeasurableSingletonClass W]
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {W_rv : Ω → W} {X_rv : Ω → X} {P : Measure Ω} [IsFiniteMeasure P] {ε : ℝ}
    (hle : (mutualInfoRV W_rv X_rv P).toReal ≤ ε) :
    IsSelectivelyPrivate W_rv X_rv P ε :=
  (isSelectivelyPrivate_iff W_rv X_rv P ε).2 ⟨mutualInfoRV_ne_top_of_fintype W_rv X_rv P, hle⟩

/-- For a mutually independent family of finite-alphabet random variables $(Z_i)_{i=1}^n$, the joint
Shannon entropy equals the sum of the coordinate Shannon entropies:
$H(Z^n) = \sum_{i=1}^n H(Z_i)$. -/
theorem shannonEntropyRVReal_pi_of_iIndepFun [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {n : ℕ} {Z_seq : Fin n → Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hZ : ∀ i : Fin n, AEMeasurable (Z_seq i) P)
    (hindep : ProbabilityTheory.iIndepFun Z_seq P) :
    shannonEntropyRVReal (fun ω i ↦ Z_seq i ω) P =
      ∑ i : Fin n, shannonEntropyRVReal (Z_seq i) P := by
  rw [shannonEntropyRVReal_pi_fin hZ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [condEntropyRVReal_eq_shannonEntropyRVReal_iff (hZ k)
    (AEMeasurable.of_eval fun j : Fin k.val ↦ hZ ⟨j.val, j.isLt.trans k.isLt⟩)]
  let S : Finset (Fin n) := {k}
  let T : Finset (Fin n) := Finset.univ.filter (· < k)
  have hST : Disjoint S T := Finset.disjoint_singleton_left.2 (by simp [T])
  have hind := hindep.indepFun_finset₀ S T hST hZ
  let φ : (S → Z) → Z := fun g ↦ g ⟨k, Finset.mem_singleton_self k⟩
  let ψ : (T → Z) → (Fin k.val → Z) := fun g j ↦
    g ⟨⟨j.val, j.isLt.trans k.isLt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩⟩
  have hφ : Measurable φ := measurable_pi_apply _
  have hψ : Measurable ψ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  exact hind.comp hφ hψ

/-- For an i.i.d. sample $Z^n \sim P_Z^{\otimes n}$, $H(Z^n) = n H(P_Z)$. -/
theorem shannonEntropyRVReal_iid_single_eq [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {n : ℕ} {Z_seq : Fin n → Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] {P_Z : Measure Z}
    (hZ_meas : ∀ i : Fin n, AEMeasurable (Z_seq i) P)
    (hZ : IsIIDSample Z_seq P P_Z) :
    shannonEntropyRVReal (fun ω i ↦ Z_seq i ω) P = (n : ℝ) * shannonEntropyReal P_Z := by
  rw [shannonEntropyRVReal_pi_of_iIndepFun hZ_meas hZ.1]
  have hterm : ∀ i : Fin n, shannonEntropyRVReal (Z_seq i) P = shannonEntropyReal P_Z := fun i ↦ by
    rw [shannonEntropyRVReal_def, hZ.2 i]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- For an i.i.d. paired sample $(X_i, Y_i)_{i=1}^n \sim P_{XY}^{\otimes n}$, the block task
entropy satisfies $H(Y^n) = n H(Y)$. -/
theorem shannonEntropyRVReal_iid_eq [MeasurableSpace X] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n : ℕ} {X_seq : Fin n → Ω → X} {Y_seq : Fin n → Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] {P_XY : Measure (X × Y)}
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hY : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hXY : IsIIDSample (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P P_XY) :
    shannonEntropyRVReal (fun ω i ↦ Y_seq i ω) P = (n : ℝ) * shannonEntropyReal P_XY.snd :=
  shannonEntropyRVReal_iid_single_eq hY (hXY.snd fun i ↦ (hX i).prodMk (hY i))

/-- For an i.i.d. paired sample $(X_i, Y_i)_{i=1}^n \sim P_{XY}^{\otimes n}$, the block conditional
entropy satisfies $H(Y^n \mid X^n) = n H(Y \mid X)$. -/
theorem condEntropyRVReal_iid_eq [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n : ℕ} {X_seq : Fin n → Ω → X} {Y_seq : Fin n → Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] {P_XY : Measure (X × Y)} [IsProbabilityMeasure P_XY]
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hY : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hXY : IsIIDSample (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P P_XY) :
    condEntropyRVReal (fun ω i ↦ Y_seq i ω) (fun ω i ↦ X_seq i ω) P =
      (n : ℝ) * condEntropyReal (P_XY.map Prod.swap) := by
  have hXY_meas : ∀ i : Fin n, AEMeasurable (fun ω ↦ (X_seq i ω, Y_seq i ω)) P :=
    fun i ↦ (hX i).prodMk (hY i)
  have hYX_meas : ∀ i : Fin n, AEMeasurable (fun ω ↦ (Y_seq i ω, X_seq i ω)) P :=
    fun i ↦ (hY i).prodMk (hX i)
  have hX_ae : AEMeasurable (fun ω i ↦ X_seq i ω) P := AEMeasurable.of_eval hX
  have hY_ae : AEMeasurable (fun ω i ↦ Y_seq i ω) P := AEMeasurable.of_eval hY
  have hYX_iid : IsIIDSample (fun i ω ↦ (Y_seq i ω, X_seq i ω)) P (P_XY.map Prod.swap) :=
    hXY.comp hXY_meas measurable_swap
  let e : (Fin n → Y × X) ≃ᵐ (Fin n → Y) × (Fin n → X) :=
    ⟨{ toFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
       invFun := fun p i ↦ (p.1 i, p.2 i)
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl },
     Measurable.of_discrete, Measurable.of_discrete⟩
  have hjoint_eq : shannonEntropyRVReal (fun ω ↦ (fun i ↦ Y_seq i ω, fun i ↦ X_seq i ω)) P =
      shannonEntropyRVReal (fun ω i ↦ (Y_seq i ω, X_seq i ω)) P :=
    shannonEntropyRVReal_comp_equiv e (AEMeasurable.of_eval hYX_meas)
  have hchain := shannonEntropyRVReal_prod_eq_right hY_ae hX_ae
  have hYX_ent := shannonEntropyRVReal_iid_single_eq hYX_meas hYX_iid
  have hX_ent := shannonEntropyRVReal_iid_single_eq hX (hXY.fst hXY_meas)
  have hsingle := shannonEntropyReal_eq_fst_add_condEntropyReal_swap P_XY
  have hswap_ent : shannonEntropyReal (P_XY.map Prod.swap) = shannonEntropyReal P_XY :=
    shannonEntropyReal_map_equiv MeasurableEquiv.prodComm P_XY
  rw [hjoint_eq, hYX_ent, hswap_ent, hsingle, hX_ent] at hchain
  linarith

/-- Selective-privacy task-information certificate (Theorem 1, information bound): for any standard
Borel learner $W$, i.i.d. pairs $(X_i, Y_i)_{i=1}^n \sim P_{XY}^{\otimes n}$, and selective privacy
$I(W; X^n) \le \epsilon_n$,
$I(W; Y^n) \le \min\{n H(Y), n H(Y \mid X) + \epsilon_n\}$. -/
theorem thm_main_info_le
    [MeasurableSpace W] [StandardBorelSpace W]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n : ℕ} {W_rv : Ω → W} {X_seq : Fin n → Ω → X} {Y_seq : Fin n → Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] {P_XY : Measure (X × Y)}
    [IsProbabilityMeasure P_XY] {ε_n : ℝ} (hW : AEMeasurable W_rv P)
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hY : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hXY : IsIIDSample (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P P_XY)
    (hpriv : IsSelectivelyPrivate W_rv (fun ω i ↦ X_seq i ω) P ε_n) :
    (mutualInfoRV W_rv (fun ω i ↦ Y_seq i ω) P).toReal ≤
      min ((n : ℝ) * shannonEntropyReal P_XY.snd)
        ((n : ℝ) * condEntropyReal (P_XY.map Prod.swap) + ε_n) := by
  have h := toReal_mutualInfoRV_block_le_residualInfoCertRV hW hX hY hpriv.toReal_le
  rwa [residualInfoCertRV_def, shannonEntropyRVReal_iid_eq hX hY hXY,
    condEntropyRVReal_iid_eq hX hY hXY] at h

/-- Selective-privacy generalization bound (Theorem 1): for any standard Borel learner $W$, i.i.d.
pairs $(X_i, Y_i)_{i=1}^n \sim P_{XY}^{\otimes n}$, selective privacy $I(W; X^n) \le \epsilon_n$,
and a measurable $\sigma^2$-sub-Gaussian loss $\ell$ on $Y$,
$|\mathbb{E}[\mathrm{gen}(W, Y^n)]| \le
\sqrt{2\sigma^2 \min\{H(Y), H(Y \mid X) + \epsilon_n / n\}}$. -/
theorem thm_main_gen_le
    [MeasurableSpace W] [StandardBorelSpace W]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n : ℕ} (hn : 0 < n) {W_rv : Ω → W} {X_seq : Fin n → Ω → X} {Y_seq : Fin n → Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] {P_XY : Measure (X × Y)}
    [IsProbabilityMeasure P_XY] {ℓ : W → Y → ℝ} {σSq : ℝ≥0} {ε_n : ℝ}
    (hW : AEMeasurable W_rv P)
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hY : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hXY : IsIIDSample (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P P_XY)
    (hpriv : IsSelectivelyPrivate W_rv (fun ω i ↦ X_seq i ω) P ε_n)
    (hℓ : ∀ y : Y, Measurable (fun w ↦ ℓ w y))
    (hsubG : IsSubgaussianLoss P_XY.snd ℓ σSq) :
    |∫ ω, genError P_XY.snd ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P| ≤
      Real.sqrt (2 * (σSq : ℝ) *
        min (shannonEntropyReal P_XY.snd)
          (condEntropyReal (P_XY.map Prod.swap) + ε_n / (n : ℝ))) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hY_iid : IsIIDSample Y_seq P P_XY.snd := hXY.snd fun i ↦ (hX i).prodMk (hY i)
  have hgen := abs_integral_genError_le_sqrt_mutualInfoRV hn hW hY hY_iid hℓ hsubG
  have hinfo := thm_main_info_le hW hX hY hXY hpriv
  refine hgen.trans ((Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hinfo (by positivity))).trans_eq ?_)
  have h1 : (n : ℝ)⁻¹ * ((n : ℝ) * shannonEntropyReal P_XY.snd) =
      shannonEntropyReal P_XY.snd := inv_mul_cancel_left₀ hn' _
  have h2 : (n : ℝ)⁻¹ * ((n : ℝ) * condEntropyReal (P_XY.map Prod.swap) + ε_n) =
      condEntropyReal (P_XY.map Prod.swap) + ε_n / (n : ℝ) := by field_simp
  congr 1
  rw [show (2 * (σSq : ℝ) / (n : ℝ)) *
        min ((n : ℝ) * shannonEntropyReal P_XY.snd)
          ((n : ℝ) * condEntropyReal (P_XY.map Prod.swap) + ε_n) =
      2 * (σSq : ℝ) * ((n : ℝ)⁻¹ *
        min ((n : ℝ) * shannonEntropyReal P_XY.snd)
          ((n : ℝ) * condEntropyReal (P_XY.map Prod.swap) + ε_n)) by ring,
    mul_min_of_nonneg _ _ (by positivity), h1, h2]

/-- Combined privacy and task-compression information bound: under selective privacy
$I(W; X^n) \le \epsilon_n$ and direct task compression $I(W; Y^n) \le \rho_n$,
$I(W; Y^n) \le \min\{\rho_n, \min\{n H(Y), n H(Y \mid X) + \epsilon_n\}\}$. -/
theorem thm_compression_info_le
    [MeasurableSpace W] [StandardBorelSpace W]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n : ℕ} {W_rv : Ω → W} {X_seq : Fin n → Ω → X} {Y_seq : Fin n → Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] {P_XY : Measure (X × Y)}
    [IsProbabilityMeasure P_XY] {ε_n ρ_n : ℝ} (hW : AEMeasurable W_rv P)
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hY : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hXY : IsIIDSample (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P P_XY)
    (hpriv : IsSelectivelyPrivate W_rv (fun ω i ↦ X_seq i ω) P ε_n)
    (htask : (mutualInfoRV W_rv (fun ω i ↦ Y_seq i ω) P).toReal ≤ ρ_n) :
    (mutualInfoRV W_rv (fun ω i ↦ Y_seq i ω) P).toReal ≤
      min ρ_n (min ((n : ℝ) * shannonEntropyReal P_XY.snd)
        ((n : ℝ) * condEntropyReal (P_XY.map Prod.swap) + ε_n)) :=
  le_min htask (thm_main_info_le hW hX hY hXY hpriv)

/-- Task-compression generalization refinement (Theorem 3): for any standard Borel learner $W$ under
selective privacy $I(W; X^n) \le \epsilon_n$ and direct task compression $I(W; Y^n) \le \rho_n$,
$|\mathbb{E}[\mathrm{gen}(W, Y^n)]| \le
\sqrt{\frac{2\sigma^2}{n} \min\{\rho_n, n H(Y), n H(Y \mid X) + \epsilon_n\}}$. -/
theorem thm_compression_gen_le
    [MeasurableSpace W] [StandardBorelSpace W]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n : ℕ} (hn : 0 < n) {W_rv : Ω → W} {X_seq : Fin n → Ω → X} {Y_seq : Fin n → Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] {P_XY : Measure (X × Y)}
    [IsProbabilityMeasure P_XY] {ℓ : W → Y → ℝ} {σSq : ℝ≥0} {ε_n ρ_n : ℝ}
    (hW : AEMeasurable W_rv P)
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hY : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hXY : IsIIDSample (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P P_XY)
    (hpriv : IsSelectivelyPrivate W_rv (fun ω i ↦ X_seq i ω) P ε_n)
    (htask : (mutualInfoRV W_rv (fun ω i ↦ Y_seq i ω) P).toReal ≤ ρ_n)
    (hℓ : ∀ y : Y, Measurable (fun w ↦ ℓ w y))
    (hsubG : IsSubgaussianLoss P_XY.snd ℓ σSq) :
    |∫ ω, genError P_XY.snd ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P| ≤
      Real.sqrt ((2 * (σSq : ℝ) / (n : ℝ)) *
        min ρ_n (min ((n : ℝ) * shannonEntropyReal P_XY.snd)
          ((n : ℝ) * condEntropyReal (P_XY.map Prod.swap) + ε_n))) := by
  have hY_iid : IsIIDSample Y_seq P P_XY.snd := hXY.snd fun i ↦ (hX i).prodMk (hY i)
  have hgen := abs_integral_genError_le_sqrt_mutualInfoRV hn hW hY hY_iid hℓ hsubG
  have hinfo := thm_compression_info_le hW hX hY hXY hpriv htask
  exact hgen.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hinfo (by positivity)))

/-- Coordinatewise information transfer: for any standard Borel learner $W$, if each pair
$(X_i, Y_i)$ has marginal law $P_{XY}$ and $I(W; X_i) \le \epsilon_i$, then
$I(W; Y_i) \le \min\{H(Y), H(Y \mid X) + \epsilon_i\}$. -/
theorem thm_individual_coord_info_le
    [MeasurableSpace W] [StandardBorelSpace W]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n : ℕ} {W_rv : Ω → W} {X_seq : Fin n → Ω → X} {Y_seq : Fin n → Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] {P_XY : Measure (X × Y)}
    {ε : Fin n → ℝ} (hW : AEMeasurable W_rv P)
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hY : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hXY_id : ∀ i : Fin n, P.map (fun ω ↦ (X_seq i ω, Y_seq i ω)) = P_XY)
    (hpriv : ∀ i : Fin n, (mutualInfoRV W_rv (X_seq i) P).toReal ≤ ε i) (i : Fin n) :
    (mutualInfoRV W_rv (Y_seq i) P).toReal ≤
      min (shannonEntropyReal P_XY.snd) (condEntropyReal (P_XY.map Prod.swap) + ε i) := by
  have h := toReal_mutualInfoRV_le_residualInfoCertRV hW (hX i) (hY i) (hpriv i)
  rwa [residualInfoCertRV_eq (hX i) (hY i), hXY_id i, residualInfoCert_def] at h

/-- Coordinatewise selective-privacy generalization bound (Theorem 4): for any standard Borel
learner $W$, if each record $(X_i, Y_i)$ has marginal law $P_{XY}$ and $I(W; X_i) \le \epsilon_i$
for every $i$, then
$|\mathbb{E}[\mathrm{gen}(W, Y^n)]| \le
\frac{1}{n} \sum_{i=1}^n \sqrt{2\sigma^2 \min\{H(Y), H(Y \mid X) + \epsilon_i\}}$. -/
theorem thm_individual_gen_le
    [MeasurableSpace W] [StandardBorelSpace W]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n : ℕ} (hn : 0 < n) {W_rv : Ω → W} {X_seq : Fin n → Ω → X} {Y_seq : Fin n → Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] {P_XY : Measure (X × Y)}
    [IsProbabilityMeasure P_XY] {ℓ : W → Y → ℝ} {σSq : ℝ≥0} {ε : Fin n → ℝ}
    (hW : AEMeasurable W_rv P)
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hY : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hXY_id : ∀ i : Fin n, P.map (fun ω ↦ (X_seq i ω, Y_seq i ω)) = P_XY)
    (hpriv : ∀ i : Fin n, (mutualInfoRV W_rv (X_seq i) P).toReal ≤ ε i)
    (hℓ : ∀ y : Y, Measurable (fun w ↦ ℓ w y))
    (hsubG : IsSubgaussianLoss P_XY.snd ℓ σSq) :
    |∫ ω, genError P_XY.snd ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P| ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        Real.sqrt (2 * (σSq : ℝ) *
          min (shannonEntropyReal P_XY.snd) (condEntropyReal (P_XY.map Prod.swap) + ε i)) := by
  have hY_id : ∀ i : Fin n, P.map (Y_seq i) = P_XY.snd := fun i ↦ by
    rw [← hXY_id i, Measure.snd,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable ((hX i).prodMk (hY i))]
    rfl
  refine (abs_integral_genError_le_sum_sqrt_mutualInfoRV hn hW hY hY_id hℓ hsubG).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  exact Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (thm_individual_coord_info_le hW hX hY hXY_id hpriv i)
      (by positivity))

private lemma sum_mutualInfoRV_le_block_ennreal
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] :
    ∀ {n : ℕ} {W_rv : Ω → W} {X_seq : Fin n → Ω → X} {P : Measure Ω} [IsProbabilityMeasure P],
      AEMeasurable W_rv P → (∀ i : Fin n, AEMeasurable (X_seq i) P) →
      ProbabilityTheory.iIndepFun X_seq P →
      ∑ i : Fin n, mutualInfoRV W_rv (X_seq i) P ≤
        mutualInfoRV W_rv (fun ω i ↦ X_seq i ω) P
  | 0, _, _, _, _, _, _, _ => by simp
  | m + 1, W_rv, X_seq, P, _, hW, hX, hindep => by
    rw [Fin.sum_univ_castSucc]
    have hhead_meas : ∀ j : Fin m, AEMeasurable (X_seq j.castSucc) P := fun j ↦ hX j.castSucc
    have hhead_indep : ProbabilityTheory.iIndepFun (fun j : Fin m ↦ X_seq j.castSucc) P :=
      hindep.precomp (Fin.castSucc_injective m)
    have ih := sum_mutualInfoRV_le_block_ennreal hW hhead_meas hhead_indep
    have hhead_ae : AEMeasurable (fun ω (j : Fin m) ↦ X_seq j.castSucc ω) P :=
      AEMeasurable.of_eval hhead_meas
    have hlast_ae : AEMeasurable (X_seq (Fin.last m)) P := hX (Fin.last m)
    have hsnoc_eq : mutualInfoRV W_rv (fun ω (k : Fin (m + 1)) ↦ X_seq k ω) P =
        mutualInfoRV W_rv (fun ω ↦ (fun j : Fin m ↦ X_seq j.castSucc ω, X_seq (Fin.last m) ω))
          P := by
      let f : (Fin (m + 1) → X) → (Fin m → X) × X :=
        fun g ↦ (fun j ↦ g j.castSucc, g (Fin.last m))
      let g : (Fin m → X) × X → (Fin (m + 1) → X) := fun p ↦ Fin.snoc p.1 p.2
      have hf : Measurable f :=
        (Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc).prodMk
          (measurable_pi_apply (Fin.last m))
      have hg : Measurable g := Measurable.of_eval fun k ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · simpa [g] using measurable_snd
        · simpa [g, Function.comp_def] using (measurable_pi_apply j).comp measurable_fst
      have hgf : ∀ ω, g (fun j ↦ X_seq j.castSucc ω, X_seq (Fin.last m) ω) =
          fun k ↦ X_seq k ω := fun ω ↦ by
        funext k; refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp [g]
      refine le_antisymm ?_ ?_
      · have h := mutualInfoRV_comp_le hW (hhead_ae.prodMk hlast_ae) measurable_id hg
        simpa [Function.comp_def, hgf] using h
      · exact mutualInfoRV_comp_le hW (AEMeasurable.of_eval hX) measurable_id hf
    have hind_last : (fun ω (j : Fin m) ↦ X_seq j.castSucc ω) ⟂ᵢ[P] X_seq (Fin.last m) := by
      let S : Finset (Fin (m + 1)) := Finset.univ.filter (· < Fin.last m)
      let T : Finset (Fin (m + 1)) := {Fin.last m}
      have hST : Disjoint S T := Finset.disjoint_singleton_right.2 (by simp [S])
      have hind := hindep.indepFun_finset₀ S T hST hX
      let φ : (S → X) → (Fin m → X) := fun f j ↦
        f ⟨j.castSucc, Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.castSucc_lt_last j⟩⟩
      let ψ : (T → X) → X := fun f ↦ f ⟨Fin.last m, Finset.mem_singleton_self _⟩
      have hφ : Measurable φ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
      have hψ : Measurable ψ := measurable_pi_apply _
      exact hind.comp hφ hψ
    have hcond_ge : mutualInfoRV W_rv (fun ω (j : Fin m) ↦ X_seq j.castSucc ω) P ≤
        condMutualInfoRV W_rv (fun ω (j : Fin m) ↦ X_seq j.castSucc ω) (X_seq (Fin.last m)) P := by
      rw [mutualInfoRV_comm hW hhead_ae, condMutualInfoRV_comm hW hhead_ae hlast_ae]
      exact mutualInfoRV_le_condMutualInfoRV_of_indepFun hhead_ae hW hlast_ae hind_last
    calc ∑ j : Fin m, mutualInfoRV W_rv (X_seq j.castSucc) P +
            mutualInfoRV W_rv (X_seq (Fin.last m)) P
        ≤ mutualInfoRV W_rv (fun ω (j : Fin m) ↦ X_seq j.castSucc ω) P +
            mutualInfoRV W_rv (X_seq (Fin.last m)) P := by gcongr
      _ ≤ condMutualInfoRV W_rv (fun ω (j : Fin m) ↦ X_seq j.castSucc ω) (X_seq (Fin.last m)) P +
            mutualInfoRV W_rv (X_seq (Fin.last m)) P := by gcongr
      _ = mutualInfoRV W_rv (fun ω (k : Fin (m + 1)) ↦ X_seq k ω) P := by
          rw [hsnoc_eq, mutualInfoRV_prod_right_eq_add hW hhead_ae hlast_ae, add_comm]

/-- Block-to-coordinate mutual-information superadditivity (`\eqref{eq:block-individual}`): for any
standard Borel learner $W$ and mutually independent finite-alphabet coordinates $X_1, \ldots, X_n$,
$\sum_{i=1}^n I(W; X_i) \le I(W; X^n)$. -/
theorem sum_toReal_mutualInfoRV_le_block
    [MeasurableSpace W] [StandardBorelSpace W]
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {n : ℕ} {W_rv : Ω → W} {X_seq : Fin n → Ω → X} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P)
    (hindep : ProbabilityTheory.iIndepFun X_seq P) :
    ∑ i : Fin n, (mutualInfoRV W_rv (X_seq i) P).toReal ≤
      (mutualInfoRV W_rv (fun ω i ↦ X_seq i ω) P).toReal := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hΩ : Nonempty Ω := by
      by_contra h
      rw [not_nonempty_iff] at h
      have h1 : P Set.univ = 1 := measure_univ
      rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
      exact zero_ne_one h1
    have : Nonempty W := ⟨W_rv (Classical.arbitrary Ω)⟩
    have : Nonempty X := ⟨X_seq ⟨0, hn⟩ (Classical.arbitrary Ω)⟩
    have : DiscreteMeasurableSpace X := ⟨fun s ↦ (Set.toFinite s).measurableSet⟩
    have hfin_each : ∀ i ∈ (Finset.univ : Finset (Fin n)), mutualInfoRV W_rv (X_seq i) P ≠ ∞ :=
      fun i _ ↦ mutualInfoRV_ne_top_of_finite_right hW (hX i)
    have hfin_block : mutualInfoRV W_rv (fun ω i ↦ X_seq i ω) P ≠ ∞ :=
      mutualInfoRV_ne_top_of_finite_right hW (AEMeasurable.of_eval hX)
    rw [← ENNReal.toReal_sum hfin_each]
    exact ENNReal.toReal_mono hfin_block (sum_mutualInfoRV_le_block_ennreal hW hX hindep)

end SelectivePrivacy

end Papers.arxiv_2610_15847

end
