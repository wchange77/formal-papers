module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waqar Ahmad, Evan Murphy, Vladimir A.
   Krylov, "Similarity-based Outlier Detection for Noisy Object Re-Identification Using Beta
   Mixtures", arXiv:2509.08926 (v1), https://arxiv.org/abs/2509.08926v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Beta.Reflection
public import TauCeti.Probability.Distributions.Mixture.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Section III: Cosine Similarity, Beta Mixtures, and EM Outlier Detection

Formalization of Section III (`\label{sec:OD}`, lines 127–263) of Ahmad, Murphy, and Krylov
(`arXiv:2509.08926v1`) under standard Lean axioms: cosine similarity and `[0, 1]` bounds,
two-component Beta mixtures (`betaMixturePDF`, `twoBetaMixture`, `twoBetaMixtureMeasure`,
`twoWeightSimplex` bridge to `TauCeti.Probability.finiteMixtureMeasure`, and initialized means
`integral_id_betaMeasure_one_five` / `integral_id_betaMeasure_five_one`), EM E/M-step
(`posteriorProb0`/`1`, `betaLogLikelihood`, digamma MLE stationarity, method-of-moments
inversion, `assignedComponent`, `updatedMixtureWeight`), and Algorithm 1 (`selectiveShapeUpdate`,
`emWeightStep`, `outlierTrimCount`, `topTailFiltered`/`bottomTailFiltered`).

## Source correspondence
- `IEEE_Transaction.tex`: `\label{sec:OD}` (lines 127–263).

## Formalization Notes
None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2509_08926

/-! ### Cosine similarity on feature embeddings -/

section CosineSimilarity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cosine similarity $\mathrm{sim}(x, y) = \langle x, y \rangle / (\|x\|\,\|y\|)$. -/
noncomputable def cosineSimilarity (x y : E) : ℝ := ⟪x, y⟫ / (‖x‖ * ‖y‖)
theorem cosineSimilarity_def (x y : E) :
    cosineSimilarity x y = ⟪x, y⟫ / (‖x‖ * ‖y‖) := by rfl
@[simp, grind =] theorem cosineSimilarity_zero_left (y : E) :
    cosineSimilarity (0 : E) y = 0 := by simp [cosineSimilarity_def]
@[simp, grind =] theorem cosineSimilarity_zero_right (x : E) :
    cosineSimilarity x (0 : E) = 0 := by simp [cosineSimilarity_def]
theorem cosineSimilarity_comm (x y : E) : cosineSimilarity x y = cosineSimilarity y x := by
  rw [cosineSimilarity_def, cosineSimilarity_def, real_inner_comm, mul_comm ‖x‖ ‖y‖]
theorem cosineSimilarity_self {x : E} (hx : x ≠ 0) : cosineSimilarity x x = 1 := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [cosineSimilarity_def, real_inner_self_eq_norm_mul_norm, div_self (mul_ne_zero hn hn)]
theorem cosineSimilarity_eq_cos_angle (x y : E) :
    cosineSimilarity x y = Real.cos (InnerProductGeometry.angle x y) := by
  rw [cosineSimilarity_def, InnerProductGeometry.cos_angle]

/-- Two nonzero vectors have cosine similarity `1` iff one is a positive scalar multiple of the
other. -/
theorem cosineSimilarity_eq_one_iff {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    cosineSimilarity x y = 1 ↔ ∃ r : ℝ, 0 < r ∧ x = r • y := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [cosineSimilarity_def, div_eq_one_iff_eq (mul_pos hnx hny).ne', inner_eq_norm_mul_iff_real]
  refine ⟨fun h ↦ ⟨‖x‖ / ‖y‖, div_pos hnx hny, ?_⟩, fun ⟨r, hr, hxy⟩ ↦ ?_⟩
  · calc x = ‖y‖⁻¹ • (‖y‖ • x) := by rw [← mul_smul, inv_mul_cancel₀ hny.ne', one_smul]
      _ = (‖x‖ / ‖y‖) • y := by rw [h, ← mul_smul, inv_mul_eq_div]
  · rw [hxy, norm_smul, Real.norm_of_nonneg hr.le, smul_smul, mul_comm]

theorem cosineSimilarity_smul_pos {x y : E} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    cosineSimilarity (a • x) (b • y) = cosineSimilarity x y := by
  rw [cosineSimilarity_def, cosineSimilarity_def, inner_smul_left, inner_smul_right, norm_smul,
    norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le, conj_trivial]
  rw [show a * (b * ⟪x, y⟫) / (a * ‖x‖ * (b * ‖y‖)) =
    (a * b) * ⟪x, y⟫ / ((a * b) * (‖x‖ * ‖y‖)) by ring,
    mul_div_mul_left _ _ (mul_ne_zero ha.ne' hb.ne')]

theorem abs_cosineSimilarity_le_one (x y : E) : |cosineSimilarity x y| ≤ 1 := by
  by_cases hx : x = 0; · subst hx; simp
  by_cases hy : y = 0; · subst hy; simp
  have hpos : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
  rw [cosineSimilarity_def, abs_div, abs_of_pos hpos, div_le_one hpos]
  exact abs_real_inner_le_norm x y
theorem cosineSimilarity_mem_Icc (x y : E) : cosineSimilarity x y ∈ Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_cosineSimilarity_le_one x y)
theorem cosineSimilarity_mem_Icc_zero_one {x y : E} (hxy : 0 ≤ ⟪x, y⟫) :
    cosineSimilarity x y ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hxy (mul_nonneg (norm_nonneg x) (norm_nonneg y)), (cosineSimilarity_mem_Icc x y).2⟩

/-- Non-negative Euclidean feature vectors have cosine similarity in $[0, 1]$. -/
theorem cosineSimilarity_mem_Icc_of_nonneg {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) : cosineSimilarity x y ∈ Icc (0 : ℝ) 1 :=
  cosineSimilarity_mem_Icc_zero_one (by
    rw [PiLp.inner_apply]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy i) (hx i))

end CosineSimilarity

/-! ### Beta density and two-component Beta mixtures -/

section BetaMixture

theorem betaPDFReal_eq_gamma_div_gamma {α β x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    betaPDFReal α β x =
      (Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma β)) * x ^ (α - 1) * (1 - x) ^ (β - 1) := by
  rw [betaPDFReal, ite_eq_left_iff.mpr fun h ↦ (h ⟨hx.1, hx.2⟩).elim,
    ProbabilityTheory.beta, one_div_div]
theorem integral_betaPDFReal_eq_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x : ℝ, betaPDFReal α β x = 1 := by
  have h1 := TauCeti.Probability.integral_betaMeasure_eq hα hβ (fun _ : ℝ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at h1
  have := isProbabilityMeasureBeta hα hβ; simp [← h1]
theorem integral_Icc_betaPDFReal_eq_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x in Icc (0 : ℝ) 1, betaPDFReal α β x = 1 := by
  rw [← integral_indicator measurableSet_Icc, show (Icc (0 : ℝ) 1).indicator (betaPDFReal α β) =
    betaPDFReal α β from by
    ext x; by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, betaPDFReal,
        ite_eq_right_iff.mpr fun h ↦ (hx ⟨h.1.le, h.2.le⟩).elim]]
  exact integral_betaPDFReal_eq_one hα hβ
theorem betaPDFReal_one_five {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    betaPDFReal 1 5 x = 5 * (1 - x) ^ 4 := by
  rw [betaPDFReal_eq_gamma_div_gamma hx, show (1 : ℝ) - 1 = 0 by ring,
    show (5 : ℝ) - 1 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_zero, mul_one, Real.rpow_natCast,
    show (1 : ℝ) + 5 = (5 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 5,
    show (5 : ℝ) = (4 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 4, Real.Gamma_one]
  norm_num [Nat.factorial]
theorem betaPDFReal_five_one {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    betaPDFReal 5 1 x = 5 * x ^ 4 := by
  have h := TauCeti.Probability.betaPDFReal_one_sub 1 5 x
  rw [betaPDFReal_one_five ⟨by linarith [hx.2], by linarith [hx.1]⟩] at h
  simpa [sub_sub_cancel] using h.symm
theorem integral_id_betaMeasure_one_five : ∫ x, x ∂betaMeasure 1 5 = 1 / 6 := by
  rw [TauCeti.Probability.integral_id_betaMeasure (by norm_num) (by norm_num)]; norm_num
theorem integral_id_betaMeasure_five_one : ∫ x, x ∂betaMeasure 5 1 = 5 / 6 := by
  rw [TauCeti.Probability.integral_id_betaMeasure (by norm_num) (by norm_num)]; norm_num

/-- Two-component Beta mixture density $\omega_0 f(x;\alpha_0,\beta_0) +
\omega_1 f(x;\alpha_1,\beta_1)$. -/
noncomputable def betaMixturePDF (ω₀ α₀ β₀ ω₁ α₁ β₁ x : ℝ) : ℝ :=
  ω₀ * betaPDFReal α₀ β₀ x + ω₁ * betaPDFReal α₁ β₁ x
theorem betaMixturePDF_def (ω₀ α₀ β₀ ω₁ α₁ β₁ x : ℝ) :
    betaMixturePDF ω₀ α₀ β₀ ω₁ α₁ β₁ x =
      ω₀ * betaPDFReal α₀ β₀ x + ω₁ * betaPDFReal α₁ β₁ x := by rfl

/-- Normalized two-component Beta mixture density $\pi f(x; a_1, b_1) +
(1 - \pi) f(x; a_2, b_2)$. -/
noncomputable def twoBetaMixture (π a₁ b₁ a₂ b₂ x : ℝ) : ℝ :=
  betaMixturePDF π a₁ b₁ (1 - π) a₂ b₂ x
theorem twoBetaMixture_def (π a₁ b₁ a₂ b₂ x : ℝ) :
    twoBetaMixture π a₁ b₁ a₂ b₂ x = betaMixturePDF π a₁ b₁ (1 - π) a₂ b₂ x := by rfl
@[simp, grind =] theorem twoBetaMixture_apply (π a₁ b₁ a₂ b₂ x : ℝ) :
    twoBetaMixture π a₁ b₁ a₂ b₂ x =
      π * betaPDFReal a₁ b₁ x + (1 - π) * betaPDFReal a₂ b₂ x := by rfl

/-- Two-component Beta mixture measure
$\pi\,\mathrm{Beta}(a_1, b_1) + (1 - \pi)\,\mathrm{Beta}(a_2, b_2)$ on $\mathbb{R}$. -/
noncomputable def twoBetaMixtureMeasure (π a₁ b₁ a₂ b₂ : ℝ) : Measure ℝ :=
  ENNReal.ofReal π • betaMeasure a₁ b₁ + ENNReal.ofReal (1 - π) • betaMeasure a₂ b₂
theorem twoBetaMixtureMeasure_def (π a₁ b₁ a₂ b₂ : ℝ) :
    twoBetaMixtureMeasure π a₁ b₁ a₂ b₂ =
      ENNReal.ofReal π • betaMeasure a₁ b₁ + ENNReal.ofReal (1 - π) • betaMeasure a₂ b₂ := by rfl

/-- Two-point probability simplex weight `(π, 1 - π)` on `Fin 2` for `π ∈ [0, 1]`. -/
noncomputable def twoWeightSimplex {π : ℝ} (hπ : π ∈ Icc (0 : ℝ) 1) :
    Convexity.StdSimplex NNReal (Fin 2) :=
  Convexity.StdSimplex.duple (R := NNReal) (0 : Fin 2) 1
    (zero_le (a := NNReal.mk π (mem_Icc.mp hπ).1))
    (zero_le (a := NNReal.mk (1 - π) (sub_nonneg.mpr (mem_Icc.mp hπ).2)))
    (by ext; simp)
theorem twoWeightSimplex_def {π : ℝ} (hπ : π ∈ Icc (0 : ℝ) 1) :
    twoWeightSimplex hπ = Convexity.StdSimplex.duple (R := NNReal) (0 : Fin 2) 1
      (zero_le (a := NNReal.mk π (mem_Icc.mp hπ).1))
      (zero_le (a := NNReal.mk (1 - π) (sub_nonneg.mpr (mem_Icc.mp hπ).2)))
      (by ext; simp) := by rfl
@[simp, grind =] theorem twoWeightSimplex_weights_zero {π : ℝ} (hπ : π ∈ Icc (0 : ℝ) 1) :
    (twoWeightSimplex hπ).weights 0 = NNReal.mk π hπ.1 := by rw [twoWeightSimplex_def]; simp
@[simp, grind =] theorem twoWeightSimplex_weights_one {π : ℝ} (hπ : π ∈ Icc (0 : ℝ) 1) :
    (twoWeightSimplex hπ).weights 1 = NNReal.mk (1 - π) (sub_nonneg.mpr hπ.2) := by
  rw [twoWeightSimplex_def]; simp

/-- `twoBetaMixtureMeasure` agrees with `TauCeti.Probability.finiteMixtureMeasure`. -/
theorem twoBetaMixtureMeasure_eq_finiteMixtureMeasure {π : ℝ} (hπ : π ∈ Icc (0 : ℝ) 1)
    (a₁ b₁ a₂ b₂ : ℝ) :
    twoBetaMixtureMeasure π a₁ b₁ a₂ b₂ =
      TauCeti.Probability.finiteMixtureMeasure (twoWeightSimplex hπ)
        ![betaMeasure a₁ b₁, betaMeasure a₂ b₂] := by
  rw [twoBetaMixtureMeasure_def, TauCeti.Probability.finiteMixtureMeasure_def, Fin.sum_univ_two,
    twoWeightSimplex_weights_zero, twoWeightSimplex_weights_one,
    ENNReal.ofReal_eq_coe_nnreal hπ.1, ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hπ.2)]; rfl

theorem betaMixturePDF_comm (ω₀ α₀ β₀ ω₁ α₁ β₁ x : ℝ) :
    betaMixturePDF ω₀ α₀ β₀ ω₁ α₁ β₁ x = betaMixturePDF ω₁ α₁ β₁ ω₀ α₀ β₀ x := add_comm _ _
theorem twoBetaMixture_swap (π a₁ b₁ a₂ b₂ x : ℝ) :
    twoBetaMixture (1 - π) a₂ b₂ a₁ b₁ x = twoBetaMixture π a₁ b₁ a₂ b₂ x := by
  simp only [twoBetaMixture_apply, sub_sub_cancel, add_comm]
theorem twoBetaMixtureMeasure_swap (π a₁ b₁ a₂ b₂ : ℝ) :
    twoBetaMixtureMeasure (1 - π) a₂ b₂ a₁ b₁ = twoBetaMixtureMeasure π a₁ b₁ a₂ b₂ := by
  simp only [twoBetaMixtureMeasure_def, sub_sub_cancel, add_comm]
@[simp, grind =] theorem betaMixturePDF_one_sub (ω₀ α₀ β₀ ω₁ α₁ β₁ x : ℝ) :
    betaMixturePDF ω₀ α₀ β₀ ω₁ α₁ β₁ (1 - x) = betaMixturePDF ω₀ β₀ α₀ ω₁ β₁ α₁ x := by
  simp [betaMixturePDF_def, TauCeti.Probability.betaPDFReal_one_sub]
theorem twoBetaMixture_one_sub (π a₁ b₁ a₂ b₂ x : ℝ) :
    twoBetaMixture π a₁ b₁ a₂ b₂ (1 - x) = twoBetaMixture π b₁ a₁ b₂ a₂ x := by
  simp [twoBetaMixture_apply, TauCeti.Probability.betaPDFReal_one_sub]
theorem twoBetaMixtureMeasure_map_one_sub (π a₁ b₁ a₂ b₂ : ℝ) :
    (twoBetaMixtureMeasure π a₁ b₁ a₂ b₂).map (fun x ↦ 1 - x) =
      twoBetaMixtureMeasure π b₁ a₁ b₂ a₂ := by
  have hm : Measurable (fun x : ℝ ↦ 1 - x) := measurable_const.sub measurable_id
  rw [twoBetaMixtureMeasure_def, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable, TauCeti.Probability.betaMeasure_map_one_sub,
    TauCeti.Probability.betaMeasure_map_one_sub, twoBetaMixtureMeasure_def]
@[simp, grind =] theorem twoBetaMixtureMeasure_zero_weight (a₁ b₁ a₂ b₂ : ℝ) :
    twoBetaMixtureMeasure 0 a₁ b₁ a₂ b₂ = betaMeasure a₂ b₂ := by simp [twoBetaMixtureMeasure_def]
@[simp, grind =] theorem twoBetaMixtureMeasure_one_weight (a₁ b₁ a₂ b₂ : ℝ) :
    twoBetaMixtureMeasure 1 a₁ b₁ a₂ b₂ = betaMeasure a₁ b₁ := by simp [twoBetaMixtureMeasure_def]

theorem betaMixturePDF_nonneg {ω₀ α₀ β₀ ω₁ α₁ β₁ : ℝ}
    (hω₀ : 0 ≤ ω₀) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hω₁ : 0 ≤ ω₁) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (x : ℝ) :
    0 ≤ betaMixturePDF ω₀ α₀ β₀ ω₁ α₁ β₁ x :=
  add_nonneg (mul_nonneg hω₀ (TauCeti.Probability.betaPDFReal_nonneg hα₀ hβ₀ x))
    (mul_nonneg hω₁ (TauCeti.Probability.betaPDFReal_nonneg hα₁ hβ₁ x))
theorem betaMixturePDF_pos {ω₀ α₀ β₀ ω₁ α₁ β₁ x : ℝ}
    (hω₀ : 0 ≤ ω₀) (hω₁ : 0 ≤ ω₁) (hω : 0 < ω₀ + ω₁)
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < betaMixturePDF ω₀ α₀ β₀ ω₁ α₁ β₁ x := by
  have hf0 := betaPDFReal_pos hx.1 hx.2 hα₀ hβ₀; have hf1 := betaPDFReal_pos hx.1 hx.2 hα₁ hβ₁
  rcases lt_or_eq_of_le hω₀ with h0 | rfl
  · exact add_pos_of_pos_of_nonneg (mul_pos h0 hf0) (mul_nonneg hω₁ hf1.le)
  · exact add_pos_of_nonneg_of_pos (by simp) (mul_pos (by linarith) hf1)
theorem twoBetaMixture_pos {π a₁ b₁ a₂ b₂ x : ℝ} (hπ : π ∈ Ioo (0 : ℝ) 1)
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < twoBetaMixture π a₁ b₁ a₂ b₂ x :=
  betaMixturePDF_pos hπ.1.le (sub_nonneg.mpr hπ.2.le) (by linarith) ha₁ hb₁ ha₂ hb₂ hx

/-- For $\pi \in [0, 1]$ and positive shapes, `twoBetaMixtureMeasure` has density
`twoBetaMixture` against Lebesgue measure. -/
theorem twoBetaMixtureMeasure_eq_withDensity {π a₁ b₁ a₂ b₂ : ℝ} (hπ : π ∈ Icc (0 : ℝ) 1)
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    twoBetaMixtureMeasure π a₁ b₁ a₂ b₂ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (twoBetaMixture π a₁ b₁ a₂ b₂ x)) := by
  have hm : ∀ a b, Measurable (fun x ↦ ENNReal.ofReal (betaPDFReal a b x)) := fun a b ↦
    ENNReal.measurable_ofReal.comp (measurable_betaPDFReal a b)
  have hsm₁ : Measurable (fun x ↦ ENNReal.ofReal (π * betaPDFReal a₁ b₁ x)) :=
    ENNReal.measurable_ofReal.comp ((measurable_betaPDFReal a₁ b₁).const_mul π)
  rw [twoBetaMixtureMeasure_def, TauCeti.Probability.betaMeasure_eq_withDensity_ofReal a₁ b₁,
    TauCeti.Probability.betaMeasure_eq_withDensity_ofReal a₂ b₂, ← withDensity_smul _ (hm a₁ b₁),
    ← withDensity_smul _ (hm a₂ b₂),
    show ENNReal.ofReal π • (fun x ↦ ENNReal.ofReal (betaPDFReal a₁ b₁ x)) =
      fun x ↦ ENNReal.ofReal (π * betaPDFReal a₁ b₁ x) by ext x; simp [ENNReal.ofReal_mul hπ.1],
    show ENNReal.ofReal (1 - π) • (fun x ↦ ENNReal.ofReal (betaPDFReal a₂ b₂ x)) =
      fun x ↦ ENNReal.ofReal ((1 - π) * betaPDFReal a₂ b₂ x) by
        ext x; simp [ENNReal.ofReal_mul (sub_nonneg.mpr hπ.2)], ← withDensity_add_left hsm₁]
  congr 1; ext x
  rw [Pi.add_apply, twoBetaMixture_apply, ← ENNReal.ofReal_add
    (mul_nonneg hπ.1 (TauCeti.Probability.betaPDFReal_nonneg ha₁ hb₁ x))
    (mul_nonneg (sub_nonneg.mpr hπ.2) (TauCeti.Probability.betaPDFReal_nonneg ha₂ hb₂ x))]
theorem integral_betaMixturePDF {ω₀ α₀ β₀ ω₁ α₁ β₁ : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) :
    ∫ x : ℝ, betaMixturePDF ω₀ α₀ β₀ ω₁ α₁ β₁ x = ω₀ + ω₁ := by
  have hi : ∀ {a b}, 0 < a → 0 < b → Integrable (betaPDFReal a b) volume := fun {a b} ha hb ↦ by
    have := isProbabilityMeasureBeta ha hb
    simpa using (TauCeti.Probability.integrable_betaMeasure_iff ha hb
      (g := fun _ : ℝ ↦ (1 : ℝ))).mp (integrable_const 1)
  simp only [betaMixturePDF_def]
  rw [integral_add ((hi hα₀ hβ₀).const_mul ω₀) ((hi hα₁ hβ₁).const_mul ω₁), integral_const_mul,
    integral_const_mul, integral_betaPDFReal_eq_one hα₀ hβ₀,
    integral_betaPDFReal_eq_one hα₁ hβ₁, mul_one, mul_one]
theorem integral_twoBetaMixture_eq_one {π a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    ∫ x : ℝ, twoBetaMixture π a₁ b₁ a₂ b₂ x = 1 := by
  simp_rw [twoBetaMixture_def]; rw [integral_betaMixturePDF ha₁ hb₁ ha₂ hb₂, add_sub_cancel]
theorem isProbabilityMeasure_twoBetaMixtureMeasure {π a₁ b₁ a₂ b₂ : ℝ}
    (hπ : π ∈ Icc (0 : ℝ) 1) (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    IsProbabilityMeasure (twoBetaMixtureMeasure π a₁ b₁ a₂ b₂) := by
  have := isProbabilityMeasureBeta ha₁ hb₁; have := isProbabilityMeasureBeta ha₂ hb₂
  refine ⟨?_⟩
  simp only [twoBetaMixtureMeasure_def, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hπ.1 (sub_nonneg.mpr hπ.2), add_sub_cancel, ENNReal.ofReal_one]
theorem integral_twoBetaMixtureMeasure {π a₁ b₁ a₂ b₂ : ℝ} (hπ : π ∈ Icc (0 : ℝ) 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : Integrable f (twoBetaMixtureMeasure π a₁ b₁ a₂ b₂)) :
    ∫ x, f x ∂twoBetaMixtureMeasure π a₁ b₁ a₂ b₂ =
      π • ∫ x, f x ∂betaMeasure a₁ b₁ + (1 - π) • ∫ x, f x ∂betaMeasure a₂ b₂ := by
  rw [twoBetaMixtureMeasure_eq_finiteMixtureMeasure hπ] at hf ⊢
  rw [TauCeti.Probability.integral_finiteMixtureMeasure hf, Fin.sum_univ_two]
  simp [twoWeightSimplex_weights_zero, twoWeightSimplex_weights_one]
theorem cdf_twoBetaMixtureMeasure {π a₁ b₁ a₂ b₂ : ℝ} (hπ : π ∈ Icc (0 : ℝ) 1)
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) (x : ℝ) :
    cdf (twoBetaMixtureMeasure π a₁ b₁ a₂ b₂) x =
      π * cdf (betaMeasure a₁ b₁) x + (1 - π) * cdf (betaMeasure a₂ b₂) x := by
  rw [twoBetaMixtureMeasure_eq_finiteMixtureMeasure hπ,
    TauCeti.Probability.finiteMixtureMeasure_eq_bind, Measure.cdf_bind _ _
      Measurable.of_discrete.aemeasurable (Filter.Eventually.of_forall fun i ↦ by
        fin_cases i <;> [exact isProbabilityMeasureBeta ha₁ hb₁;
          exact isProbabilityMeasureBeta ha₂ hb₂]),
    TauCeti.Probability.integral_categoricalMeasure, Fin.sum_univ_two]
  simp [twoWeightSimplex_weights_zero, twoWeightSimplex_weights_one]

end BetaMixture

/-! ### EM E-step, M-step log-likelihood, and method of moments -/

section EMAlgorithm

/-- E-step posterior probability $\gamma_0(x)$ for component $0$. -/
noncomputable def posteriorProb0 (ω₀ α₀ β₀ ω₁ α₁ β₁ x : ℝ) : ℝ :=
  (ω₀ * betaPDFReal α₀ β₀ x) / betaMixturePDF ω₀ α₀ β₀ ω₁ α₁ β₁ x
theorem posteriorProb0_def (ω₀ α₀ β₀ ω₁ α₁ β₁ x : ℝ) :
    posteriorProb0 ω₀ α₀ β₀ ω₁ α₁ β₁ x =
      (ω₀ * betaPDFReal α₀ β₀ x) / betaMixturePDF ω₀ α₀ β₀ ω₁ α₁ β₁ x := by rfl
/-- E-step posterior probability $\gamma_1(x)$ for component $1$. -/
noncomputable def posteriorProb1 (ω₀ α₀ β₀ ω₁ α₁ β₁ x : ℝ) : ℝ :=
  (ω₁ * betaPDFReal α₁ β₁ x) / betaMixturePDF ω₀ α₀ β₀ ω₁ α₁ β₁ x
theorem posteriorProb1_def (ω₀ α₀ β₀ ω₁ α₁ β₁ x : ℝ) :
    posteriorProb1 ω₀ α₀ β₀ ω₁ α₁ β₁ x =
      (ω₁ * betaPDFReal α₁ β₁ x) / betaMixturePDF ω₀ α₀ β₀ ω₁ α₁ β₁ x := by rfl
theorem posteriorProb0_add_posteriorProb1 {ω₀ α₀ β₀ ω₁ α₁ β₁ x : ℝ}
    (h : betaMixturePDF ω₀ α₀ β₀ ω₁ α₁ β₁ x ≠ 0) :
    posteriorProb0 ω₀ α₀ β₀ ω₁ α₁ β₁ x + posteriorProb1 ω₀ α₀ β₀ ω₁ α₁ β₁ x = 1 := by
  rw [posteriorProb0_def, posteriorProb1_def, ← add_div]; exact div_self h
theorem posteriorProb1_eq_one_sub {ω₀ α₀ β₀ ω₁ α₁ β₁ x : ℝ}
    (h : betaMixturePDF ω₀ α₀ β₀ ω₁ α₁ β₁ x ≠ 0) :
    posteriorProb1 ω₀ α₀ β₀ ω₁ α₁ β₁ x = 1 - posteriorProb0 ω₀ α₀ β₀ ω₁ α₁ β₁ x := by
  linarith [posteriorProb0_add_posteriorProb1 h]
theorem posteriorProb0_mem_Ioo {ω₀ α₀ β₀ ω₁ α₁ β₁ x : ℝ} (hω₀ : 0 < ω₀) (hω₁ : 0 < ω₁)
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hx : x ∈ Ioo (0 : ℝ) 1) :
    posteriorProb0 ω₀ α₀ β₀ ω₁ α₁ β₁ x ∈ Ioo (0 : ℝ) 1 := by
  have hf0 := mul_pos hω₀ (betaPDFReal_pos hx.1 hx.2 hα₀ hβ₀)
  have hf1 := mul_pos hω₁ (betaPDFReal_pos hx.1 hx.2 hα₁ hβ₁)
  have hden : 0 < betaMixturePDF ω₀ α₀ β₀ ω₁ α₁ β₁ x := add_pos hf0 hf1
  exact ⟨div_pos hf0 hden, (div_lt_one hden).mpr (by rw [betaMixturePDF_def]; linarith)⟩
theorem posteriorProb1_mem_Ioo {ω₀ α₀ β₀ ω₁ α₁ β₁ x : ℝ} (hω₀ : 0 < ω₀) (hω₁ : 0 < ω₁)
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hx : x ∈ Ioo (0 : ℝ) 1) :
    posteriorProb1 ω₀ α₀ β₀ ω₁ α₁ β₁ x ∈ Ioo (0 : ℝ) 1 := by
  have h0 := posteriorProb0_mem_Ioo hω₀ hω₁ hα₀ hβ₀ hα₁ hβ₁ hx
  have hden := betaMixturePDF_pos hω₀.le hω₁.le (add_pos hω₀ hω₁) hα₀ hβ₀ hα₁ hβ₁ hx
  rw [posteriorProb1_eq_one_sub hden.ne']; exact ⟨by linarith [h0.2], by linarith [h0.1]⟩
theorem one_half_le_posteriorProb0_iff {ω₀ α₀ β₀ ω₁ α₁ β₁ x : ℝ}
    (hden : 0 < betaMixturePDF ω₀ α₀ β₀ ω₁ α₁ β₁ x) :
    (1 / 2 : ℝ) ≤ posteriorProb0 ω₀ α₀ β₀ ω₁ α₁ β₁ x ↔
      ω₁ * betaPDFReal α₁ β₁ x ≤ ω₀ * betaPDFReal α₀ β₀ x := by
  rw [posteriorProb0_def, le_div_iff₀ hden, betaMixturePDF_def]
  constructor <;> intro h <;> linarith
theorem one_half_le_posteriorProb1_iff {ω₀ α₀ β₀ ω₁ α₁ β₁ x : ℝ}
    (hden : 0 < betaMixturePDF ω₀ α₀ β₀ ω₁ α₁ β₁ x) :
    (1 / 2 : ℝ) ≤ posteriorProb1 ω₀ α₀ β₀ ω₁ α₁ β₁ x ↔
      ω₀ * betaPDFReal α₀ β₀ x ≤ ω₁ * betaPDFReal α₁ β₁ x := by
  rw [posteriorProb1_def, le_div_iff₀ hden, betaMixturePDF_def]
  constructor <;> intro h <;> linarith

/-- Sample Beta log-likelihood $l(\alpha, \beta) = \sum_{i \in S} \log f(x_i; \alpha, \beta)$. -/
noncomputable def betaLogLikelihood {ι : Type*} (S : Finset ι) (x : ι → ℝ) (α β : ℝ) : ℝ :=
  ∑ i ∈ S, Real.log (betaPDFReal α β (x i))
theorem betaLogLikelihood_def {ι : Type*} (S : Finset ι) (x : ι → ℝ) (α β : ℝ) :
    betaLogLikelihood S x α β = ∑ i ∈ S, Real.log (betaPDFReal α β (x i)) := by rfl

/-- Closed-form expansion of `betaLogLikelihood` on samples in $(0, 1)$ for positive shapes. -/
theorem betaLogLikelihood_eq {ι : Type*} (S : Finset ι) {x : ι → ℝ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hx : ∀ i ∈ S, x i ∈ Ioo (0 : ℝ) 1) :
    betaLogLikelihood S x α β =
      (S.card : ℝ) * (Real.log (Real.Gamma (α + β)) -
          Real.log (Real.Gamma α) - Real.log (Real.Gamma β)) +
        (α - 1) * (∑ i ∈ S, Real.log (x i)) + (β - 1) * (∑ i ∈ S, Real.log (1 - x i)) := by
  have hg₁ := Real.Gamma_pos_of_pos (add_pos hα hβ)
  have hg₂ := Real.Gamma_pos_of_pos hα; have hg₃ := Real.Gamma_pos_of_pos hβ
  have hterm : ∀ i ∈ S, Real.log (betaPDFReal α β (x i)) =
      (Real.log (Real.Gamma (α + β)) - Real.log (Real.Gamma α) - Real.log (Real.Gamma β)) +
        ((α - 1) * Real.log (x i) + (β - 1) * Real.log (1 - x i)) := fun i hi ↦ by
    have hxi := hx i hi; have hx₁ := hxi.1; have hx₂ : 0 < 1 - x i := sub_pos.mpr hxi.2
    rw [betaPDFReal_eq_gamma_div_gamma hxi, Real.log_mul (mul_pos (div_pos hg₁
        (mul_pos hg₂ hg₃)) (Real.rpow_pos_of_pos hx₁ _)).ne' (Real.rpow_pos_of_pos hx₂ _).ne',
      Real.log_mul (div_pos hg₁ (mul_pos hg₂ hg₃)).ne' (Real.rpow_pos_of_pos hx₁ _).ne',
      Real.log_div hg₁.ne' (mul_pos hg₂ hg₃).ne', Real.log_mul hg₂.ne' hg₃.ne',
      Real.log_rpow hx₁, Real.log_rpow hx₂]; ring
  rw [betaLogLikelihood_def, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

private lemma pos_ne_neg_nat {r : ℝ} (hr : 0 < r) (m : ℕ) : r ≠ -(m : ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Partial derivative of `betaLogLikelihood` with respect to $\alpha$ via `Real.digamma`. -/
theorem hasDerivAt_betaLogLikelihood_left {ι : Type*} (S : Finset ι) {x : ι → ℝ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hx : ∀ i ∈ S, x i ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun a ↦ betaLogLikelihood S x a β)
      ((S.card : ℝ) * (Real.digamma (α + β) - Real.digamma α) +
        ∑ i ∈ S, Real.log (x i)) α := by
  have h1 : HasDerivAt (fun a ↦ Real.log (Real.Gamma (a + β))) (Real.digamma (α + β)) α := by
    simpa only [Function.comp_def, mul_one] using
      (Real.hasDerivAt_log_Gamma (pos_ne_neg_nat (add_pos hα hβ))).comp α
        ((hasDerivAt_id' α).add_const β)
  have h3 := (((h1.sub (Real.hasDerivAt_log_Gamma (pos_ne_neg_nat hα))).sub_const
      (Real.log (Real.Gamma β))).const_mul (S.card : ℝ)).add
    (((hasDerivAt_id' α).sub_const 1).mul_const (∑ i ∈ S, Real.log (x i)))
  simpa only [sub_zero, one_mul] using
    (h3.add_const ((β - 1) * ∑ i ∈ S, Real.log (1 - x i))).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hα) fun a ha ↦ betaLogLikelihood_eq S ha hβ hx)

/-- Partial derivative of `betaLogLikelihood` with respect to $\beta$ via `Real.digamma`. -/
theorem hasDerivAt_betaLogLikelihood_right {ι : Type*} (S : Finset ι) {x : ι → ℝ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hx : ∀ i ∈ S, x i ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun b ↦ betaLogLikelihood S x α b)
      ((S.card : ℝ) * (Real.digamma (α + β) - Real.digamma β) +
        ∑ i ∈ S, Real.log (1 - x i)) β := by
  have h1 : HasDerivAt (fun b ↦ Real.log (Real.Gamma (α + b))) (Real.digamma (α + β)) β := by
    simpa only [Function.comp_def, mul_one] using
      (Real.hasDerivAt_log_Gamma (pos_ne_neg_nat (add_pos hα hβ))).comp β
        ((hasDerivAt_id' β).const_add α)
  have h3 := ((((h1.sub_const (Real.log (Real.Gamma α))).sub
      (Real.hasDerivAt_log_Gamma (pos_ne_neg_nat hβ))).const_mul (S.card : ℝ)).add_const
    ((α - 1) * ∑ i ∈ S, Real.log (x i))).add
    (((hasDerivAt_id' β).sub_const 1).mul_const (∑ i ∈ S, Real.log (1 - x i)))
  simpa only [sub_zero, zero_add, one_mul] using h3.congr_of_eventuallyEq
    (Filter.Eventually.mono (Ioi_mem_nhds hβ) fun b hb ↦ betaLogLikelihood_eq S hα hb hx)

theorem betaMleStationarity_left {ι : Type*} (S : Finset ι) {x : ι → ℝ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hx : ∀ i ∈ S, x i ∈ Ioo (0 : ℝ) 1)
    (hm : ∀ a > 0, ∀ b > 0, betaLogLikelihood S x a b ≤ betaLogLikelihood S x α β) :
    (S.card : ℝ) * (Real.digamma (α + β) - Real.digamma α) + ∑ i ∈ S, Real.log (x i) = 0 := by
  rw [← (hasDerivAt_betaLogLikelihood_left S hα hβ hx).deriv]
  exact IsLocalMax.deriv_eq_zero <|
    Filter.Eventually.mono (Ioi_mem_nhds hα) fun a ha ↦ hm a ha β hβ
theorem betaMleStationarity_right {ι : Type*} (S : Finset ι) {x : ι → ℝ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hx : ∀ i ∈ S, x i ∈ Ioo (0 : ℝ) 1)
    (hm : ∀ a > 0, ∀ b > 0, betaLogLikelihood S x a b ≤ betaLogLikelihood S x α β) :
    (S.card : ℝ) * (Real.digamma (α + β) - Real.digamma β) +
      ∑ i ∈ S, Real.log (1 - x i) = 0 := by
  rw [← (hasDerivAt_betaLogLikelihood_right S hα hβ hx).deriv]
  exact IsLocalMax.deriv_eq_zero <|
    Filter.Eventually.mono (Ioi_mem_nhds hβ) fun b hb ↦ hm α hα b hb

/-- Method-of-moments total concentration $\mu(1 - \mu)/v - 1$. -/
noncomputable def betaMomConcentration (μ v : ℝ) : ℝ := μ * (1 - μ) / v - 1
theorem betaMomConcentration_def (μ v : ℝ) :
    betaMomConcentration μ v = μ * (1 - μ) / v - 1 := by rfl
@[simp, grind =] theorem betaMomConcentration_apply (μ v : ℝ) :
    betaMomConcentration μ v = μ * (1 - μ) / v - 1 := by rfl
/-- Method-of-moments estimator for $\alpha$ from mean $\mu$ and variance $v$. -/
noncomputable def betaMomAlpha (μ v : ℝ) : ℝ := μ * betaMomConcentration μ v
theorem betaMomAlpha_def (μ v : ℝ) :
    betaMomAlpha μ v = μ * betaMomConcentration μ v := by rfl
@[simp, grind =] theorem betaMomAlpha_apply (μ v : ℝ) :
    betaMomAlpha μ v = μ * (μ * (1 - μ) / v - 1) := by rfl
/-- Method-of-moments estimator for $\beta$ from mean $\mu$ and variance $v$. -/
noncomputable def betaMomBeta (μ v : ℝ) : ℝ := (1 - μ) * betaMomConcentration μ v
theorem betaMomBeta_def (μ v : ℝ) :
    betaMomBeta μ v = (1 - μ) * betaMomConcentration μ v := by rfl
@[simp, grind =] theorem betaMomBeta_apply (μ v : ℝ) :
    betaMomBeta μ v = (1 - μ) * (μ * (1 - μ) / v - 1) := by rfl
theorem betaMomAlpha_add_betaMomBeta (μ v : ℝ) :
    betaMomAlpha μ v + betaMomBeta μ v = betaMomConcentration μ v := by
  rw [betaMomAlpha_def, betaMomBeta_def]; ring
theorem betaMomConcentration_pos {μ v : ℝ}
    (hv₀ : 0 < v) (hv₁ : v < μ * (1 - μ)) : 0 < betaMomConcentration μ v := by
  rw [betaMomConcentration_def, sub_pos]; exact (one_lt_div hv₀).mpr hv₁
theorem betaMomAlpha_pos {μ v : ℝ} (hμ : μ ∈ Ioo (0 : ℝ) 1)
    (hv₀ : 0 < v) (hv₁ : v < μ * (1 - μ)) : 0 < betaMomAlpha μ v :=
  mul_pos hμ.1 (betaMomConcentration_pos hv₀ hv₁)
theorem betaMomBeta_pos {μ v : ℝ} (hμ : μ ∈ Ioo (0 : ℝ) 1)
    (hv₀ : 0 < v) (hv₁ : v < μ * (1 - μ)) : 0 < betaMomBeta μ v :=
  mul_pos (sub_pos.mpr hμ.2) (betaMomConcentration_pos hv₀ hv₁)
private lemma betaMomConcentration_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaMomConcentration (∫ x, x ∂betaMeasure α β) (variance id (betaMeasure α β)) = α + β := by
  rw [TauCeti.Probability.integral_id_betaMeasure hα hβ,
    TauCeti.Probability.variance_id_betaMeasure hα hβ, betaMomConcentration_def]
  have hab : α + β ≠ 0 := (add_pos hα hβ).ne'; have hab1 : α + β + 1 ≠ 0 := by linarith
  field_simp [hα.ne', hβ.ne', hab, hab1]; ring
theorem betaMomAlpha_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaMomAlpha (∫ x, x ∂betaMeasure α β) (variance id (betaMeasure α β)) = α := by
  rw [betaMomAlpha_def, betaMomConcentration_betaMeasure hα hβ,
    TauCeti.Probability.integral_id_betaMeasure hα hβ]; field_simp [(add_pos hα hβ).ne']
theorem betaMomBeta_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaMomBeta (∫ x, x ∂betaMeasure α β) (variance id (betaMeasure α β)) = β := by
  rw [betaMomBeta_def, betaMomConcentration_betaMeasure hα hβ,
    TauCeti.Probability.integral_id_betaMeasure hα hβ]; field_simp [(add_pos hα hβ).ne']; ring

/-- Hard-thresholded M-step subset $\{i \in D \mid \gamma(i) \ge 0.5\}$. -/
noncomputable def assignedComponent {ι : Type*} (D : Finset ι) (γ : ι → ℝ) : Finset ι :=
  @Finset.filter ι (fun i ↦ (1 / 2 : ℝ) ≤ γ i) (Classical.decPred _) D
theorem assignedComponent_def {ι : Type*} (D : Finset ι) (γ : ι → ℝ) :
    assignedComponent D γ =
      @Finset.filter ι (fun i ↦ (1 / 2 : ℝ) ≤ γ i) (Classical.decPred _) D := by rfl
@[simp, grind =] theorem mem_assignedComponent_iff {ι : Type*} (D : Finset ι) (γ : ι → ℝ)
    (i : ι) : i ∈ assignedComponent D γ ↔ i ∈ D ∧ (1 / 2 : ℝ) ≤ γ i := by
  rw [assignedComponent_def]; simp

/-- M-step updated class prior $|\{i \in D \mid \gamma(i) \ge 0.5\}| / |D|$. -/
noncomputable def updatedMixtureWeight {ι : Type*} (D : Finset ι) (γ : ι → ℝ) : ℝ :=
  ((assignedComponent D γ).card : ℝ) / (D.card : ℝ)
theorem updatedMixtureWeight_def {ι : Type*} (D : Finset ι) (γ : ι → ℝ) :
    updatedMixtureWeight D γ = ((assignedComponent D γ).card : ℝ) / (D.card : ℝ) := by rfl
theorem updatedMixtureWeight_nonneg {ι : Type*} (D : Finset ι) (γ : ι → ℝ) :
    0 ≤ updatedMixtureWeight D γ := by rw [updatedMixtureWeight_def]; positivity
theorem updatedMixtureWeight_le_one {ι : Type*} (D : Finset ι) (γ : ι → ℝ) :
    updatedMixtureWeight D γ ≤ 1 := by
  rw [updatedMixtureWeight_def, assignedComponent_def]
  rcases eq_or_ne D.card 0 with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos))]
    exact Nat.cast_le.mpr (Finset.card_filter_le D _)

/-- When $\gamma_0(i) + \gamma_1(i) = 1$ with no ties $\gamma_0(i) = 1/2$, the M-step weights
sum to $1$. -/
theorem updatedMixtureWeight_add_eq_one {ι : Type*} {D : Finset ι} (hD : D.Nonempty)
    {γ₀ γ₁ : ι → ℝ} (hsum : ∀ i ∈ D, γ₀ i + γ₁ i = 1) (htie : ∀ i ∈ D, γ₀ i ≠ 1 / 2) :
    updatedMixtureWeight D γ₀ + updatedMixtureWeight D γ₁ = 1 := by
  classical
  rw [updatedMixtureWeight_def, updatedMixtureWeight_def, ← add_div,
    div_eq_one_iff_eq (Nat.cast_pos.mpr hD.card_pos).ne']
  norm_cast
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i h0 h1 ↦ by
      rw [mem_assignedComponent_iff] at h0 h1
      exact htie i h0.1 (by linarith [h0.2, h1.2, hsum i h0.1])),
    show assignedComponent D γ₀ ∪ assignedComponent D γ₁ = D from by
      ext i; simp only [Finset.mem_union, mem_assignedComponent_iff]
      refine ⟨by rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi, fun hi ↦
        (le_or_gt (1 / 2 : ℝ) (γ₀ i)).elim (fun h0 ↦ .inl ⟨hi, h0⟩)
          fun h0 ↦ .inr ⟨hi, by linarith [hsum i hi]⟩⟩]

end EMAlgorithm

/-! ### Algorithm 1: Selective EM and Tail Filtering -/

section Algorithm1

/-- Initial equal mixing weight $\omega = 0.5$ in the OD EM procedure. -/
noncomputable def odInitWeight : ℝ := 1 / 2
theorem odInitWeight_def : odInitWeight = 1 / 2 := by rfl
/-- Initial Beta $\alpha$ parameters $(\alpha_0, \alpha_1) = (1, 5)$. -/
noncomputable def odInitAlpha : Fin 2 → ℝ := ![1, 5]
theorem odInitAlpha_def : odInitAlpha = ![1, 5] := by rfl
@[simp, grind =] theorem odInitAlpha_zero : odInitAlpha 0 = 1 := by rfl
@[simp, grind =] theorem odInitAlpha_one : odInitAlpha 1 = 5 := by rfl
/-- Initial Beta $\beta$ parameters $(\beta_0, \beta_1) = (5, 1)$. -/
noncomputable def odInitBeta : Fin 2 → ℝ := ![5, 1]
theorem odInitBeta_def : odInitBeta = ![5, 1] := by rfl
@[simp, grind =] theorem odInitBeta_zero : odInitBeta 0 = 5 := by rfl
@[simp, grind =] theorem odInitBeta_one : odInitBeta 1 = 1 := by rfl

/-- Selective parameter update: updates component `k` iff `k ∈ comp`. -/
def selectiveShapeUpdate (comp : Finset (Fin 2)) (θ θNew : Fin 2 → ℝ) (k : Fin 2) : ℝ :=
  if k ∈ comp then θNew k else θ k
theorem selectiveShapeUpdate_def (comp : Finset (Fin 2)) (θ θNew : Fin 2 → ℝ) (k : Fin 2) :
    selectiveShapeUpdate comp θ θNew k = if k ∈ comp then θNew k else θ k := by rfl
@[simp, grind =]
theorem selectiveShapeUpdate_apply (comp : Finset (Fin 2)) (θ θNew : Fin 2 → ℝ) (k : Fin 2) :
    selectiveShapeUpdate comp θ θNew k = if k ∈ comp then θNew k else θ k := by rfl
theorem selectiveShapeUpdate_of_mem {comp : Finset (Fin 2)} (θ θNew : Fin 2 → ℝ) {k : Fin 2}
    (hk : k ∈ comp) : selectiveShapeUpdate comp θ θNew k = θNew k := by simp [hk]
theorem selectiveShapeUpdate_of_notMem {comp : Finset (Fin 2)} (θ θNew : Fin 2 → ℝ) {k : Fin 2}
    (hk : k ∉ comp) : selectiveShapeUpdate comp θ θNew k = θ k := by simp [hk]
theorem selectiveShapeUpdate_univ (θ θNew : Fin 2 → ℝ) (k : Fin 2) :
    selectiveShapeUpdate Finset.univ θ θNew k = θNew k := by simp
theorem selectiveShapeUpdate_singleton_one_zero (θ θNew : Fin 2 → ℝ) :
    selectiveShapeUpdate {1} θ θNew 0 = θ 0 := by simp
theorem selectiveShapeUpdate_singleton_zero_one (θ θNew : Fin 2 → ℝ) :
    selectiveShapeUpdate {0} θ θNew 1 = θ 1 := by simp

/-- One E/M mixing-weight update step for component `k`. -/
noncomputable def emWeightStep {ι : Type*} (D : Finset ι) (x : ι → ℝ)
    (ω α β : Fin 2 → ℝ) (k : Fin 2) : ℝ :=
  if k = 0 then
    updatedMixtureWeight D fun i ↦ posteriorProb0 (ω 0) (α 0) (β 0) (ω 1) (α 1) (β 1) (x i)
  else
    updatedMixtureWeight D fun i ↦ posteriorProb1 (ω 0) (α 0) (β 0) (ω 1) (α 1) (β 1) (x i)
theorem emWeightStep_def {ι : Type*} (D : Finset ι) (x : ι → ℝ)
    (ω α β : Fin 2 → ℝ) (k : Fin 2) :
    emWeightStep D x ω α β k = if k = 0 then
        updatedMixtureWeight D fun i ↦ posteriorProb0 (ω 0) (α 0) (β 0) (ω 1) (α 1) (β 1) (x i)
      else updatedMixtureWeight D fun i ↦
        posteriorProb1 (ω 0) (α 0) (β 0) (ω 1) (α 1) (β 1) (x i) := by rfl
@[simp, grind =] theorem emWeightStep_apply {ι : Type*} (D : Finset ι) (x : ι → ℝ)
    (ω α β : Fin 2 → ℝ) (k : Fin 2) :
    emWeightStep D x ω α β k = if k = 0 then
        updatedMixtureWeight D fun i ↦ posteriorProb0 (ω 0) (α 0) (β 0) (ω 1) (α 1) (β 1) (x i)
      else updatedMixtureWeight D fun i ↦
        posteriorProb1 (ω 0) (α 0) (β 0) (ω 1) (α 1) (β 1) (x i) := by rfl
theorem emWeightStep_zero {ι : Type*} (D : Finset ι) (x : ι → ℝ) (ω α β : Fin 2 → ℝ) :
    emWeightStep D x ω α β 0 = updatedMixtureWeight D fun i ↦
      posteriorProb0 (ω 0) (α 0) (β 0) (ω 1) (α 1) (β 1) (x i) := by simp
theorem emWeightStep_one {ι : Type*} (D : Finset ι) (x : ι → ℝ) (ω α β : Fin 2 → ℝ) :
    emWeightStep D x ω α β 1 = updatedMixtureWeight D fun i ↦
      posteriorProb1 (ω 0) (α 0) (β 0) (ω 1) (α 1) (β 1) (x i) := by simp
theorem emWeightStep_mem_Icc {ι : Type*} (D : Finset ι) (x : ι → ℝ)
    (ω α β : Fin 2 → ℝ) (k : Fin 2) : emWeightStep D x ω α β k ∈ Icc (0 : ℝ) 1 := by
  fin_cases k <;> simp [updatedMixtureWeight_nonneg, updatedMixtureWeight_le_one]
theorem emWeightStep_zero_add_one {ι : Type*} {D : Finset ι} (hD : D.Nonempty)
    {x : ι → ℝ} {ω α β : Fin 2 → ℝ} (hω₀ : 0 < ω 0) (hω₁ : 0 < ω 1)
    (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k) (hx : ∀ i ∈ D, x i ∈ Ioo (0 : ℝ) 1)
    (htie : ∀ i ∈ D, posteriorProb0 (ω 0) (α 0) (β 0) (ω 1) (α 1) (β 1) (x i) ≠ 1 / 2) :
    emWeightStep D x ω α β 0 + emWeightStep D x ω α β 1 = 1 := by
  rw [emWeightStep_zero, emWeightStep_one]
  refine updatedMixtureWeight_add_eq_one hD (fun i hi ↦ posteriorProb0_add_posteriorProb1 ?_) htie
  exact (betaMixturePDF_pos hω₀.le hω₁.le (add_pos hω₀ hω₁)
    (hα 0) (hβ 0) (hα 1) (hβ 1) (hx i hi)).ne'

/-- Number of tail samples $\lfloor \omega n \rfloor$ filtered in tail trimming. -/
noncomputable def outlierTrimCount (ω : ℝ) (n : ℕ) : ℕ := Nat.floor (ω * (n : ℝ))
theorem outlierTrimCount_def (ω : ℝ) (n : ℕ) :
    outlierTrimCount ω n = Nat.floor (ω * (n : ℝ)) := by rfl
@[simp, grind =] theorem outlierTrimCount_apply (ω : ℝ) (n : ℕ) :
    outlierTrimCount ω n = Nat.floor (ω * (n : ℝ)) := by rfl
theorem outlierTrimCount_le {ω : ℝ} (hω : ω ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    outlierTrimCount ω n ≤ n :=
  Nat.floor_le_of_le (by nlinarith [hω.1, hω.2, Nat.cast_nonneg (α := ℝ) n])

/-- Specification for retaining `F ⊆ D` after removing the top `k` highest-scoring elements. -/
def IsTopTailFilter {ι : Type*} (D : Finset ι) (x : ι → ℝ) (k : ℕ) (F : Finset ι) : Prop :=
  F ⊆ D ∧ F.card = D.card - k ∧ ∀ i ∈ D, i ∉ F → ∀ j ∈ F, x j ≤ x i
theorem isTopTailFilter_def {ι : Type*} (D : Finset ι) (x : ι → ℝ) (k : ℕ) (F : Finset ι) :
    IsTopTailFilter D x k F =
      (F ⊆ D ∧ F.card = D.card - k ∧ ∀ i ∈ D, i ∉ F → ∀ j ∈ F, x j ≤ x i) := by rfl
@[simp, grind =]
theorem isTopTailFilter_iff {ι : Type*} (D : Finset ι) (x : ι → ℝ) (k : ℕ) (F : Finset ι) :
    IsTopTailFilter D x k F ↔
      F ⊆ D ∧ F.card = D.card - k ∧ ∀ i ∈ D, i ∉ F → ∀ j ∈ F, x j ≤ x i := by rfl

/-- Specification for retaining `F ⊆ D` after removing the bottom `k` lowest-scoring elements. -/
def IsBottomTailFilter {ι : Type*} (D : Finset ι) (x : ι → ℝ) (k : ℕ) (F : Finset ι) : Prop :=
  F ⊆ D ∧ F.card = D.card - k ∧ ∀ i ∈ D, i ∉ F → ∀ j ∈ F, x i ≤ x j
theorem isBottomTailFilter_def {ι : Type*} (D : Finset ι) (x : ι → ℝ) (k : ℕ) (F : Finset ι) :
    IsBottomTailFilter D x k F =
      (F ⊆ D ∧ F.card = D.card - k ∧ ∀ i ∈ D, i ∉ F → ∀ j ∈ F, x i ≤ x j) := by rfl
@[simp, grind =]
theorem isBottomTailFilter_iff {ι : Type*} (D : Finset ι) (x : ι → ℝ) (k : ℕ) (F : Finset ι) :
    IsBottomTailFilter D x k F ↔
      F ⊆ D ∧ F.card = D.card - k ∧ ∀ i ∈ D, i ∉ F → ∀ j ∈ F, x i ≤ x j := by rfl

private lemma scoreRel_isTrans {ι : Type*} [LinearOrder ι] (x : ι → ℝ) :
    IsTrans ι (fun i j ↦ x i < x j ∨ x i = x j ∧ i ≤ j) :=
  ⟨fun _ _ _ ha hb ↦ ha.elim (fun h ↦ hb.elim (.inl ∘ h.trans) fun h' ↦ .inl (h'.1 ▸ h))
    fun ⟨h, h₁⟩ ↦ hb.elim (.inl ∘ (h ▸ ·)) fun ⟨h', h₂⟩ ↦ .inr ⟨h.trans h', h₁.trans h₂⟩⟩
private lemma scoreRel_antisymm {ι : Type*} [LinearOrder ι] (x : ι → ℝ) :
    Std.Antisymm (fun i j ↦ x i < x j ∨ x i = x j ∧ i ≤ j) :=
  ⟨fun _ _ ha hb ↦ ha.elim (fun h ↦ hb.elim (False.elim ∘ h.asymm)
      fun h' ↦ (h.ne h'.1.symm).elim)
    fun ⟨h, h₁⟩ ↦ hb.elim (fun h' ↦ (h'.ne h.symm).elim) fun ⟨_, h₂⟩ ↦ h₁.antisymm h₂⟩
private lemma scoreRel_total {ι : Type*} [LinearOrder ι] (x : ι → ℝ) :
    Std.Total (fun i j ↦ x i < x j ∨ x i = x j ∧ i ≤ j) :=
  ⟨fun a b ↦ (lt_trichotomy (x a) (x b)).elim (.inl ∘ .inl) fun h ↦ h.elim (fun h ↦
    (le_total a b).elim (fun h₁ ↦ .inl (.inr ⟨h, h₁⟩)) fun h₂ ↦ .inr (.inr ⟨h.symm, h₂⟩))
    (.inr ∘ .inl)⟩

/-- Constructive top-tail filter removing the highest `k` samples under lexicographic sorting
`(x i < x j ∨ x i = x j ∧ i ≤ j)`. -/
noncomputable def topTailFiltered {ι : Type*} [LinearOrder ι]
    (D : Finset ι) (x : ι → ℝ) (k : ℕ) : Finset ι :=
  ((@Finset.sort ι D (fun i j ↦ x i < x j ∨ x i = x j ∧ i ≤ j) (Classical.decRel _)
    (scoreRel_isTrans x) (scoreRel_antisymm x) (scoreRel_total x)).take (D.card - k)).toFinset
theorem topTailFiltered_def {ι : Type*} [LinearOrder ι] (D : Finset ι) (x : ι → ℝ) (k : ℕ) :
    topTailFiltered D x k =
      ((@Finset.sort ι D (fun i j ↦ x i < x j ∨ x i = x j ∧ i ≤ j) (Classical.decRel _)
        ⟨fun _ _ _ ha hb ↦ ha.elim (fun h ↦ hb.elim (.inl ∘ h.trans) fun h' ↦ .inl (h'.1 ▸ h))
          fun ⟨h, h₁⟩ ↦ hb.elim (.inl ∘ (h ▸ ·))
            fun ⟨h', h₂⟩ ↦ .inr ⟨h.trans h', h₁.trans h₂⟩⟩
        ⟨fun _ _ ha hb ↦ ha.elim (fun h ↦ hb.elim (False.elim ∘ h.asymm)
            fun h' ↦ (h.ne h'.1.symm).elim)
          fun ⟨h, h₁⟩ ↦ hb.elim (fun h' ↦ (h'.ne h.symm).elim) fun ⟨_, h₂⟩ ↦ h₁.antisymm h₂⟩
        ⟨fun a b ↦ (lt_trichotomy (x a) (x b)).elim (.inl ∘ .inl) fun h ↦ h.elim (fun h ↦
          (le_total a b).elim (fun h₁ ↦ .inl (.inr ⟨h, h₁⟩)) fun h₂ ↦ .inr (.inr ⟨h.symm, h₂⟩))
          (.inr ∘ .inl)⟩).take (D.card - k)).toFinset := by rfl

/-- Constructive bottom-tail filter removing the lowest `k` samples under lexicographic sorting
`(x i < x j ∨ x i = x j ∧ i ≤ j)`. -/
noncomputable def bottomTailFiltered {ι : Type*} [LinearOrder ι]
    (D : Finset ι) (x : ι → ℝ) (k : ℕ) : Finset ι :=
  ((@Finset.sort ι D (fun i j ↦ x i < x j ∨ x i = x j ∧ i ≤ j) (Classical.decRel _)
    (scoreRel_isTrans x) (scoreRel_antisymm x) (scoreRel_total x)).drop k).toFinset
theorem bottomTailFiltered_def {ι : Type*} [LinearOrder ι] (D : Finset ι) (x : ι → ℝ) (k : ℕ) :
    bottomTailFiltered D x k =
      ((@Finset.sort ι D (fun i j ↦ x i < x j ∨ x i = x j ∧ i ≤ j) (Classical.decRel _)
        ⟨fun _ _ _ ha hb ↦ ha.elim (fun h ↦ hb.elim (.inl ∘ h.trans) fun h' ↦ .inl (h'.1 ▸ h))
          fun ⟨h, h₁⟩ ↦ hb.elim (.inl ∘ (h ▸ ·))
            fun ⟨h', h₂⟩ ↦ .inr ⟨h.trans h', h₁.trans h₂⟩⟩
        ⟨fun _ _ ha hb ↦ ha.elim (fun h ↦ hb.elim (False.elim ∘ h.asymm)
            fun h' ↦ (h.ne h'.1.symm).elim)
          fun ⟨h, h₁⟩ ↦ hb.elim (fun h' ↦ (h'.ne h.symm).elim) fun ⟨_, h₂⟩ ↦ h₁.antisymm h₂⟩
        ⟨fun a b ↦ (lt_trichotomy (x a) (x b)).elim (.inl ∘ .inl) fun h ↦ h.elim (fun h ↦
          (le_total a b).elim (fun h₁ ↦ .inl (.inr ⟨h, h₁⟩)) fun h₂ ↦ .inr (.inr ⟨h.symm, h₂⟩))
          (.inr ∘ .inl)⟩).drop k).toFinset := by rfl

@[simp, grind =] theorem topTailFiltered_zero {ι : Type*} [LinearOrder ι]
    (D : Finset ι) (x : ι → ℝ) : topTailFiltered D x 0 = D := by
  let _ : DecidableRel (fun i j : ι ↦ x i < x j ∨ x i = x j ∧ i ≤ j) := Classical.decRel _
  let _ := scoreRel_isTrans x; let _ := scoreRel_antisymm x; let _ := scoreRel_total x
  have hlen := Finset.length_sort (s := D) (r := fun i j ↦ x i < x j ∨ x i = x j ∧ i ≤ j)
  rw [topTailFiltered, Nat.sub_zero, ← hlen, List.take_length, Finset.sort_toFinset]
@[simp, grind =] theorem bottomTailFiltered_zero {ι : Type*} [LinearOrder ι]
    (D : Finset ι) (x : ι → ℝ) : bottomTailFiltered D x 0 = D := by
  let _ : DecidableRel (fun i j : ι ↦ x i < x j ∨ x i = x j ∧ i ≤ j) := Classical.decRel _
  let _ := scoreRel_isTrans x; let _ := scoreRel_antisymm x; let _ := scoreRel_total x
  rw [bottomTailFiltered, List.drop_zero, Finset.sort_toFinset]
theorem topTailFiltered_antitone {ι : Type*} [LinearOrder ι] (D : Finset ι) (x : ι → ℝ) :
    Antitone (topTailFiltered D x) := fun _ _ hk _ ha ↦ by
  rw [topTailFiltered, List.mem_toFinset] at ha ⊢
  exact List.take_subset_take_left _ (Nat.sub_le_sub_left hk D.card) ha
theorem bottomTailFiltered_antitone {ι : Type*} [LinearOrder ι] (D : Finset ι) (x : ι → ℝ) :
    Antitone (bottomTailFiltered D x) := fun _ _ hk _ ha ↦ by
  rw [bottomTailFiltered, List.mem_toFinset] at ha ⊢; exact List.drop_subset_drop_left _ hk ha

/-- Correctness of `topTailFiltered`: satisfies `IsTopTailFilter D x k`. -/
theorem isTopTailFilter_topTailFiltered {ι : Type*} [LinearOrder ι]
    (D : Finset ι) (x : ι → ℝ) (k : ℕ) : IsTopTailFilter D x k (topTailFiltered D x k) := by
  let r : ι → ι → Prop := fun i j ↦ x i < x j ∨ x i = x j ∧ i ≤ j
  let _ : DecidableRel r := Classical.decRel _
  let _ := scoreRel_isTrans x; let _ := scoreRel_antisymm x; let _ := scoreRel_total x
  have hlen : (D.sort r).length = D.card := Finset.length_sort _
  refine ⟨fun a ha ↦ (Finset.mem_sort _).mp
      (List.take_subset _ _ (by rwa [topTailFiltered, List.mem_toFinset] at ha)),
    by rw [topTailFiltered, List.toFinset_card_of_nodup ((D.sort_nodup r).sublist
      (List.take_sublist _ _)), List.length_take, hlen, Nat.min_eq_left (Nat.sub_le _ _)],
    fun i hiD hiF j hj ↦ ?_⟩
  rw [topTailFiltered, List.mem_toFinset] at hiF hj
  obtain ⟨p, hp, hLp⟩ := List.mem_take_iff_getElem.mp hj
  obtain ⟨q, hq, hLq⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort r).mpr hiD)
  have hpq : p < q := lt_of_lt_of_le (lt_of_lt_of_le hp (Nat.min_le_left _ _))
    (not_lt.mp fun hlt ↦ hiF (List.mem_take_iff_getElem.mpr ⟨q, lt_min hlt (hlen ▸ hq), hLq⟩))
  rcases (List.pairwise_iff_getElem.mp (D.pairwise_sort r)) p q
    (lt_of_lt_of_le hp (Nat.min_le_right _ _)) hq hpq with h | ⟨h, _⟩ <;>
    exact (hLp ▸ hLq ▸ h).le

/-- Correctness of `bottomTailFiltered`: satisfies `IsBottomTailFilter D x k`. -/
theorem isBottomTailFilter_bottomTailFiltered {ι : Type*} [LinearOrder ι]
    (D : Finset ι) (x : ι → ℝ) (k : ℕ) :
    IsBottomTailFilter D x k (bottomTailFiltered D x k) := by
  let r : ι → ι → Prop := fun i j ↦ x i < x j ∨ x i = x j ∧ i ≤ j
  let _ : DecidableRel r := Classical.decRel _
  let _ := scoreRel_isTrans x; let _ := scoreRel_antisymm x; let _ := scoreRel_total x
  have hlen : (D.sort r).length = D.card := Finset.length_sort _
  refine ⟨fun a ha ↦ (Finset.mem_sort _).mp
      (List.drop_subset _ _ (by rwa [bottomTailFiltered, List.mem_toFinset] at ha)),
    by rw [bottomTailFiltered, List.toFinset_card_of_nodup ((D.sort_nodup r).sublist
      (List.drop_sublist _ _)), List.length_drop, hlen], fun i hiD hiF j hj ↦ ?_⟩
  rw [bottomTailFiltered, List.mem_toFinset] at hiF hj
  obtain ⟨p, hp, hLp⟩ := List.mem_drop_iff_getElem.mp hj
  obtain ⟨q, hq, hLq⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort r).mpr hiD)
  have hqp : q < k + p := not_le.mp fun hge ↦ hiF <| List.mem_drop_iff_getElem.mpr
    ⟨q - k, by rw [hlen]; omega, by convert hLq using 2; omega⟩
  rcases (List.pairwise_iff_getElem.mp (D.pairwise_sort r)) q (k + p) hq
    (by rw [hlen] at hp ⊢; omega) hqp with h | ⟨h, _⟩ <;> exact (hLp ▸ hLq ▸ h).le

@[simp, grind =] theorem card_topTailFiltered {ι : Type*} [LinearOrder ι]
    (D : Finset ι) (x : ι → ℝ) (k : ℕ) : (topTailFiltered D x k).card = D.card - k :=
  (isTopTailFilter_topTailFiltered D x k).2.1
@[simp, grind =] theorem card_bottomTailFiltered {ι : Type*} [LinearOrder ι]
    (D : Finset ι) (x : ι → ℝ) (k : ℕ) : (bottomTailFiltered D x k).card = D.card - k :=
  (isBottomTailFilter_bottomTailFiltered D x k).2.1

private lemma tailFilter_map {ι : Type*} (D : Finset ι) (k : ℕ) (P : ι → ι → Prop)
    (F₀ : Finset (Fin D.card)) (hcard : F₀.card = D.card - k)
    (hord : ∀ a ∈ (Finset.univ : Finset (Fin D.card)), a ∉ F₀ → ∀ b ∈ F₀,
      P (D.equivFin.symm a).1 (D.equivFin.symm b).1) :
    ∃ F : Finset ι, F ⊆ D ∧ F.card = D.card - k ∧ ∀ i ∈ D, i ∉ F → ∀ j ∈ F, P i j := by
  let e := D.equivFin
  let emb : Fin D.card ↪ ι := ⟨fun m ↦ (e.symm m).1, Subtype.val_injective.comp e.symm.injective⟩
  refine ⟨F₀.map emb, fun _ ha ↦ by
      rcases Finset.mem_map.mp ha with ⟨m, _, rfl⟩; exact (e.symm m).2,
    by rw [Finset.card_map, hcard], fun i hiD hiF j hj ↦ ?_⟩
  rcases Finset.mem_map.mp hj with ⟨mj, hmj, rfl⟩
  simpa [emb, e] using hord (e ⟨i, hiD⟩) (Finset.mem_univ _)
    (fun h ↦ hiF (Finset.mem_map.mpr ⟨e ⟨i, hiD⟩, h, by simp [emb]⟩)) mj hmj

theorem exists_topTailFilter {ι : Type*} (D : Finset ι) (x : ι → ℝ) (k : ℕ) :
    ∃ F : Finset ι, IsTopTailFilter D x k F :=
  let y := fun m : Fin D.card ↦ x (D.equivFin.symm m).1
  let h := isTopTailFilter_topTailFiltered Finset.univ y k
  tailFilter_map D k (fun i j ↦ x j ≤ x i) _ (h.2.1.trans (by simp)) h.2.2

theorem exists_bottomTailFilter {ι : Type*} (D : Finset ι) (x : ι → ℝ) (k : ℕ) :
    ∃ F : Finset ι, IsBottomTailFilter D x k F :=
  let y := fun m : Fin D.card ↦ x (D.equivFin.symm m).1
  let h := isBottomTailFilter_bottomTailFiltered Finset.univ y k
  tailFilter_map D k (fun i j ↦ x i ≤ x j) _ (h.2.1.trans (by simp)) h.2.2

end Algorithm1

end Papers.arxiv_2509_08926
