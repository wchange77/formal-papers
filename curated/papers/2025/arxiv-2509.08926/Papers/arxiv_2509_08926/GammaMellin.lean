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

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2509_08926.OutlierDetection
public import TauCeti.Analysis.MellinTransform.Basic
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Section IV Preliminaries: Gamma Residues, Beta Mellin Transforms, and Analytic Continuation

Formalizes Section IV (`\label{sec:Beta}`, lines 268–367) of Ahmad, Murphy, and Krylov,
*"Similarity-based Outlier Detection for Noisy Object Re-Identification Using Beta Mixtures"*
(`arXiv:2509.08926v1`), under standard Lean axioms: Lemma 1 (`tendsto_mul_gamma_neg_add`),
Eq. (6) real/complex Beta Mellin transforms (`betaMellin`, `twoBetaMixtureMellin`, `betaMellinC`,
`twoBetaMixtureMellinC`, `integral_Icc_rpow_mul_*`, `mellin_indicator_Icc_*`), analytic
continuation and Identity Theorem transfer (`realPoleSet`, `analyticOnNhd_*`,
`isPreconnected_compl_ofReal_image`, `twoBetaMixtureMellinC_eqOn_of_density_eqOn`,
`eventuallyEq_twoBetaMixtureMellin_nhdsGT`), and singularity sets and residue parameter recovery
(`gamma_div_gamma_add_nat`, `betaMellinSingularities`, `mellinPoleSeq`, `mellinResidueValue`,
`tendsto_sub_mul_twoBetaMixtureMellin`, `recoverB_from_mellinResidueValue`,
`recoverPi_from_mellinResidueValue`).

## Formalization Notes
None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2509_08926

/-! ### Gamma function pole residues at non-positive integers -/

section Lemma1

/-- Iterated Gamma recurrence (Lemma 1). -/
theorem gamma_one_add_eq_prod_mul_gamma_neg_add (n : ℕ) {ε : ℝ}
    (hε : ∀ k ≤ n, -(k : ℝ) + ε ≠ 0) : Real.Gamma (1 + ε) =
      (∏ k ∈ Finset.range (n + 1), (-(k : ℝ) + ε)) * Real.Gamma (-(n : ℝ) + ε) := by
  induction n with
  | zero =>
    simp only [Finset.range_one, Finset.prod_singleton, Nat.cast_zero, neg_zero, zero_add]
    simpa [add_comm] using Real.Gamma_add_one (by simpa using hε 0 le_rfl)
  | succ n ih =>
    have hshift : (-(n : ℝ) + ε) = (-((n + 1 : ℕ) : ℝ) + ε) + 1 := by push_cast; ring
    rw [ih fun k hk ↦ hε k (Nat.le_succ_of_le hk), Finset.prod_range_succ _ (n + 1), hshift,
      Real.Gamma_add_one (hε (n + 1) le_rfl)]; ring

/-- Rearranged recurrence $\varepsilon\Gamma(-n + \varepsilon)$ (Lemma 1). -/
theorem mul_gamma_neg_add_eq (n : ℕ) {ε : ℝ} (hε : ∀ k ≤ n, -(k : ℝ) + ε ≠ 0) :
    ε * Real.Gamma (-(n : ℝ) + ε) =
      Real.Gamma (1 + ε) / ∏ k ∈ Finset.range n, (-((k + 1 : ℕ) : ℝ) + ε) := by
  have h1 := gamma_one_add_eq_prod_mul_gamma_neg_add n hε
  rw [Finset.prod_range_succ', Nat.cast_zero, neg_zero, zero_add] at h1
  rw [eq_div_iff (Finset.prod_ne_zero_iff.mpr fun k hk ↦
    hε (k + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))), h1]; ring

/-- Denominator product $\prod_{k=1}^n (-k) = (-1)^n n!$. -/
theorem prod_range_neg_succ (n : ℕ) :
    (∏ k ∈ Finset.range n, (-((k + 1 : ℕ) : ℝ))) = (-1 : ℝ) ^ n * (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, pow_succ]; push_cast; ring

/-- **Lemma 1**: For any $n \in \mathbb{N}$,
$\lim_{\varepsilon \to 0^+} \varepsilon \Gamma(-n + \varepsilon) = \frac{(-1)^n}{n!}$. -/
theorem tendsto_mul_gamma_neg_add (n : ℕ) :
    Tendsto (fun ε : ℝ ↦ ε * Real.Gamma (-(n : ℝ) + ε))
      (𝓝[>] 0) (𝓝 ((-1 : ℝ) ^ n / (n.factorial : ℝ))) := by
  have hnum : Tendsto (fun ε : ℝ ↦ Real.Gamma (1 + ε)) (𝓝 (0 : ℝ)) (𝓝 (Real.Gamma 1)) := by
    have hc : ContinuousAt Real.Gamma (1 + (0 : ℝ)) := (Real.differentiableAt_Gamma fun m _ ↦
      by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
    simpa [Function.comp_def] using
      hc.tendsto.comp ((by fun_prop : Continuous fun ε : ℝ ↦ 1 + ε).tendsto 0)
  have hden : Tendsto (fun ε : ℝ ↦ ∏ k ∈ Finset.range n, (-((k + 1 : ℕ) : ℝ) + ε))
      (𝓝 (0 : ℝ)) (𝓝 (∏ k ∈ Finset.range n, (-((k + 1 : ℕ) : ℝ)))) := by
    simpa using (by fun_prop : Continuous fun ε : ℝ ↦
      ∏ k ∈ Finset.range n, (-((k + 1 : ℕ) : ℝ) + ε)).tendsto 0
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hden_ne : (∏ k ∈ Finset.range n, (-((k + 1 : ℕ) : ℝ))) ≠ 0 := by
    rw [prod_range_neg_succ]; exact mul_ne_zero (pow_ne_zero n (by norm_num)) hfac
  have hq := (hnum.div hden hden_ne).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [Real.Gamma_one, prod_range_neg_succ, show (1 : ℝ) / ((-1 : ℝ) ^ n * (n.factorial : ℝ)) =
      (-1 : ℝ) ^ n / (n.factorial : ℝ) from by
    have hs : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero n (by norm_num)) hfac) hfac]
    linear_combination (n.factorial : ℝ) * hs.symm] at hq
  refine hq.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
  refine (mul_gamma_neg_add_eq n fun k _ ↦ ?_).symm
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using hε.1.ne'
  · linarith [hε.2, (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk) : (1 : ℝ) ≤ k)]

end Lemma1

/-! ### Real and complex Beta Mellin transforms -/

section MellinTransform

/-- Closed-form meromorphic Mellin transform $m_{\alpha, \beta}(t)$ from Eq. (6). -/
noncomputable def betaMellin (α β t : ℝ) : ℝ := (Real.Gamma (t + α - 1) *
    Real.Gamma (α + β)) / (Real.Gamma (t + α + β - 1) * Real.Gamma α)
theorem betaMellin_def (α β t : ℝ) : betaMellin α β t = (Real.Gamma (t + α - 1) *
    Real.Gamma (α + β)) / (Real.Gamma (t + α + β - 1) * Real.Gamma α) := by rfl

@[simp, grind =]
theorem betaMellin_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : betaMellin α β 1 = 1 := by
  rw [betaMellin_def, add_sub_cancel_left, show 1 + α + β - 1 = α + β by ring,
    mul_comm (Real.Gamma (α + β)), div_self (mul_ne_zero
      (Real.Gamma_pos_of_pos hα).ne' (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne')]

/-- **Eq. (6)**: For $\alpha, \beta > 0$ and $t > 1 - \alpha$,
$\int_0^1 x^{t - 1} f(x; \alpha, \beta)\,\mathrm{d}x = m_{\alpha, \beta}(t)$. -/
theorem integral_Icc_rpow_mul_betaPDFReal {α β : ℝ} (t : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (ht : 1 - α < t) :
    (∫ x in Icc (0 : ℝ) 1, x ^ (t - 1) * betaPDFReal α β x) = betaMellin α β t := by
  have hmom := TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure
    (α := α) (β := β) (q := t - 1) (s := 0) hα hβ (by linarith) (by linarith)
  rw [TauCeti.Probability.integral_betaMeasure_eq hα hβ] at hmom
  simp only [Real.rpow_zero, mul_one, add_zero, smul_eq_mul] at hmom
  have hind : (∫ x in Icc (0 : ℝ) 1, x ^ (t - 1) * betaPDFReal α β x) =
      ∫ x : ℝ, betaPDFReal α β x * x ^ (t - 1) := by
    rw [← integral_indicator measurableSet_Icc]; congr 1; ext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hx, mul_comm]
    · rw [indicator_of_notMem hx, betaPDFReal,
        ite_eq_right_iff.mpr fun h ↦ (hx ⟨h.1.le, h.2.le⟩).elim, zero_mul]
  rw [hind, hmom, ProbabilityTheory.beta, ProbabilityTheory.beta, betaMellin_def,
    show α + (t - 1) + β = t + α + β - 1 by ring, show α + (t - 1) = t + α - 1 by ring]
  field_simp [(Real.Gamma_pos_of_pos hβ).ne', (Real.Gamma_pos_of_pos hα).ne',
    (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < t + α + β - 1)).ne']

/-- Closed-form meromorphic Mellin transform $M_F(t)$ of a two-component Beta mixture. -/
noncomputable def twoBetaMixtureMellin (π a₁ b₁ a₂ b₂ t : ℝ) : ℝ :=
  π * betaMellin a₁ b₁ t + (1 - π) * betaMellin a₂ b₂ t
theorem twoBetaMixtureMellin_def (π a₁ b₁ a₂ b₂ t : ℝ) : twoBetaMixtureMellin π a₁ b₁ a₂ b₂ t =
    π * betaMellin a₁ b₁ t + (1 - π) * betaMellin a₂ b₂ t := by rfl

private lemma integrableOn_rpow_mul_betaPDFReal_Icc {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 1 - a < t) :
    IntegrableOn (fun x : ℝ ↦ x ^ (t - 1) * betaPDFReal a b x) (Icc (0 : ℝ) 1) volume := by
  have h := (TauCeti.Probability.integrable_betaMeasure_iff ha hb
    (g := fun x : ℝ ↦ x ^ (t - 1) * (1 - x) ^ (0 : ℝ))).mp
    ((TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff ha hb).mpr
      ⟨by linarith, by linarith⟩)
  simp only [Real.rpow_zero, mul_one, smul_eq_mul, mul_comm (betaPDFReal a b _)] at h
  exact h.integrableOn

/-- Integral Mellin transform $\int_0^1 x^{t - 1} F(x)\,\mathrm{d}x = M_F(t)$ for
$t > \max(1 - a_1, 1 - a_2)$. -/
theorem integral_Icc_rpow_mul_twoBetaMixture {π a₁ b₁ a₂ b₂ : ℝ} (t : ℝ)
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ht₁ : 1 - a₁ < t) (ht₂ : 1 - a₂ < t) :
    (∫ x in Icc (0 : ℝ) 1, x ^ (t - 1) * twoBetaMixture π a₁ b₁ a₂ b₂ x) =
      twoBetaMixtureMellin π a₁ b₁ a₂ b₂ t := by
  have heq : (fun x : ℝ ↦ x ^ (t - 1) * twoBetaMixture π a₁ b₁ a₂ b₂ x) = fun x : ℝ ↦
      π * (x ^ (t - 1) * betaPDFReal a₁ b₁ x) +
        (1 - π) * (x ^ (t - 1) * betaPDFReal a₂ b₂ x) := by
    ext x; simp [twoBetaMixture_apply]; ring
  rw [heq, integral_add ((integrableOn_rpow_mul_betaPDFReal_Icc ha₁ hb₁ ht₁).const_mul π)
      ((integrableOn_rpow_mul_betaPDFReal_Icc ha₂ hb₂ ht₂).const_mul (1 - π)),
    integral_const_mul, integral_const_mul, integral_Icc_rpow_mul_betaPDFReal t ha₁ hb₁ ht₁,
    integral_Icc_rpow_mul_betaPDFReal t ha₂ hb₂ ht₂, twoBetaMixtureMellin_def]

/-- Complex meromorphic extension of `betaMellin`. -/
noncomputable def betaMellinC (α β : ℝ) (s : ℂ) : ℂ :=
  (Complex.Gamma (s + (α : ℂ) - 1) * Complex.Gamma ((α : ℂ) + (β : ℂ))) /
    (Complex.Gamma (s + (α : ℂ) + (β : ℂ) - 1) * Complex.Gamma (α : ℂ))
theorem betaMellinC_def (α β : ℝ) (s : ℂ) : betaMellinC α β s =
    (Complex.Gamma (s + (α : ℂ) - 1) * Complex.Gamma ((α : ℂ) + (β : ℂ))) /
      (Complex.Gamma (s + (α : ℂ) + (β : ℂ) - 1) * Complex.Gamma (α : ℂ)) := by rfl
theorem betaMellinC_ofReal (α β t : ℝ) : betaMellinC α β (t : ℂ) = (betaMellin α β t : ℂ) := by
  rw [betaMellinC_def, betaMellin_def]; push_cast
  simp only [← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_one,
    Complex.Gamma_ofReal]

/-- Complex meromorphic extension of `twoBetaMixtureMellin`. -/
noncomputable def twoBetaMixtureMellinC (π a₁ b₁ a₂ b₂ : ℝ) (s : ℂ) : ℂ :=
  (π : ℂ) * betaMellinC a₁ b₁ s + ((1 - π : ℝ) : ℂ) * betaMellinC a₂ b₂ s
theorem twoBetaMixtureMellinC_def (π a₁ b₁ a₂ b₂ : ℝ) (s : ℂ) :
    twoBetaMixtureMellinC π a₁ b₁ a₂ b₂ s =
      (π : ℂ) * betaMellinC a₁ b₁ s + ((1 - π : ℝ) : ℂ) * betaMellinC a₂ b₂ s := by rfl
theorem twoBetaMixtureMellinC_ofReal (π a₁ b₁ a₂ b₂ t : ℝ) :
    twoBetaMixtureMellinC π a₁ b₁ a₂ b₂ (t : ℂ) = (twoBetaMixtureMellin π a₁ b₁ a₂ b₂ t : ℂ) := by
  rw [twoBetaMixtureMellinC_def, twoBetaMixtureMellin_def, betaMellinC_ofReal, betaMellinC_ofReal]
  push_cast; ring

private lemma mellinIntegrand_betaPDFReal_eq_indicator (α β : ℝ) (s : ℂ) :
    (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • (Icc (0 : ℝ) 1).indicator
      (fun y ↦ (betaPDFReal α β y : ℂ)) x) =
      (Ioo (0 : ℝ) 1).indicator (fun x : ℝ ↦ ((1 / ProbabilityTheory.beta α β : ℝ) : ℂ) *
        ((x : ℂ) ^ (s + (α : ℂ) - 1 - 1) * (1 - (x : ℂ)) ^ ((β : ℂ) - 1))) := by
  ext x; by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hx, indicator_of_mem (⟨hx.1.le, hx.2.le⟩ : x ∈ Icc 0 1), smul_eq_mul,
      betaPDFReal, ite_eq_left_iff.mpr fun h ↦ (h ⟨hx.1, hx.2⟩).elim]; push_cast
    rw [Complex.ofReal_cpow hx.1.le, Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]; push_cast
    rw [show (x : ℂ) ^ (s + (α : ℂ) - 1 - 1) = (x : ℂ) ^ (s - 1) * (x : ℂ) ^ ((α : ℂ) - 1) from
      by rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.1.ne')]; congr 1; ring]; ring
  · rw [indicator_of_notMem hx, smul_eq_mul]; by_cases hxc : x ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hxc, betaPDFReal, ite_eq_right_iff.mpr fun h ↦ (hx ⟨h.1, h.2⟩).elim]
      simp
    · rw [indicator_of_notMem hxc, mul_zero]

private lemma integrableOn_mellin_betaPDFReal {α β : ℝ} (hβ : 0 < β) {s : ℂ}
    (hs : 1 - α < s.re) : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) •
      (Icc (0 : ℝ) 1).indicator (fun y ↦ (betaPDFReal α β y : ℂ)) x) (Ioi 0) := by
  rw [mellinIntegrand_betaPDFReal_eq_indicator,
    integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet,
    inter_eq_left.mpr Ioo_subset_Ioi_self]
  have hconv := (Complex.betaIntegral_convergent (u := s + (α : ℂ) - 1) (v := (β : ℂ))
    (by simp; linarith) (by simp [hβ]))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hconv
  exact (hconv.mono_set Ioo_subset_Ioc_self).const_mul _

/-- Complex `MeasureTheory.mellin` transform of the Beta density on `[0, 1]`. -/
theorem mellin_indicator_Icc_betaPDFReal {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (s : ℂ) (hs : 1 - α < s.re) :
    mellin ((Icc (0 : ℝ) 1).indicator fun x ↦ (betaPDFReal α β x : ℂ)) s =
      betaMellinC α β s := by
  have hind : ((Icc (0 : ℝ) 1).indicator fun x ↦ (betaPDFReal α β x : ℂ)) =
      (Ioi (0 : ℝ)).indicator ((Icc (0 : ℝ) 1).indicator fun x ↦ (betaPDFReal α β x : ℂ)) := by
    ext x; by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]; by_cases hxc : x ∈ Icc (0 : ℝ) 1
      · rw [indicator_of_mem hxc, betaPDFReal, ite_eq_right_iff.mpr fun h ↦ (hx h.1).elim]; simp
      · rw [indicator_of_notMem hxc]
  calc mellin ((Icc (0 : ℝ) 1).indicator fun x ↦ (betaPDFReal α β x : ℂ)) s
      = ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) •
          (Icc (0 : ℝ) 1).indicator (fun y ↦ (betaPDFReal α β y : ℂ)) x := by
        conv_lhs => rw [hind]; exact TauCeti.mellin_indicator_Ioi _ le_rfl s
    _ = ((1 / ProbabilityTheory.beta α β : ℝ) : ℂ) *
          Complex.betaIntegral (s + (α : ℂ) - 1) (β : ℂ) := by
        simp_rw [mellinIntegrand_betaPDFReal_eq_indicator,
          setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
        rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le zero_le_one, Complex.betaIntegral]
    _ = betaMellinC α β s := by
        rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simp; linarith) (by simp [hβ]),
          ProbabilityTheory.beta, betaMellinC_def,
          show s + (α : ℂ) - 1 + (β : ℂ) = s + (α : ℂ) + (β : ℂ) - 1 by ring]
        push_cast; simp only [← Complex.Gamma_ofReal, Complex.ofReal_add]
        have hΓ : ∀ {x : ℝ}, 0 < x → Complex.Gamma (x : ℂ) ≠ 0 := fun hx ↦ by
          rw [Complex.Gamma_ofReal]
          exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hx).ne'
        have hΓαβ : Complex.Gamma ((α : ℂ) + (β : ℂ)) ≠ 0 :=
          Complex.ofReal_add α β ▸ hΓ (add_pos hα hβ)
        have hΓs : Complex.Gamma (s + (α : ℂ) + (β : ℂ) - 1) ≠ 0 :=
          Complex.Gamma_ne_zero fun n hn ↦ by
            have h := congrArg Complex.re hn; simp at h; linarith [Nat.cast_nonneg (α := ℝ) n]
        field_simp [hΓ hα, hΓ hβ]

/-- Complex `MeasureTheory.mellin` transform of a two-component Beta mixture on `[0, 1]`. -/
theorem mellin_indicator_Icc_twoBetaMixture {π a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (s : ℂ) (hs₁ : 1 - a₁ < s.re) (hs₂ : 1 - a₂ < s.re) :
    mellin ((Icc (0 : ℝ) 1).indicator fun x ↦ (twoBetaMixture π a₁ b₁ a₂ b₂ x : ℂ)) s =
      twoBetaMixtureMellinC π a₁ b₁ a₂ b₂ s := by
  have hi1 : Integrable (fun x : ℝ ↦ (π : ℂ) • ((x : ℂ) ^ (s - 1) • (Icc (0 : ℝ) 1).indicator
      (fun y ↦ (betaPDFReal a₁ b₁ y : ℂ)) x)) (volume.restrict (Ioi 0)) :=
    (integrableOn_mellin_betaPDFReal hb₁ hs₁).smul (π : ℂ)
  have hi2 : Integrable (fun x : ℝ ↦ ((1 - π : ℝ) : ℂ) • ((x : ℂ) ^ (s - 1) •
      (Icc (0 : ℝ) 1).indicator (fun y ↦ (betaPDFReal a₂ b₂ y : ℂ)) x))
      (volume.restrict (Ioi 0)) :=
    (integrableOn_mellin_betaPDFReal hb₂ hs₂).smul ((1 - π : ℝ) : ℂ)
  have hfun : (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • (Icc (0 : ℝ) 1).indicator
      (fun y ↦ (twoBetaMixture π a₁ b₁ a₂ b₂ y : ℂ)) x) = fun x : ℝ ↦
      (π : ℂ) • ((x : ℂ) ^ (s - 1) • (Icc (0 : ℝ) 1).indicator
        (fun y ↦ (betaPDFReal a₁ b₁ y : ℂ)) x) + ((1 - π : ℝ) : ℂ) • ((x : ℂ) ^ (s - 1) •
          (Icc (0 : ℝ) 1).indicator (fun y ↦ (betaPDFReal a₂ b₂ y : ℂ)) x) := by
    ext x; by_cases hx : x ∈ Icc (0 : ℝ) 1
    · simp only [indicator_of_mem hx, smul_eq_mul, twoBetaMixture_apply]; push_cast; ring
    · simp [indicator_of_notMem hx]
  rw [mellin, hfun, integral_add hi1 hi2, integral_smul, integral_smul, smul_eq_mul,
    smul_eq_mul, ← mellin, ← mellin, mellin_indicator_Icc_betaPDFReal ha₁ hb₁ s hs₁,
    mellin_indicator_Icc_betaPDFReal ha₂ hb₂ s hs₂, twoBetaMixtureMellinC_def]

end MellinTransform

/-! ### Analytic continuation and Identity Theorem transfer -/

section AnalyticContinuation

/-- Real pole lattice $\{1 - \alpha - k \mid k \in \mathbb{N}\}$ of `betaMellin α β`. -/
def realPoleSet (α : ℝ) : Set ℝ := {t : ℝ | ∃ k : ℕ, t = 1 - α - (k : ℝ)}
theorem realPoleSet_def (α : ℝ) :
    realPoleSet α = {t : ℝ | ∃ k : ℕ, t = 1 - α - (k : ℝ)} := by rfl
theorem mem_realPoleSet_iff {α t : ℝ} :
    t ∈ realPoleSet α ↔ ∃ k : ℕ, t = 1 - α - (k : ℝ) := by rfl

private lemma le_one_sub_of_mem_realPoleSet {α t : ℝ} (ht : t ∈ realPoleSet α) : t ≤ 1 - α := by
  rcases ht with ⟨k, rfl⟩; linarith [Nat.cast_nonneg (α := ℝ) k]

/-- `betaMellinC α β` is complex-analytic off `realPoleSet α`. -/
theorem analyticOnNhd_betaMellinC (α β : ℝ) :
    AnalyticOnNhd ℂ (betaMellinC α β) (Complex.ofReal '' realPoleSet α)ᶜ := by
  rw [show betaMellinC α β = fun s : ℂ ↦ Complex.Gamma (s + (α : ℂ) - 1) *
      (Complex.Gamma (s + (α : ℂ) + (β : ℂ) - 1))⁻¹ *
      (Complex.Gamma ((α : ℂ) + (β : ℂ)) / Complex.Gamma (α : ℂ)) by
    ext s; rw [betaMellinC_def, div_eq_mul_inv, mul_inv]; ring]
  intro s hs
  have hne : ∀ k : ℕ, s + (α : ℂ) - 1 ≠ -(k : ℂ) := fun k hk ↦ hs
    ⟨1 - α - (k : ℝ), ⟨k, rfl⟩, by push_cast; linear_combination -hk⟩
  exact ((AnalyticAt.comp (g := Complex.Gamma) (f := fun z : ℂ ↦ z + (α : ℂ) - 1)
    (Complex.analyticAt_Gamma hne) (by fun_prop)).mul
    ((Complex.differentiable_one_div_Gamma.analyticAt _).comp
      (by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ z + (α : ℂ) + (β : ℂ) - 1) s))).mul
    analyticAt_const

/-- `twoBetaMixtureMellinC` is complex-analytic off any set containing both pole lattices. -/
theorem analyticOnNhd_twoBetaMixtureMellinC {P : Set ℝ} (π a₁ b₁ a₂ b₂ : ℝ)
    (hP : realPoleSet a₁ ∪ realPoleSet a₂ ⊆ P) :
    AnalyticOnNhd ℂ (twoBetaMixtureMellinC π a₁ b₁ a₂ b₂) (Complex.ofReal '' P)ᶜ := by
  rw [show twoBetaMixtureMellinC π a₁ b₁ a₂ b₂ = fun s : ℂ ↦
      (π : ℂ) * betaMellinC a₁ b₁ s + ((1 - π : ℝ) : ℂ) * betaMellinC a₂ b₂ s from
    funext (twoBetaMixtureMellinC_def π a₁ b₁ a₂ b₂)]
  exact (analyticOnNhd_const.mul ((analyticOnNhd_betaMellinC a₁ b₁).mono
      (compl_subset_compl.mpr (image_mono (subset_union_left.trans hP))))).add
    (analyticOnNhd_const.mul ((analyticOnNhd_betaMellinC a₂ b₂).mono
      (compl_subset_compl.mpr (image_mono (subset_union_right.trans hP)))))

/-- Complement in $\mathbb{C}$ of the real image of a proper subset `P ⊂ ℝ` is preconnected. -/
theorem isPreconnected_compl_ofReal_image {P : Set ℝ} (hP : ∃ x₀ : ℝ, x₀ ∉ P) :
    IsPreconnected (Complex.ofReal '' P)ᶜ := by
  rcases hP with ⟨x₀, hx₀⟩
  let V : ℝ → Set ℂ := fun r ↦ {z : ℂ | z.re = r}
  have hV : ∀ r : ℝ, IsPreconnected (V r) := fun r ↦ by
    rw [show V r = {z : ℂ | z.re ≤ r} ∩ {z : ℂ | r ≤ z.re} by ext z; simp [V, le_antisymm_iff]]
    exact ((convex_halfSpace_re_le r).inter (convex_halfSpace_re_ge r)).isPreconnected
  let W : Set ℂ := ({z : ℂ | 0 < z.im} ∪ V x₀) ∪ {z : ℂ | z.im < 0}
  have hW : IsPreconnected W :=
    ((convex_halfSpace_im_gt 0).isPreconnected.union ((x₀ : ℂ) + Complex.I)
      (by simp) (by simp [V]) (hV x₀)).union ((x₀ : ℂ) - Complex.I)
      (Or.inr (by simp [V])) (by simp) (convex_halfSpace_im_lt 0).isPreconnected
  have hc_eq : ⋃₀ ((fun r : ℝ ↦ W ∪ V r) '' Pᶜ) = (Complex.ofReal '' P)ᶜ := by
    ext z; constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, hz⟩ ⟨t, ht, rfl⟩
      rcases hz with ((hzp | hzx) | hzn) | hzr
      exacts [absurd hzp (by simp), hx₀ (by simpa [V] using hzx ▸ ht),
        absurd hzn (by simp), hr (by simpa [V] using hzr ▸ ht)]
    · intro hz; rcases lt_trichotomy z.im 0 with him | him | him
      · exact ⟨W ∪ V x₀, ⟨x₀, hx₀, rfl⟩, Or.inl (Or.inr him)⟩
      · exact ⟨W ∪ V z.re, ⟨z.re, fun hm ↦ hz ⟨z.re, hm, Complex.ext rfl him.symm⟩, rfl⟩,
          Or.inr rfl⟩
      · exact ⟨W ∪ V x₀, ⟨x₀, hx₀, rfl⟩, Or.inl (Or.inl (Or.inl him))⟩
  rw [← hc_eq]
  exact isPreconnected_sUnion ((x₀ : ℂ) + Complex.I) _
    (fun _ ⟨_, _, h⟩ ↦ h ▸ Or.inl (Or.inl (Or.inl (show 0 < ((x₀ : ℂ) + Complex.I).im by simp))))
    (fun _ ⟨r, _, h⟩ ↦ h ▸ hW.union ((r : ℂ) + Complex.I)
      (Or.inl (Or.inl (show 0 < ((r : ℂ) + Complex.I).im by simp))) (by simp [V]) (hV r))

/-- Density equality on $(0, 1)$ implies equality of complex Mellin transforms away from the
combined pole set. -/
theorem twoBetaMixtureMellinC_eqOn_of_density_eqOn
    {π a₁ b₁ a₂ b₂ π' a₁' b₁' a₂' b₂' : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha₁' : 0 < a₁') (hb₁' : 0 < b₁') (ha₂' : 0 < a₂') (hb₂' : 0 < b₂')
    (heq : ∀ x ∈ Ioo (0 : ℝ) 1,
      twoBetaMixture π a₁ b₁ a₂ b₂ x = twoBetaMixture π' a₁' b₁' a₂' b₂' x) :
    EqOn (twoBetaMixtureMellinC π a₁ b₁ a₂ b₂)
      (twoBetaMixtureMellinC π' a₁' b₁' a₂' b₂')
      (Complex.ofReal '' (realPoleSet a₁ ∪ realPoleSet a₂ ∪
        realPoleSet a₁' ∪ realPoleSet a₂'))ᶜ := by
  let P : Set ℝ := realPoleSet a₁ ∪ realPoleSet a₂ ∪ realPoleSet a₁' ∪ realPoleSet a₂'
  let M : ℝ := max (max (1 - a₁) (1 - a₂)) (max (1 - a₁') (1 - a₂'))
  have hx₀ : M + 1 ∉ P := by
    rintro (((ht | ht) | ht) | ht) <;>
      linarith [le_one_sub_of_mem_realPoleSet ht, le_max_left (1 - a₁) (1 - a₂),
        le_max_right (1 - a₁) (1 - a₂), le_max_left (1 - a₁') (1 - a₂'),
        le_max_right (1 - a₁') (1 - a₂'), le_max_left (max (1 - a₁) (1 - a₂))
        (max (1 - a₁') (1 - a₂')), le_max_right (max (1 - a₁) (1 - a₂))
        (max (1 - a₁') (1 - a₂'))]
  let z₀ : ℂ := ((M + 1 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ (Complex.ofReal '' P)ᶜ := fun ⟨t, ht, htz⟩ ↦
    hx₀ ((by simpa [z₀] using congrArg Complex.re htz : t = M + 1) ▸ ht)
  have hdens : ∀ x : ℝ, twoBetaMixture π a₁ b₁ a₂ b₂ x = twoBetaMixture π' a₁' b₁' a₂' b₂' x :=
    fun x ↦ if hx : x ∈ Ioo (0 : ℝ) 1 then heq x hx else by
      have hz : ∀ a b, betaPDFReal a b x = 0 := fun a b ↦ by
        rw [betaPDFReal, ite_eq_right_iff.mpr fun h ↦ (hx ⟨h.1, h.2⟩).elim]
      simp [twoBetaMixture_apply, hz]
  have hev : ∀ᶠ z in 𝓝[≠] z₀,
      twoBetaMixtureMellinC π a₁ b₁ a₂ b₂ z = twoBetaMixtureMellinC π' a₁' b₁' a₂' b₂' z := by
    filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const
      Complex.continuous_re).mem_nhds (show M < z₀.re by simp [z₀]))] with z (hz : M < z.re)
    rw [← mellin_indicator_Icc_twoBetaMixture ha₁ hb₁ ha₂ hb₂ z
        (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hz)
        (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hz),
      ← mellin_indicator_Icc_twoBetaMixture ha₁' hb₁' ha₂' hb₂' z
        (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hz)
        (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hz)]
    simp_rw [hdens]
  have haL : AnalyticOnNhd ℂ (twoBetaMixtureMellinC π a₁ b₁ a₂ b₂) (Complex.ofReal '' P)ᶜ :=
    analyticOnNhd_twoBetaMixtureMellinC π a₁ b₁ a₂ b₂
      (union_subset (subset_union_left.trans (subset_union_left.trans subset_union_left))
        (subset_union_right.trans (subset_union_left.trans subset_union_left)))
  have haR : AnalyticOnNhd ℂ (twoBetaMixtureMellinC π' a₁' b₁' a₂' b₂') (Complex.ofReal '' P)ᶜ :=
    analyticOnNhd_twoBetaMixtureMellinC π' a₁' b₁' a₂' b₂'
      (union_subset (subset_union_right.trans subset_union_left) subset_union_right)
  exact haL.eqOn_of_preconnected_of_frequently_eq haR
    (isPreconnected_compl_ofReal_image ⟨M + 1, hx₀⟩) hz₀ hev.frequently

private lemma eventually_notMem_realPoleSet_nhdsGT_single (α t₀ : ℝ) :
    ∀ᶠ t in 𝓝[>] t₀, t ∉ realPoleSet α := by
  let N : ℕ := Nat.ceil (max 0 (1 - α - t₀)) + 1
  let s : Finset ℝ := ((Finset.range N).image fun k : ℕ ↦ 1 - α - (k : ℝ)).filter (t₀ < ·)
  have hmem : ∀ t, t₀ < t → t ∈ realPoleSet α → t ∈ s := by
    rintro t ht0 ⟨k, htk⟩
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, htk.symm⟩, ht0⟩
    by_contra hnot
    have h1 : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.not_lt.mp hnot
    push_cast [N] at h1
    linarith [le_max_right (0 : ℝ) (1 - α - t₀), Nat.le_ceil (max 0 (1 - α - t₀))]
  by_cases hs : s.Nonempty
  · filter_upwards [Ioo_mem_nhdsGT (Finset.mem_filter.mp (s.min'_mem hs)).2] with t ⟨ht0, htu⟩ ht
    exact absurd (s.min'_le t (hmem t ht0 ht)) (not_le_of_gt htu)
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    filter_upwards [Ioo_mem_nhdsGT (lt_add_one t₀)] with t ⟨ht0, _⟩ ht
    exact absurd (hs ▸ hmem t ht0 ht) (Finset.notMem_empty t)

/-- A right neighborhood of any $t_0 \in \mathbb{R}$ avoids finitely many pole lattices. -/
theorem eventually_notMem_realPoleSet_nhdsGT (S : Finset ℝ) (t₀ : ℝ) :
    ∀ᶠ t in 𝓝[>] t₀, ∀ α ∈ S, t ∉ realPoleSet α := by
  induction S using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun _ _ h ↦ (Finset.notMem_empty _ h).elim
  | insert a S _ ih =>
    filter_upwards [eventually_notMem_realPoleSet_nhdsGT_single a t₀, ih] with t ha hS α hm
    rcases Finset.mem_insert.mp hm with rfl | hm'; exacts [ha, hS α hm']

/-- Density equality on $(0, 1)$ implies equality of real Mellin transforms on a right
neighborhood of every $t_0 \in \mathbb{R}$. -/
theorem eventuallyEq_twoBetaMixtureMellin_nhdsGT {π a₁ b₁ a₂ b₂ π' a₁' b₁' a₂' b₂' : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha₁' : 0 < a₁') (hb₁' : 0 < b₁') (ha₂' : 0 < a₂') (hb₂' : 0 < b₂')
    (heq : ∀ x ∈ Ioo (0 : ℝ) 1,
      twoBetaMixture π a₁ b₁ a₂ b₂ x = twoBetaMixture π' a₁' b₁' a₂' b₂' x) (t₀ : ℝ) :
    twoBetaMixtureMellin π a₁ b₁ a₂ b₂ =ᶠ[𝓝[>] t₀]
      twoBetaMixtureMellin π' a₁' b₁' a₂' b₂' := by
  have heqC := twoBetaMixtureMellinC_eqOn_of_density_eqOn ha₁ hb₁ ha₂ hb₂ ha₁' hb₁' ha₂' hb₂' heq
  filter_upwards [eventually_notMem_realPoleSet_nhdsGT {a₁, a₂, a₁', a₂'} t₀] with t ht
  have htP : (t : ℂ) ∈ (Complex.ofReal '' (realPoleSet a₁ ∪ realPoleSet a₂ ∪
      realPoleSet a₁' ∪ realPoleSet a₂'))ᶜ := by
    rintro ⟨r, hr, hrt⟩; rw [Complex.ofReal_inj.mp hrt] at hr
    rcases hr with ((hr | hr) | hr) | hr
    exacts [ht a₁ (by simp) hr, ht a₂ (by simp) hr, ht a₁' (by simp) hr, ht a₂' (by simp) hr]
  rw [← Complex.ofReal_inj, ← twoBetaMixtureMellinC_ofReal, ← twoBetaMixtureMellinC_ofReal]
  exact heqC htP

end AnalyticContinuation

/-! ### Singularity sets, rational reduction, and residue recovery -/

section SingularitiesAndResidues

/-- Rational Gamma quotient reduction when $\beta = m \in \mathbb{N}$. -/
theorem gamma_div_gamma_add_nat {z : ℝ} (m : ℕ) (hz0 : Real.Gamma z ≠ 0)
    (hz : ∀ j < m, z + (j : ℝ) ≠ 0) :
    Real.Gamma z / Real.Gamma (z + (m : ℝ)) = 1 / ∏ j ∈ Finset.range m, (z + (j : ℝ)) := by
  induction m with
  | zero => simp [hz0]
  | succ m ih =>
    rw [Finset.prod_range_succ, Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one (hz m (Nat.lt_succ_self m)), mul_comm (z + (m : ℝ)), ← div_div,
      ih fun j hj ↦ hz j (Nat.lt_succ_of_lt hj), div_div]

/-- Singularity set $S_{\alpha, \beta}$ of `betaMellin α β`. -/
def betaMellinSingularities (α β : ℝ) : Set ℝ :=
  {t : ℝ | ∃ k : ℕ, t = 1 - α - (k : ℝ) ∧ (∀ m : ℕ, 0 < m → β = (m : ℝ) → k < m)}
theorem betaMellinSingularities_def (α β : ℝ) : betaMellinSingularities α β =
    {t : ℝ | ∃ k : ℕ, t = 1 - α - (k : ℝ) ∧ (∀ m : ℕ, 0 < m → β = (m : ℝ) → k < m)} := by rfl
theorem mem_betaMellinSingularities_iff {α β t : ℝ} : t ∈ betaMellinSingularities α β ↔
    ∃ k : ℕ, t = 1 - α - (k : ℝ) ∧ (∀ m : ℕ, 0 < m → β = (m : ℝ) → k < m) := by rfl

/-- Singularity set when $\beta \notin \mathbb{Z}_{>0}$. -/
theorem betaMellinSingularities_of_not_pos_nat {α β : ℝ} (hβ : ∀ m : ℕ, 0 < m → β ≠ (m : ℝ)) :
    betaMellinSingularities α β = {t : ℝ | ∃ k : ℕ, t = 1 - α - (k : ℝ)} := by
  ext t; simp only [mem_betaMellinSingularities_iff, mem_ofPred]
  exact ⟨fun ⟨k, hk, _⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk, fun m hm h ↦ (hβ m hm h).elim⟩⟩

/-- Singularity set when $\beta = m \in \mathbb{Z}_{>0}$. -/
theorem betaMellinSingularities_natCast (α : ℝ) {m : ℕ} (hm : 0 < m) :
    betaMellinSingularities α (m : ℝ) = {t : ℝ | ∃ k < m, t = 1 - α - (k : ℝ)} := by
  ext t; simp only [mem_betaMellinSingularities_iff, mem_ofPred]
  exact ⟨fun ⟨k, hk, hlt⟩ ↦ ⟨k, hlt m hm rfl, hk⟩,
    fun ⟨k, hkm, hk⟩ ↦ ⟨k, hk, fun _ _ hm' ↦ Nat.cast_injective hm' ▸ hkm⟩⟩

/-- When $\beta = m \in \mathbb{Z}_{>0}$, $|S_{\alpha, \beta}| = m$. -/
theorem ncard_betaMellinSingularities_natCast (α : ℝ) {m : ℕ} (hm : 0 < m) :
    (betaMellinSingularities α (m : ℝ)).ncard = m := by
  rw [betaMellinSingularities_natCast α hm, show {t : ℝ | ∃ k < m, t = 1 - α - (k : ℝ)} =
      (fun k : ℕ ↦ 1 - α - (k : ℝ)) '' ↑(Finset.range m) by ext t; simp [eq_comm],
    Set.ncard_image_of_injective _ fun a b h ↦ Nat.cast_injective (by linarith : (a : ℝ) = b),
    Set.ncard_coe_finset, Finset.card_range]

/-- $1 - \alpha$ is the greatest element of $S_{\alpha, \beta}$. -/
theorem isGreatest_betaMellinSingularities (α β : ℝ) :
    IsGreatest (betaMellinSingularities α β) (1 - α) :=
  ⟨⟨0, by simp, fun _ hm _ ↦ hm⟩, fun _ ⟨k, hk, _⟩ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]⟩

/-- When $a_1 - a_2 \notin \mathbb{Z}$, $S_{a_1, b_1}$ and $S_{a_2, b_2}$ are disjoint. -/
theorem disjoint_betaMellinSingularities {a₁ b₁ a₂ b₂ : ℝ} (h : ∀ m : ℤ, a₁ - a₂ ≠ (m : ℝ)) :
    Disjoint (betaMellinSingularities a₁ b₁) (betaMellinSingularities a₂ b₂) :=
  Set.disjoint_left.mpr fun _ ⟨k₁, h1, _⟩ ⟨k₂, h2, _⟩ ↦
    h ((k₂ : ℤ) - (k₁ : ℤ)) (by push_cast; linarith)

/-- For $a_1 \le a_2$, $\max(S_{a_1, b_1} \cup S_{a_2, b_2}) = 1 - a_1$. -/
theorem isGreatest_union_betaMellinSingularities {a₁ b₁ a₂ b₂ : ℝ} (ha : a₁ ≤ a₂) :
    IsGreatest (betaMellinSingularities a₁ b₁ ∪ betaMellinSingularities a₂ b₂) (1 - a₁) := by
  have hg1 := isGreatest_betaMellinSingularities a₁ b₁
  exact ⟨Or.inl hg1.1, fun _ ht ↦ ht.elim (hg1.2 ·)
    fun h2 ↦ by linarith [(isGreatest_betaMellinSingularities a₂ b₂).2 h2]⟩

/-- When $a_1 - a_2 \notin \mathbb{Z}$,
$\max((S_{a_1, b_1} \cup S_{a_2, b_2}) \setminus S_{a_1, b_1}) = 1 - a_2$. -/
theorem isGreatest_sdiff_betaMellinSingularities {a₁ b₁ a₂ b₂ : ℝ}
    (h : ∀ m : ℤ, a₁ - a₂ ≠ (m : ℝ)) :
    IsGreatest ((betaMellinSingularities a₁ b₁ ∪ betaMellinSingularities a₂ b₂) \
      betaMellinSingularities a₁ b₁) (1 - a₂) := by
  rw [union_sdiff_left, (disjoint_betaMellinSingularities (b₁ := b₁) (b₂ := b₂) h).sdiff_eq_right]
  exact isGreatest_betaMellinSingularities a₂ b₂

/-- Recovery of $\pi$ from evaluating $F(x)$ where $f(x; a_1, b_1) \ne f(x; a_2, b_2)$. -/
theorem recoverPiFromDensity (π a₁ b₁ a₂ b₂ x : ℝ)
    (hne : betaPDFReal a₁ b₁ x ≠ betaPDFReal a₂ b₂ x) :
    (twoBetaMixture π a₁ b₁ a₂ b₂ x - betaPDFReal a₂ b₂ x) /
      (betaPDFReal a₁ b₁ x - betaPDFReal a₂ b₂ x) = π := by
  rw [twoBetaMixture_apply, show π * betaPDFReal a₁ b₁ x + (1 - π) * betaPDFReal a₂ b₂ x -
      betaPDFReal a₂ b₂ x = π * (betaPDFReal a₁ b₁ x - betaPDFReal a₂ b₂ x) by ring,
    mul_div_cancel_right₀ π (sub_ne_zero.mpr hne)]

/-- Sequence of pole locations $t_n = 1 - a - n$ of $m_{a, b}(t)$. -/
def mellinPoleSeq (a : ℝ) (n : ℕ) : ℝ := 1 - a - (n : ℝ)
theorem mellinPoleSeq_def (a : ℝ) (n : ℕ) : mellinPoleSeq a n = 1 - a - (n : ℝ) := by rfl
@[simp, grind =] theorem mellinPoleSeq_zero (a : ℝ) : mellinPoleSeq a 0 = 1 - a := by
  simp [mellinPoleSeq_def]
@[simp, grind =] theorem mellinPoleSeq_one (a : ℝ) : mellinPoleSeq a 1 = -a := by
  simp [mellinPoleSeq_def]
theorem mellinPoleSeq_mem_realPoleSet (a : ℝ) (n : ℕ) : mellinPoleSeq a n ∈ realPoleSet a :=
  ⟨n, mellinPoleSeq_def a n⟩
theorem mellinPoleSeq_notMem_realPoleSet_of_sub_notMem_int {a₁ a₂ : ℝ}
    (h : ∀ m : ℤ, a₁ - a₂ ≠ (m : ℝ)) (n : ℕ) : mellinPoleSeq a₁ n ∉ realPoleSet a₂ := by
  rintro ⟨m, hm⟩; rw [mellinPoleSeq_def] at hm
  exact h ((m : ℤ) - (n : ℤ)) (by push_cast; linarith)

/-- Away from `realPoleSet α`, `betaMellin α β` is continuous. -/
theorem betaMellin_continuousAt_of_notMem {α β t₀ : ℝ} (ht₀ : t₀ ∉ realPoleSet α) :
    ContinuousAt (betaMellin α β) t₀ := by
  rw [show betaMellin α β = fun t : ℝ ↦ Real.Gamma (t + α - 1) *
      (Real.Gamma (t + α + β - 1))⁻¹ * (Real.Gamma (α + β) / Real.Gamma α) by
    ext t; rw [betaMellin_def, div_eq_mul_inv, mul_inv]; ring]
  exact (((Real.differentiableAt_Gamma fun m hm ↦ ht₀ ⟨m, by linarith⟩).continuousAt.comp
      (by fun_prop : Continuous fun t : ℝ ↦ t + α - 1).continuousAt).mul
    (Real.continuous_inv_Gamma.comp (by fun_prop : Continuous fun t : ℝ ↦
      t + α + β - 1)).continuousAt).mul continuousAt_const

/-- Away from `realPoleSet α`, $(t - t_0) m_{\alpha, \beta}(t) \to 0$ as $t \to t_0^+$. -/
theorem tendsto_sub_mul_betaMellin_eq_zero_of_notMem {α β t₀ : ℝ} (ht₀ : t₀ ∉ realPoleSet α) :
    Tendsto (fun t : ℝ ↦ (t - t₀) * betaMellin α β t) (𝓝[>] t₀) (𝓝 0) := by
  have hsub : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝[>] t₀) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun t : ℝ ↦ t - t₀).tendsto t₀).mono_left
      (nhdsWithin_le_nhds (s := Ioi t₀))
  simpa only [zero_mul] using hsub.mul
    ((betaMellin_continuousAt_of_notMem (β := β) ht₀).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi t₀)))

/-- Non-vanishing residue limit forces $t_0 \in \mathrm{realPoleSet}(\alpha)$. -/
theorem mem_realPoleSet_of_tendsto_sub_mul_ne_zero {α β t₀ : ℝ}
    (h : ¬ Tendsto (fun t : ℝ ↦ (t - t₀) * betaMellin α β t) (𝓝[>] t₀) (𝓝 0)) :
    t₀ ∈ realPoleSet α := by
  by_contra ht₀; exact h (tendsto_sub_mul_betaMellin_eq_zero_of_notMem ht₀)

/-- Closed-form residue $R_n$ of $M_F(t)$ at $t_n = 1 - a - n$. -/
noncomputable def mellinResidueValue (π a b : ℝ) (n : ℕ) : ℝ :=
  (π * Real.Gamma (a + b) / Real.Gamma a) * (1 / Real.Gamma (-(n : ℝ) + b)) *
    ((-1 : ℝ) ^ n / (n.factorial : ℝ))
theorem mellinResidueValue_def (π a b : ℝ) (n : ℕ) : mellinResidueValue π a b n =
    (π * Real.Gamma (a + b) / Real.Gamma a) * (1 / Real.Gamma (-(n : ℝ) + b)) *
      ((-1 : ℝ) ^ n / (n.factorial : ℝ)) := by rfl

/-- Single-component residue limit at $t_n = 1 - a - n$ using Lemma 1. -/
theorem tendsto_sub_mul_betaMellin (a b : ℝ) (n : ℕ) :
    Tendsto (fun t : ℝ ↦ (t - mellinPoleSeq a n) * betaMellin a b t)
      (𝓝[>] (mellinPoleSeq a n))
      (𝓝 ((Real.Gamma (a + b) / Real.Gamma a) * (1 / Real.Gamma (-(n : ℝ) + b)) *
        ((-1 : ℝ) ^ n / (n.factorial : ℝ)))) := by
  have hshift : Tendsto (fun t : ℝ ↦ t - mellinPoleSeq a n)
      (𝓝[>] (mellinPoleSeq a n)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      ((by fun_prop : Continuous fun t : ℝ ↦ t - mellinPoleSeq a n).tendsto
        (mellinPoleSeq a n)).mono_left (nhdsWithin_le_nhds (s := Ioi (mellinPoleSeq a n))),
      by filter_upwards [self_mem_nhdsWithin] with t (ht : mellinPoleSeq a n < t)
         exact sub_pos.mpr ht⟩
  have hinv : Tendsto (fun t : ℝ ↦ 1 / Real.Gamma (t + a + b - 1))
      (𝓝[>] (mellinPoleSeq a n)) (𝓝 (1 / Real.Gamma (-(n : ℝ) + b))) := by
    have heq : mellinPoleSeq a n + a + b - 1 = -(n : ℝ) + b := by rw [mellinPoleSeq_def]; ring
    simpa [Function.comp_def, one_div, heq] using ((Real.continuous_inv_Gamma.comp
      (by fun_prop : Continuous fun t : ℝ ↦ t + a + b - 1)).tendsto
      (mellinPoleSeq a n)).mono_left (nhdsWithin_le_nhds (s := Ioi (mellinPoleSeq a n)))
  refine ((tendsto_const_nhds (x := Real.Gamma (a + b) / Real.Gamma a)).mul hinv |>.mul
    ((tendsto_mul_gamma_neg_add n).comp hshift)).congr fun t ↦ ?_
  dsimp only [Function.comp_def]; rw [betaMellin_def]
  rw [show -(n : ℝ) + (t - mellinPoleSeq a n) = t + a - 1 by rw [mellinPoleSeq_def]; ring]; ring

/-- Mixture residue limit at $t_n$ when $a_1 - a_2 \notin \mathbb{Z}$. -/
theorem tendsto_sub_mul_twoBetaMixtureMellin (π a₁ b₁ a₂ b₂ : ℝ) (n : ℕ)
    (ha : ∀ m : ℤ, a₁ - a₂ ≠ (m : ℝ)) :
    Tendsto (fun t : ℝ ↦ (t - mellinPoleSeq a₁ n) * twoBetaMixtureMellin π a₁ b₁ a₂ b₂ t)
      (𝓝[>] (mellinPoleSeq a₁ n)) (𝓝 (mellinResidueValue π a₁ b₁ n)) := by
  have hsum := ((tendsto_sub_mul_betaMellin a₁ b₁ n).const_mul π).add
    ((tendsto_sub_mul_betaMellin_eq_zero_of_notMem (β := b₂)
      (mellinPoleSeq_notMem_realPoleSet_of_sub_notMem_int ha n)).const_mul (1 - π))
  simp only [mul_zero, add_zero] at hsum
  exact (hsum.congr fun _ ↦ by rw [twoBetaMixtureMellin_def]; ring).trans_eq
    (congrArg 𝓝 (by rw [mellinResidueValue_def]; ring))

/-- Evaluation of $R_0 = \frac{\pi \Gamma(a_1 + b_1)}{\Gamma(a_1)\Gamma(b_1)}$. -/
theorem mellinResidueValue_zero (π a₁ b₁ : ℝ) : mellinResidueValue π a₁ b₁ 0 =
    π * Real.Gamma (a₁ + b₁) / (Real.Gamma a₁ * Real.Gamma b₁) := by
  simp only [mellinResidueValue_def, Nat.cast_zero, neg_zero, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, mul_one]; ring

/-- Positivity of $R_0$ for $\pi, a, b > 0$. -/
theorem mellinResidueValue_zero_pos {π a b : ℝ} (hπ : 0 < π) (ha : 0 < a) (hb : 0 < b) :
    0 < mellinResidueValue π a b 0 := by
  rw [mellinResidueValue_zero]; exact div_pos (mul_pos hπ (Real.Gamma_pos_of_pos (add_pos ha hb)))
    (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))

/-- Evaluation of $R_1 = -\frac{\pi (b_1 - 1) \Gamma(a_1 + b_1)}{\Gamma(a_1)\Gamma(b_1)}$. -/
theorem mellinResidueValue_one (π a₁ b₁ : ℝ) : mellinResidueValue π a₁ b₁ 1 =
    -(π * (b₁ - 1) * Real.Gamma (a₁ + b₁)) / (Real.Gamma a₁ * Real.Gamma b₁) := by
  simp only [mellinResidueValue_def, Nat.cast_one, pow_one, Nat.factorial_one, div_one,
    show (-1 : ℝ) + b₁ = b₁ - 1 by ring]
  by_cases hb1 : b₁ - 1 = 0
  · simp [hb1, Real.Gamma_zero]
  · rw [show Real.Gamma b₁ = (b₁ - 1) * Real.Gamma (b₁ - 1) by simpa using Real.Gamma_add_one hb1]
    field_simp [hb1]

/-- Ratio identity $R_1 / R_0 = -(b_1 - 1)$. -/
theorem mellinResidueValue_one_div_zero {π a₁ b₁ : ℝ} (hπ : π ≠ 0) (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) :
    mellinResidueValue π a₁ b₁ 1 / mellinResidueValue π a₁ b₁ 0 = -(b₁ - 1) := by
  rw [mellinResidueValue_one, mellinResidueValue_zero]
  field_simp [(Real.Gamma_pos_of_pos ha₁).ne', (Real.Gamma_pos_of_pos hb₁).ne',
    (Real.Gamma_pos_of_pos (add_pos ha₁ hb₁)).ne']

/-- Recovery formula $b_1 = 1 - R_1 / R_0$. -/
theorem recoverB_from_mellinResidueValue {π a₁ b₁ : ℝ}
    (hπ : π ≠ 0) (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) :
    1 - mellinResidueValue π a₁ b₁ 1 / mellinResidueValue π a₁ b₁ 0 = b₁ := by
  rw [mellinResidueValue_one_div_zero hπ ha₁ hb₁]; ring

/-- Recovery formula $\pi = R_0 \frac{\Gamma(a_1)\Gamma(b_1)}{\Gamma(a_1 + b_1)}$. -/
theorem recoverPi_from_mellinResidueValue {π a₁ b₁ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) :
    mellinResidueValue π a₁ b₁ 0 *
      (Real.Gamma a₁ * Real.Gamma b₁ / Real.Gamma (a₁ + b₁)) = π := by
  rw [mellinResidueValue_zero]
  field_simp [(Real.Gamma_pos_of_pos ha₁).ne', (Real.Gamma_pos_of_pos hb₁).ne',
    (Real.Gamma_pos_of_pos (add_pos ha₁ hb₁)).ne']

end SingularitiesAndResidues

end Papers.arxiv_2509_08926
