module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuntong Gu, Xiangming meng, Zhiyuan Lin,
   Sheng Wu, Linling Kuang, "Generative Spectrum Cartography: Unified Reconstruction and Active
   Sensing via Diffusion Models", arXiv:2512.20108 (v2), https://arxiv.org/abs/2512.20108v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import TauCeti.Probability.Distributions.Gaussian.Basic

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Scalar Extended-Real Quantization and Gaussian Interval Likelihood

This module formalizes the scalar standard normal PDF/CDF extensions on `[-\infty, +\infty]`,
standardized quantization bounds, extended-real scalar quantization operator ($-\infty = \tau_0 <
\tau_1 < \cdots < \tau_B = +\infty$), and coordinate Gaussian interval likelihood from
Sections II-A2, III, and Appendix B of *Generative Spectrum Cartography: Unified Reconstruction and
Active Sensing via Diffusion Models* (`arXiv:2512.20108v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_20108.stdNormalPDF`, `stdNormalPDFEReal`, `stdNormalCDF`,
  `stdNormalCDFEReal`, `quantStdBound`: standard normal PDF/CDF and extended-real boundary maps.
* `Papers.arxiv_2512_20108.inQuantBin`, `scalarQuantize`, `measurable_scalarQuantize`,
  `quantizedCoordLikelihood`: scalar quantization bins, quantization rule, and Gaussian interval
  likelihood.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Papers.arxiv_2512_20108

open scoped Papers.arxiv_2512_20108

/-! ### Scalar standard normal extensions and quantization interval likelihood -/

/-- The standard normal probability density function
$\phi(z) = \frac{1}{\sqrt{2\pi}} e^{-z^2 / 2}$. -/
def stdNormalPDF (z : ℝ) : ℝ := ProbabilityTheory.gaussianPDFReal 0 1 z

theorem stdNormalPDF_eq : stdNormalPDF = ProbabilityTheory.gaussianPDFReal 0 1 := by rfl

theorem stdNormalPDF_def (z : ℝ) : stdNormalPDF z = ProbabilityTheory.gaussianPDFReal 0 1 z := by
  rfl

/-- The standard normal cumulative distribution function
$\Phi(z) = \int_{-\infty}^z \phi(t)\,dt$. -/
def stdNormalCDF (z : ℝ) : ℝ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z

theorem stdNormalCDF_eq :
    stdNormalCDF = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) := by rfl

theorem stdNormalCDF_def (z : ℝ) :
    stdNormalCDF z = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z := by rfl

@[simp]
theorem stdNormalPDF_nonneg (z : ℝ) : 0 ≤ stdNormalPDF z :=
  ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z

theorem stdNormalPDF_pos (z : ℝ) : 0 < stdNormalPDF z :=
  ProbabilityTheory.gaussianPDFReal_pos 0 1 z one_ne_zero

@[simp, grind =]
theorem stdNormalPDF_neg (z : ℝ) : stdNormalPDF (-z) = stdNormalPDF z :=
  TauCeti.Probability.gaussianPDFReal_zero_neg 1 z

theorem continuous_stdNormalPDF : Continuous stdNormalPDF := by
  rw [stdNormalPDF_eq, ProbabilityTheory.gaussianPDFReal_def]; fun_prop

@[simp, grind =]
theorem stdNormalCDF_zero : stdNormalCDF 0 = 1 / 2 :=
  TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

@[simp, grind =]
theorem stdNormalCDF_neg (z : ℝ) : stdNormalCDF (-z) = 1 - stdNormalCDF z :=
  TauCeti.Probability.cdf_gaussianReal_zero_one_neg z

theorem stdNormalCDF_pos (z : ℝ) : 0 < stdNormalCDF z :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z

theorem stdNormalCDF_nonneg (z : ℝ) : 0 ≤ stdNormalCDF z := (stdNormalCDF_pos z).le

theorem stdNormalCDF_lt_one (z : ℝ) : stdNormalCDF z < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z

theorem stdNormalCDF_le_one (z : ℝ) : stdNormalCDF z ≤ 1 := (stdNormalCDF_lt_one z).le

theorem strictMono_stdNormalCDF : StrictMono stdNormalCDF :=
  TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

theorem monotone_stdNormalCDF : Monotone stdNormalCDF := strictMono_stdNormalCDF.monotone

@[simp, grind =]
theorem stdNormalCDF_lt_stdNormalCDF {a b : ℝ} : stdNormalCDF a < stdNormalCDF b ↔ a < b :=
  strictMono_stdNormalCDF.lt_iff_lt

@[simp, grind =]
theorem stdNormalCDF_le_stdNormalCDF {a b : ℝ} : stdNormalCDF a ≤ stdNormalCDF b ↔ a ≤ b :=
  strictMono_stdNormalCDF.le_iff_le

theorem sub_pos_of_lt_stdNormalCDF {a b : ℝ} (h : a < b) : 0 < stdNormalCDF b - stdNormalCDF a :=
  sub_pos.mpr (strictMono_stdNormalCDF h)

theorem hasDerivAt_stdNormalCDF (z : ℝ) : HasDerivAt stdNormalCDF (stdNormalPDF z) z :=
  TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z

theorem continuous_stdNormalCDF : Continuous stdNormalCDF :=
  continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_stdNormalCDF z).continuousAt

/-- Extended-real extension of the standard normal PDF, taking value $0$ at $\pm\infty$. -/
def stdNormalPDFEReal (z : EReal) : ℝ := EReal.rec 0 stdNormalPDF 0 z

@[simp, grind =]
theorem stdNormalPDFEReal_coe (z : ℝ) : stdNormalPDFEReal z = stdNormalPDF z := by rfl

@[simp, grind =]
theorem stdNormalPDFEReal_bot : stdNormalPDFEReal ⊥ = 0 := by rfl

@[simp, grind =]
theorem stdNormalPDFEReal_top : stdNormalPDFEReal ⊤ = 0 := by rfl

@[simp, grind =]
theorem stdNormalPDFEReal_neg (z : EReal) : stdNormalPDFEReal (-z) = stdNormalPDFEReal z := by
  induction z with
  | bot => simp
  | coe x => rw [← EReal.coe_neg, stdNormalPDFEReal_coe, stdNormalPDFEReal_coe, stdNormalPDF_neg]
  | top => simp

@[simp]
theorem stdNormalPDFEReal_nonneg (z : EReal) : 0 ≤ stdNormalPDFEReal z := by
  induction z <;> simp [stdNormalPDF_nonneg]

theorem stdNormalPDFEReal_le_one (z : EReal) : stdNormalPDFEReal z ≤ 1 := by
  induction z with
  | bot => norm_num
  | coe x =>
    rw [stdNormalPDFEReal_coe, stdNormalPDF_def]
    refine (TauCeti.Probability.gaussianPDFReal_le 0 1 x).trans ?_
    rw [NNReal.coe_one, mul_one]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi]))
  | top => norm_num

theorem stdNormalPDFEReal_eq_gaussianPDFRealEReal (z : EReal) :
    stdNormalPDFEReal z = TauCeti.Probability.gaussianPDFRealEReal 0 1 z := by
  induction z <;> simp [stdNormalPDF_def]

/-- Extended-real extension of the standard normal CDF, with $\Phi(-\infty)=0$ and
$\Phi(+\infty)=1$. -/
def stdNormalCDFEReal (z : EReal) : ℝ := EReal.rec 0 stdNormalCDF 1 z

@[simp, grind =]
theorem stdNormalCDFEReal_coe (z : ℝ) : stdNormalCDFEReal z = stdNormalCDF z := by rfl

@[simp, grind =]
theorem stdNormalCDFEReal_bot : stdNormalCDFEReal ⊥ = 0 := by rfl

@[simp, grind =]
theorem stdNormalCDFEReal_top : stdNormalCDFEReal ⊤ = 1 := by rfl

@[simp, grind =]
theorem stdNormalCDFEReal_neg (z : EReal) : stdNormalCDFEReal (-z) = 1 - stdNormalCDFEReal z := by
  induction z with
  | bot => simp
  | coe x => rw [← EReal.coe_neg, stdNormalCDFEReal_coe, stdNormalCDFEReal_coe, stdNormalCDF_neg]
  | top => simp

theorem stdNormalCDFEReal_nonneg (z : EReal) : 0 ≤ stdNormalCDFEReal z := by
  induction z <;> simp [stdNormalCDF_nonneg]

theorem stdNormalCDFEReal_le_one (z : EReal) : stdNormalCDFEReal z ≤ 1 := by
  induction z <;> simp [stdNormalCDF_le_one]

theorem stdNormalCDFEReal_pos_of_gt_bot {z : EReal} (hz : ⊥ < z) : 0 < stdNormalCDFEReal z := by
  induction z with
  | bot => exact False.elim (lt_irrefl _ hz)
  | coe x => simpa using stdNormalCDF_pos x
  | top => simp

theorem stdNormalCDFEReal_lt_one_of_lt_top {z : EReal} (hz : z < ⊤) : stdNormalCDFEReal z < 1 := by
  induction z with
  | bot => simp
  | coe x => simpa using stdNormalCDF_lt_one x
  | top => exact False.elim (lt_irrefl _ hz)

theorem strictMono_stdNormalCDFEReal : StrictMono stdNormalCDFEReal := by
  intro a b hab
  induction a with
  | bot => exact stdNormalCDFEReal_pos_of_gt_bot hab
  | coe x =>
    induction b with
    | bot => exact False.elim (not_lt_of_gt (EReal.bot_lt_coe x) hab)
    | coe y => simpa using strictMono_stdNormalCDF (EReal.coe_lt_coe_iff.mp hab)
    | top => simpa using stdNormalCDF_lt_one x
  | top => exact False.elim (not_top_lt hab)

theorem monotone_stdNormalCDFEReal : Monotone stdNormalCDFEReal :=
  strictMono_stdNormalCDFEReal.monotone

@[simp, grind =]
theorem stdNormalCDFEReal_lt_stdNormalCDFEReal {a b : EReal} :
    stdNormalCDFEReal a < stdNormalCDFEReal b ↔ a < b := strictMono_stdNormalCDFEReal.lt_iff_lt

@[simp, grind =]
theorem stdNormalCDFEReal_le_stdNormalCDFEReal {a b : EReal} :
    stdNormalCDFEReal a ≤ stdNormalCDFEReal b ↔ a ≤ b := strictMono_stdNormalCDFEReal.le_iff_le

theorem sub_pos_of_lt_stdNormalCDFEReal {a b : EReal} (h : a < b) :
    0 < stdNormalCDFEReal b - stdNormalCDFEReal a := sub_pos.mpr (strictMono_stdNormalCDFEReal h)

theorem continuous_stdNormalCDFEReal_coe : Continuous (fun z : ℝ ↦ stdNormalCDFEReal z) :=
  continuous_stdNormalCDF

/-- Standardized extended-real quantization boundary $(e - \mu)/s$, preserving $\pm\infty$. -/
def quantStdBound (e : EReal) (μ s : ℝ) : EReal :=
  EReal.rec ⊥ (fun x ↦ (((x - μ) / s : ℝ) : EReal)) ⊤ e

@[simp, grind =]
theorem quantStdBound_coe (x μ s : ℝ) :
    quantStdBound (x : EReal) μ s = (((x - μ) / s : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem quantStdBound_bot (μ s : ℝ) : quantStdBound ⊥ μ s = ⊥ := by rfl

@[simp, grind =]
theorem quantStdBound_top (μ s : ℝ) : quantStdBound ⊤ μ s = ⊤ := by rfl

theorem quantStdBound_lt_of_lt {a b : EReal} {μ s : ℝ} (hs : 0 < s) (hab : a < b) :
    quantStdBound a μ s < quantStdBound b μ s := by
  induction a with
  | bot =>
    induction b with
    | bot => exact False.elim (lt_irrefl _ hab)
    | coe _ => rw [quantStdBound_bot, quantStdBound_coe]; exact EReal.bot_lt_coe _
    | top => rw [quantStdBound_bot, quantStdBound_top]; exact bot_lt_top
  | coe x =>
    induction b with
    | bot => exact False.elim (not_lt_of_gt (EReal.bot_lt_coe x) hab)
    | coe y =>
      simpa only [quantStdBound_coe, EReal.coe_lt_coe_iff] using
        div_lt_div_of_pos_right (sub_lt_sub_right (EReal.coe_lt_coe_iff.mp hab) μ) hs
    | top => rw [quantStdBound_coe, quantStdBound_top]; exact EReal.coe_lt_top _
  | top => exact False.elim (not_top_lt hab)

theorem quantStdBound_le_of_le {a b : EReal} {μ s : ℝ} (hs : 0 < s) (hab : a ≤ b) :
    quantStdBound a μ s ≤ quantStdBound b μ s := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  exacts [le_rfl, (quantStdBound_lt_of_lt hs hlt).le]

@[simp, grind =]
theorem quantStdBound_neg (e : EReal) (μ s : ℝ) : quantStdBound (-e) (-μ) s =
    -quantStdBound e μ s := by
  induction e with
  | bot => simp
  | coe x => rw [← EReal.coe_neg, quantStdBound_coe, quantStdBound_coe,
    ← EReal.coe_neg]; congr 1; ring
  | top => simp

/-- Gaussian lower-tail probability up to an extended-real bound $e \in [-\infty, +\infty]$
expressed via `stdNormalCDFEReal` and `quantStdBound`. -/
theorem measureReal_gaussianReal_preimage_Iic_eq_stdNormalCDFEReal (μ : ℝ) {s : ℝ} (hs : 0 < s)
    (e : EReal) :
    (ProbabilityTheory.gaussianReal μ (s ^ 2).toNNReal).real (Real.toEReal ⁻¹' Set.Iic e) =
      stdNormalCDFEReal (quantStdBound e μ s) := by
  induction e with
  | bot =>
    have hpre : Real.toEReal ⁻¹' Set.Iic (⊥ : EReal) = ∅ := by ext x; simp
    rw [hpre]; simp
  | coe x =>
    have hv : (s ^ 2).toNNReal ≠ 0 := by simp [hs.ne']
    have hsqrt : Real.sqrt (((s ^ 2).toNNReal : ℝ≥0) : ℝ) = s := by
      rw [Real.coe_toNNReal (s ^ 2) (sq_nonneg s), Real.sqrt_sq hs.le]
    rw [EReal.preimage_coe_Iic, ← ProbabilityTheory.cdf_eq_real,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ hv x, hsqrt, ← stdNormalCDF_def,
      ← stdNormalCDFEReal_coe, ← quantStdBound_coe]
  | top =>
    have hpre : Real.toEReal ⁻¹' Set.Iic (⊤ : EReal) = Set.univ := by ext x; simp
    rw [hpre]; simp

/-- Predicate stating that a scalar latent measurement $r_i$ falls in the half-open extended-real
quantization bin $(l_i, u_i]$. -/
def inQuantBin (l_i u_i : EReal) (r_i : ℝ) : Prop := (r_i : EReal) ∈ Set.Ioc l_i u_i

theorem inQuantBin_def (l_i u_i : EReal) (r_i : ℝ) :
    inQuantBin l_i u_i r_i = ((r_i : EReal) ∈ Set.Ioc l_i u_i) := by rfl

@[simp, grind =]
theorem inQuantBin_iff (l_i u_i : EReal) (r_i : ℝ) :
    inQuantBin l_i u_i r_i ↔ l_i < (r_i : EReal) ∧ (r_i : EReal) ≤ u_i := Iff.rfl

@[grind =]
theorem inQuantBin_coe_iff (l_i u_i r_i : ℝ) :
    inQuantBin (l_i : EReal) (u_i : EReal) r_i ↔ l_i < r_i ∧ r_i ≤ u_i := by
  simp only [inQuantBin_iff, EReal.coe_lt_coe_iff, EReal.coe_le_coe_iff]

@[grind =]
theorem inQuantBin_bot_coe_iff (u_i r_i : ℝ) :
    inQuantBin ⊥ (u_i : EReal) r_i ↔ r_i ≤ u_i := by
  simp only [inQuantBin_iff, EReal.bot_lt_coe, true_and, EReal.coe_le_coe_iff]

@[grind =]
theorem inQuantBin_coe_top_iff (l_i r_i : ℝ) :
    inQuantBin (l_i : EReal) ⊤ r_i ↔ l_i < r_i := by
  simp only [inQuantBin_iff, EReal.coe_lt_coe_iff, le_top, and_true]

theorem inQuantBin_bot_top (r_i : ℝ) : inQuantBin ⊥ ⊤ r_i := by
  simp only [inQuantBin_iff, EReal.bot_lt_coe, le_top, and_self]

/-- Element-wise scalar quantization operator $\mathcal{Q} : \mathbb{R} \to \mathbb{R}$ mapping a
continuous input $r$ to the reconstruction level of the extended-real quantization bin
$(\tau_b, \tau_{b+1}]$ containing $r$. -/
def scalarQuantize {B : ℕ} (thresholds : Fin (B + 1) → EReal) (levels : Fin B → ℝ) (r : ℝ) : ℝ :=
  ∑ b : Fin B,
    (Real.toEReal ⁻¹' Set.Ioc (thresholds b.castSucc) (thresholds b.succ)).indicator
      (fun _ ↦ levels b) r

theorem scalarQuantize_def {B : ℕ} (thresholds : Fin (B + 1) → EReal) (levels : Fin B → ℝ)
    (r : ℝ) :
    scalarQuantize thresholds levels r =
      ∑ b : Fin B,
        (Real.toEReal ⁻¹' Set.Ioc (thresholds b.castSucc) (thresholds b.succ)).indicator
          (fun _ ↦ levels b) r := by rfl

/-- If the quantization thresholds are strictly increasing and $r$ lies in bin $b$, then
`scalarQuantize thresholds levels r` evaluates to `levels b`. -/
theorem scalarQuantize_eq_of_inQuantBin {B : ℕ} {thresholds : Fin (B + 1) → EReal}
    (hmono : StrictMono thresholds) (levels : Fin B → ℝ) {b : Fin B} {r : ℝ}
    (hr : inQuantBin (thresholds b.castSucc) (thresholds b.succ) r) :
    scalarQuantize thresholds levels r = levels b := by
  unfold scalarQuantize
  rw [Fintype.sum_eq_single b]
  · exact Set.indicator_of_mem hr (fun _ ↦ levels b)
  · intro b' hb'
    refine Set.indicator_of_notMem ?_ (fun _ ↦ levels b')
    intro hr'
    rcases lt_or_gt_of_ne hb' with hlt | hgt
    · exact not_lt_of_ge (hr'.2.trans (hmono.monotone (Fin.succ_le_castSucc_iff.mpr hlt))) hr.1
    · exact not_lt_of_ge (hr.2.trans (hmono.monotone (Fin.succ_le_castSucc_iff.mpr hgt))) hr'.1

/-- Every real measurement $r \in \mathbb{R}$ falls into at least one quantization bin when the
outermost thresholds satisfy $\tau_0 = -\infty$ and $\tau_B = +\infty$. -/
theorem exists_inQuantBin_of_bot_top {B : ℕ} {thresholds : Fin (B + 1) → EReal}
    (hbot : thresholds 0 = ⊥) (htop : thresholds (Fin.last B) = ⊤) (r : ℝ) :
    ∃ b : Fin B, inQuantBin (thresholds b.castSucc) (thresholds b.succ) r := by
  have hmem : ∀ (n : ℕ) (t : Fin (n + 1) → EReal),
      (r : EReal) ∈ Set.Ioc (t 0) (t (Fin.last n)) →
      ∃ b : Fin n, inQuantBin (t b.castSucc) (t b.succ) r := by
    intro n
    induction n with
    | zero => intro t hr; exact False.elim (lt_irrefl _ (hr.1.trans_le hr.2))
    | succ k ih =>
      intro t hr
      by_cases hle : (r : EReal) ≤ t (Fin.last k).castSucc
      · obtain ⟨b, hb⟩ := ih (fun j ↦ t j.castSucc) ⟨hr.1, hle⟩
        exact ⟨b.castSucc, by simpa only [Fin.succ_castSucc] using hb⟩
      · refine ⟨Fin.last k, ?_⟩
        rw [inQuantBin_iff, Fin.succ_last]
        exact ⟨lt_of_not_ge hle, hr.2⟩
  exact hmem B thresholds ⟨hbot ▸ EReal.bot_lt_coe r, htop ▸ le_of_lt (EReal.coe_lt_top r)⟩

/-- For a strictly monotone quantizer spanning $[-\infty, +\infty]$ with injective levels,
`scalarQuantize` outputs `levels b` if and only if $r$ lies in bin $b$. -/
theorem scalarQuantize_eq_levels_iff {B : ℕ} {thresholds : Fin (B + 1) → EReal}
    {levels : Fin B → ℝ} (hmono : StrictMono thresholds) (hbot : thresholds 0 = ⊥)
    (htop : thresholds (Fin.last B) = ⊤) (hinj : Function.Injective levels) (b : Fin B)
    (r : ℝ) :
    scalarQuantize thresholds levels r = levels b ↔
      inQuantBin (thresholds b.castSucc) (thresholds b.succ) r := by
  refine ⟨fun hq ↦ ?_, scalarQuantize_eq_of_inQuantBin hmono levels⟩
  obtain ⟨b', hb'⟩ := exists_inQuantBin_of_bot_top hbot htop r
  obtain rfl : b' = b := hinj ((scalarQuantize_eq_of_inQuantBin hmono levels hb').symm.trans hq)
  exact hb'

/-- `scalarQuantize` is measurable as a finite sum of half-open interval indicator functions. -/
theorem measurable_scalarQuantize {B : ℕ} (thresholds : Fin (B + 1) → EReal)
    (levels : Fin B → ℝ) : Measurable (scalarQuantize thresholds levels) :=
  Finset.measurable_sum Finset.univ fun _ _ ↦
    measurable_const.indicator (measurableSet_Ioc.preimage measurable_coe_real_ereal)

/-- The coordinate likelihood $p(y_i \mid x_{0,i}) = \mathbb{P}(x_{0,i} + n_i \in (l_i, u_i])$
of observing extended-real quantization bin $(l_i, u_i]$ under Gaussian noise
$n_i \sim \mathcal{N}(0, \sigma_e^2)$. -/
def quantizedCoordLikelihood (σ_e : ℝ) (l_i u_i : EReal) (x_i : ℝ) : ℝ :=
  (ProbabilityTheory.gaussianReal x_i (σ_e ^ 2).toNNReal).real (Real.toEReal ⁻¹' Set.Ioc l_i u_i)

theorem quantizedCoordLikelihood_eq (σ_e : ℝ) (l_i u_i : EReal) :
    quantizedCoordLikelihood σ_e l_i u_i = fun x_i ↦
      (ProbabilityTheory.gaussianReal x_i (σ_e ^ 2).toNNReal).real
        (Real.toEReal ⁻¹' Set.Ioc l_i u_i) := by rfl

theorem quantizedCoordLikelihood_def (σ_e : ℝ) (l_i u_i : EReal) (x_i : ℝ) :
    quantizedCoordLikelihood σ_e l_i u_i x_i =
      (ProbabilityTheory.gaussianReal x_i (σ_e ^ 2).toNNReal).real
        (Real.toEReal ⁻¹' Set.Ioc l_i u_i) := by rfl

/-- Closed-form expression for the quantized coordinate likelihood in terms of the extended-real
standard normal CDF:
$$p(y_i \mid x_{0,i}) = \Phi\!\left(\frac{u_i - x_{0,i}}{\sigma_e}\right) -
  \Phi\!\left(\frac{l_i - x_{0,i}}{\sigma_e}\right).$$ -/
theorem quantizedCoordLikelihood_eq_stdNormalCDF_sub {σ_e : ℝ} (hσ : 0 < σ_e)
    {l_i u_i : EReal} (hlu : l_i ≤ u_i) (x_i : ℝ) :
    quantizedCoordLikelihood σ_e l_i u_i x_i =
      stdNormalCDFEReal (quantStdBound u_i x_i σ_e) -
        stdNormalCDFEReal (quantStdBound l_i x_i σ_e) := by
  have hs : Set.Ioc l_i u_i = Set.Iic u_i \ Set.Iic l_i := by
    ext z; simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Iic, not_le, and_comm]
  rw [quantizedCoordLikelihood, hs, Set.preimage_sdiff,
    MeasureTheory.measureReal_sdiff (Set.preimage_mono (Set.Iic_subset_Iic.mpr hlu))
      (measurableSet_Iic.preimage measurable_coe_real_ereal),
    measureReal_gaussianReal_preimage_Iic_eq_stdNormalCDFEReal x_i hσ u_i,
    measureReal_gaussianReal_preimage_Iic_eq_stdNormalCDFEReal x_i hσ l_i]

theorem quantizedCoordLikelihood_nonneg {σ_e : ℝ} (hσ : 0 < σ_e) {l_i u_i : EReal}
    (hlu : l_i ≤ u_i) (x_i : ℝ) : 0 ≤ quantizedCoordLikelihood σ_e l_i u_i x_i := by
  rw [quantizedCoordLikelihood_eq_stdNormalCDF_sub hσ hlu x_i]
  exact sub_nonneg.mpr (monotone_stdNormalCDFEReal (quantStdBound_le_of_le hσ hlu))

theorem quantizedCoordLikelihood_le_one {σ_e : ℝ} (hσ : 0 < σ_e) {l_i u_i : EReal}
    (hlu : l_i ≤ u_i) (x_i : ℝ) : quantizedCoordLikelihood σ_e l_i u_i x_i ≤ 1 := by
  rw [quantizedCoordLikelihood_eq_stdNormalCDF_sub hσ hlu x_i]
  exact (sub_le_self _ (stdNormalCDFEReal_nonneg _)).trans (stdNormalCDFEReal_le_one _)

/-- For $\sigma_e > 0$ and a non-empty quantization bin $l_i < u_i$, the coordinate likelihood
$p(y_i \mid x_{0,i})$ is strictly positive. -/
theorem quantizedCoordLikelihood_pos {σ_e : ℝ} (hσ : 0 < σ_e) {l_i u_i : EReal}
    (hlu : l_i < u_i) (x_i : ℝ) : 0 < quantizedCoordLikelihood σ_e l_i u_i x_i := by
  rw [quantizedCoordLikelihood_eq_stdNormalCDF_sub hσ hlu.le x_i]
  exact sub_pos_of_lt_stdNormalCDFEReal (quantStdBound_lt_of_lt hσ hlu)

end Papers.arxiv_2512_20108
