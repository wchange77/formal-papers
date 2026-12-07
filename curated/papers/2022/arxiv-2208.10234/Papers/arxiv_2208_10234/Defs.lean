module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorian Florescu, Ayush Bhandari, "Time
   Encoding via Unlimited Sampling: Theory, Algorithms and Hardware Validation",
   arXiv:2208.10234 (v1), https://arxiv.org/abs/2208.10234, DOI:
   https://doi.org/10.1109/TSP.2022.3210748. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BernsteinInequality
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions for Modulo Event-Driven Sampling (`arXiv:2208.10234v1`)

This module establishes the shared analytical, algebraic, and algorithmic definitions and basic API
lemmas for the formalization of Dorian Florescu and Ayush Bhandari, *Time Encoding via Unlimited
Sampling: Theory, Algorithms and Hardware Validation* (`arXiv:2208.10234v1`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Paley–Wiener supremum norm**: `Papers.arxiv_2208_10234.supNorm`,
  `Papers.arxiv_2208_10234.bddAbove_abs_of_isRealBandLimited`,
  `Papers.arxiv_2208_10234.abs_le_supNorm`, `Papers.arxiv_2208_10234.supNorm_nonneg`,
  `Papers.arxiv_2208_10234.supNorm_le_iff`, `Papers.arxiv_2208_10234.supNorm_eq_zero_iff`,
  `Papers.arxiv_2208_10234.supNorm_pos_of_ne_zero`,
  `Papers.arxiv_2208_10234.abs_deriv_le_mul_supNorm`,
  `Papers.arxiv_2208_10234.abs_iteratedDeriv_le_pow_mul_supNorm`.
- **Ideal modulo, hysteresis parameters, and real sign**:
  `Papers.arxiv_2208_10234.idealModulo`, `Papers.arxiv_2208_10234.lambdaH`,
  `Papers.arxiv_2208_10234.hStar`, `Papers.arxiv_2208_10234.realSign`.
- **Fold residuals and integrated signals**:
  `Papers.arxiv_2208_10234.foldResidual`, `Papers.arxiv_2208_10234.primG`,
  `Papers.arxiv_2208_10234.primFoldResidual`,
  `Papers.arxiv_2208_10234.indicator_Ici_sub_eq_max`,
  `Papers.arxiv_2208_10234.intervalIntegrable_foldResidual`,
  `Papers.arxiv_2208_10234.integral_foldResidual_eq_sub`,
  `Papers.arxiv_2208_10234.primFoldResidual_eq_integral_of_nonneg`.
- **ASDM trigger sequence and cumulative measurement equations**:
  `Papers.arxiv_2208_10234.asdmCharge`, `Papers.arxiv_2208_10234.IsASDMTriggerSeq`,
  `Papers.arxiv_2208_10234.asdmSampleX`.
- **Nonuniform finite differences, kernels, thresholds, clustering, and recovery conditions**:
  `Papers.arxiv_2208_10234.fwdDiff`, `Papers.arxiv_2208_10234.nonuniformDiff`,
  `Papers.arxiv_2208_10234.muKernel`, `Papers.arxiv_2208_10234.betaKernel`,
  `Papers.arxiv_2208_10234.phi0`, `Papers.arxiv_2208_10234.phi1`,
  `Papers.arxiv_2208_10234.psiThreshold`, `Papers.arxiv_2208_10234.psiThresholdPaper`,
  `Papers.arxiv_2208_10234.exceedanceSet`, `Papers.arxiv_2208_10234.exceedanceSetPaper`,
  `Papers.arxiv_2208_10234.estFoldSign`, `Papers.arxiv_2208_10234.estFoldTime`,
  `Papers.arxiv_2208_10234.sequentialClusters`, `Papers.arxiv_2208_10234.asdmRatioC`,
  `Papers.arxiv_2208_10234.S1Cond`, `Papers.arxiv_2208_10234.S2Cond`,
  `Papers.arxiv_2208_10234.S2PlusOneCond`, `Papers.arxiv_2208_10234.kappaFactor`.

## Source correspondence

In `main_new_AB_Arxiv.tex`:
- Section I (`sec:intro`): Paley–Wiener space `PW_Ω`, uniform norm `g_∞`, forward difference `Δ^N`.
- Section II (`sect:ASDM`, `eq:ttransform`, `eq:IFdynrange`): ASDM trigger equations.
- Section III (`sect:new_encoder`, `eq:fold`, `def:cont_modulo`, `eq:zt`, `lem:separation`,
  `eq:deltatau`, `eq:mod-IF`, `eq:expanded_z`, `eq:nonunif_sampling`, `eq:expanded_Z`): ideal
  modulo, modulo-hysteresis parameters `λ_h, h^*`, fold residual `ε_g`, integrated signals
  `G, E_g, X`, and cumulative ASDM charges `q_k`.
- Section IV (`sect:main_results`, `eq:NFD`, `prop2:Eg_mu_beta`, `eq:mu_betak`, `lem:km_kM`,
  `eq:def_phi01`, `eq:km_kM`, `th:convergence_tau`, `eq:s_1`, `eq:k_m1_k_M1`, `eq:k_mr_k_Mr`,
  `lem:sufficient_conditions`, `eq:Eps_tilde`, `alg:1`): nonuniform difference operator `𝒟^N`,
  kernels `μ_l^N, β_l^N`, sequences `ϕ_{0,l}, ϕ_{1,l}`, threshold `Ψ^N[k]`, estimators
  `s̃_r, τ̃_r`, sequential greedy clustering, and recovery conditions `S_1, S_2, κ`.

## Formalization Notes

- In `lem:km_kM`, the compiled formula for `Ψ^N[k]` writes `ϕ_{1,k-1}` at the third term; solving
  `k = K_1 - 1` for `K_1` requires `K_1 = k + 1`, i.e., `ϕ_{1,k+1}`. Both `psiThreshold` (using
  `phi1 t N (k + 1)`) and `psiThresholdPaper` (using `phi1 t N (k - 1)`) are provided here.
- In `subsect:MultipleFolds` and `lem:sufficient_conditions`, both `S2Cond` (`N`-step separation)
  and `S2PlusOneCond` (`(N + 1)`-step separation, matching `fig:thresholding_illustration`) are
  defined here.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_10234

open MeasureTheory Set Filter Topology

/-! ### Section 1: Paley–Wiener Supremum Norm -/

/-- Uniform supremum norm `⨆ t : ℝ, |g t|` of a real-valued signal `g : ℝ → ℝ`. -/
def supNorm (g : ℝ → ℝ) : ℝ := ⨆ t : ℝ, |g t|

/-- Definitional unfolding of `supNorm`. -/
theorem supNorm_def (g : ℝ → ℝ) : supNorm g = ⨆ t : ℝ, |g t| := by rfl

/-- Evaluation formula for `supNorm`. -/
@[grind =]
theorem supNorm_apply (g : ℝ → ℝ) : supNorm g = ⨆ t : ℝ, |g t| := by rfl

/-- The supremum norm of the identically zero function vanishes. -/
@[simp, grind =]
theorem supNorm_zero : supNorm 0 = 0 := by simp [supNorm_def]

/-- The supremum norm is invariant under pointwise negation. -/
@[simp, grind =]
theorem supNorm_neg (g : ℝ → ℝ) : supNorm (-g) = supNorm g := by simp [supNorm_def]

/-- Any continuous real band-limited signal has bounded absolute value on `ℝ`, since it vanishes
at infinity along `Filter.cocompact ℝ`. -/
theorem bddAbove_abs_of_isRealBandLimited {Ω : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) :
    BddAbove (Set.range fun t : ℝ ↦ |g t|) := by
  have h0 : Tendsto g (cocompact ℝ) (𝓝 0) := hg.tendsto_cocompact_of_continuous hg_cont
  have hmem : g ⁻¹' Set.Ioo (-1 : ℝ) 1 ∈ cocompact ℝ :=
    h0 (Ioo_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨K, hK, hsub⟩ := Filter.mem_cocompact.mp hmem
  obtain ⟨M, hM⟩ := (hK.image (continuous_abs.comp hg_cont)).bddAbove
  refine ⟨max M 1, ?_⟩
  rintro _ ⟨t, rfl⟩
  by_cases ht : t ∈ K
  · exact (hM ⟨t, ht, rfl⟩).trans (le_max_left M 1)
  · exact (abs_lt.mpr (hsub ht)).le.trans (le_max_right M 1)

/-- Pointwise bound `|g t| ≤ supNorm g` for any continuous band-limited signal `g`. -/
theorem abs_le_supNorm {Ω : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (t : ℝ) :
    |g t| ≤ supNorm g := by
  rw [supNorm_def]
  exact le_ciSup (bddAbove_abs_of_isRealBandLimited hg_cont hg) t

/-- The supremum norm `supNorm g` is always nonnegative. -/
theorem supNorm_nonneg (g : ℝ → ℝ) : 0 ≤ supNorm g := by
  rw [supNorm_def]
  exact Real.iSup_nonneg fun t ↦ abs_nonneg (g t)

/-- For a continuous band-limited signal `g`, `supNorm g ≤ M` holds if and only if `|g t| ≤ M`
for every `t : ℝ`. -/
theorem supNorm_le_iff {Ω M : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) :
    supNorm g ≤ M ↔ ∀ t : ℝ, |g t| ≤ M := by
  rw [supNorm_def]
  exact ciSup_le_iff (bddAbove_abs_of_isRealBandLimited hg_cont hg)

/-- For a continuous band-limited signal `g`, `supNorm g = 0` holds if and only if `g` vanishes
identically on `ℝ`. -/
theorem supNorm_eq_zero_iff {Ω : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) :
    supNorm g = 0 ↔ ∀ t : ℝ, g t = 0 := by
  constructor
  · intro h0 t
    have hle : |g t| ≤ 0 := h0 ▸ abs_le_supNorm hg_cont hg t
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg (g t)))
  · intro hz
    rw [supNorm_def]
    simp [hz]

/-- If a continuous band-limited signal `g` is nonzero at some point, its supremum norm is
strictly positive. -/
theorem supNorm_pos_of_ne_zero {Ω : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hne : ∃ t : ℝ, g t ≠ 0) :
    0 < supNorm g := by
  obtain ⟨t, ht⟩ := hne
  exact lt_of_lt_of_le (abs_pos.mpr ht) (abs_le_supNorm hg_cont hg t)

/-- First-order `L^∞` Bernstein bound in terms of `supNorm`: `|deriv g t| ≤ Ω * supNorm g` for
any continuous `Ω`-band-limited real signal with `0 ≤ Ω`. -/
theorem abs_deriv_le_mul_supNorm {Ω : ℝ} (hΩ : 0 ≤ Ω) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (t : ℝ) :
    |deriv g t| ≤ Ω * supNorm g :=
  hg.norm_deriv_le hΩ hg_cont (abs_le_supNorm hg_cont hg) t

/-- Higher-order `L^∞` Bernstein bound in terms of `supNorm`:
`|iteratedDeriv n g t| ≤ Ω ^ n * supNorm g` for any continuous `Ω`-band-limited real signal with
`0 ≤ Ω`. -/
theorem abs_iteratedDeriv_le_pow_mul_supNorm {Ω : ℝ} (hΩ : 0 ≤ Ω) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (n : ℕ) (t : ℝ) :
    |iteratedDeriv n g t| ≤ Ω ^ n * supNorm g :=
  hg.norm_iteratedDeriv_sharp_le hΩ hg_cont (abs_le_supNorm hg_cont hg) n t

/-! ### Section 2: Ideal Modulo, Hysteresis Parameters, and Real Sign -/

/-- Centered ideal modulo operator with threshold `lam`, mapping `y : ℝ` into `[-lam, lam)` when
`0 < lam`: `2 * lam * (Int.fract (y / (2 * lam) + 1 / 2) - 1 / 2)`. -/
def idealModulo (lam y : ℝ) : ℝ :=
  2 * lam * (Int.fract (y / (2 * lam) + 1 / 2) - 1 / 2)

/-- Definitional unfolding of `idealModulo`. -/
theorem idealModulo_def (lam y : ℝ) :
    idealModulo lam y = 2 * lam * (Int.fract (y / (2 * lam) + 1 / 2) - 1 / 2) := by rfl

/-- Evaluation formula for `idealModulo`. -/
@[grind =]
theorem idealModulo_apply (lam y : ℝ) :
    idealModulo lam y = 2 * lam * (Int.fract (y / (2 * lam) + 1 / 2) - 1 / 2) := by rfl

/-- The centered ideal modulo maps `0` to `0` for every `lam : ℝ`. -/
@[simp, grind =]
theorem idealModulo_zero (lam : ℝ) : idealModulo lam 0 = 0 := by
  rw [idealModulo_def, zero_div, zero_add,
    Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩, sub_self, mul_zero]

/-- For `0 < lam`, `idealModulo lam y` lies in the half-open interval `Set.Ico (-lam) lam`. -/
theorem idealModulo_mem_Ico {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    idealModulo lam y ∈ Set.Ico (-lam) lam := by
  rw [idealModulo_def]
  have h0 : 0 ≤ Int.fract (y / (2 * lam) + 1 / 2) := Int.fract_nonneg _
  have h1 : Int.fract (y / (2 * lam) + 1 / 2) < 1 := Int.fract_lt_one _
  exact ⟨by nlinarith, by nlinarith⟩

/-- For `0 < lam`, `|idealModulo lam y| ≤ lam`. -/
theorem abs_idealModulo_le {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    |idealModulo lam y| ≤ lam := by
  obtain ⟨hl, hu⟩ := idealModulo_mem_Ico hlam y
  exact abs_le.mpr ⟨hl, hu.le⟩

/-- Any `y ∈ Set.Ico (-lam) lam` is fixed by `idealModulo lam`. -/
theorem idealModulo_eq_self_of_mem_Ico {lam y : ℝ} (hy : y ∈ Set.Ico (-lam) lam) :
    idealModulo lam y = y := by
  obtain ⟨hl, hu⟩ := hy
  have hlam : 0 < lam := by linarith
  have h2 : (2 * lam : ℝ) ≠ 0 := by positivity
  have hge : 0 ≤ y / (2 * lam) + 1 / 2 := by
    have hdiv : -(1 / 2 : ℝ) ≤ y / (2 * lam) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hlt : y / (2 * lam) + 1 / 2 < 1 := by
    have hdiv : y / (2 * lam) < 1 / 2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith
  rw [idealModulo_def, Int.fract_eq_self.mpr ⟨hge, hlt⟩, add_sub_cancel_right,
    mul_div_cancel₀ y h2]

/-- For `0 < lam`, `idealModulo lam y = 0` holds if and only if `y` is an integer multiple of
`2 * lam`. -/
theorem idealModulo_eq_zero_iff {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    idealModulo lam y = 0 ↔ ∃ m : ℤ, y = (m : ℝ) * (2 * lam) := by
  rw [idealModulo_def]
  have h2 : (2 * lam : ℝ) ≠ 0 := by positivity
  constructor
  · intro h0
    have hfr : Int.fract (y / (2 * lam) + 1 / 2) = 1 / 2 := by
      rcases mul_eq_zero.mp h0 with h20 | hsub
      · exact absurd h20 h2
      · linarith
    refine ⟨⌊y / (2 * lam) + 1 / 2⌋, ?_⟩
    have hfl := Int.fract_add_floor (y / (2 * lam) + 1 / 2)
    rw [hfr] at hfl
    exact (div_eq_iff h2).mp (by linarith)
  · rintro ⟨m, rfl⟩
    have harg : (m : ℝ) * (2 * lam) / (2 * lam) + 1 / 2 = (1 / 2 : ℝ) + (m : ℝ) := by
      field_simp; ring
    have hhalf : Int.fract (1 / 2 : ℝ) = 1 / 2 :=
      Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
    rw [harg, Int.fract_add_intCast, hhalf]
    ring

/-- Effective modulo-hysteresis half-step `λ_h = lam - h / 2`. -/
def lambdaH (lam h : ℝ) : ℝ := lam - h / 2

/-- Definitional unfolding of `lambdaH`. -/
theorem lambdaH_def (lam h : ℝ) : lambdaH lam h = lam - h / 2 := by rfl

/-- Evaluation formula for `lambdaH`. -/
@[simp, grind =]
theorem lambdaH_apply (lam h : ℝ) : lambdaH lam h = lam - h / 2 := by rfl

/-- Doubling identity `2 * lambdaH lam h = 2 * lam - h`. -/
theorem two_mul_lambdaH (lam h : ℝ) : 2 * lambdaH lam h = 2 * lam - h := by
  rw [lambdaH_def]; ring

/-- For `0 ≤ h` and `h < lam`, `0 < lambdaH lam h`. -/
theorem lambdaH_pos {lam h : ℝ} (hh : 0 ≤ h) (hlam : h < lam) : 0 < lambdaH lam h := by
  rw [lambdaH_def]; linarith

/-- When `h < lam`, the reset jump `2 * lambdaH lam h` strictly exceeds `lam`. -/
theorem lam_lt_two_mul_lambdaH {lam h : ℝ} (hlam : h < lam) : lam < 2 * lambdaH lam h := by
  rw [lambdaH_def]; linarith

/-- Minimum amplitude excursion `h^* = min h (2 * lambdaH lam h)` between consecutive folds. -/
def hStar (lam h : ℝ) : ℝ := min h (2 * lambdaH lam h)

/-- Definitional unfolding of `hStar`. -/
theorem hStar_def (lam h : ℝ) : hStar lam h = min h (2 * lambdaH lam h) := by rfl

/-- Evaluation formula for `hStar`. -/
@[simp, grind =]
theorem hStar_apply (lam h : ℝ) : hStar lam h = min h (2 * lambdaH lam h) := by rfl

/-- Equivalent expression `hStar lam h = min h (2 * lam - h)`. -/
theorem hStar_eq_min_sub (lam h : ℝ) : hStar lam h = min h (2 * lam - h) := by
  rw [hStar_def, two_mul_lambdaH]

/-- Whenever `h ≤ lam`, `hStar lam h = h`. -/
theorem hStar_eq_left {lam h : ℝ} (hh : h ≤ lam) : hStar lam h = h := by
  rw [hStar_def, lambdaH_def]
  exact min_eq_left (by linarith)

/-- For `0 < h` and `h < lam`, `0 < hStar lam h`. -/
theorem hStar_pos {lam h : ℝ} (hh : 0 < h) (hlam : h < lam) : 0 < hStar lam h := by
  rw [hStar_eq_left hlam.le]; exact hh

/-- Real-valued trichotomous sign function mapping positive reals to `1`, negative reals to `-1`,
and `0` to `0`. -/
def realSign (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

/-- Definitional unfolding of `realSign`. -/
theorem realSign_def (x : ℝ) :
    realSign x = if 0 < x then 1 else if x < 0 then -1 else 0 := by rfl

/-- Evaluation of `realSign` on strictly positive inputs. -/
@[simp, grind =]
theorem realSign_of_pos {x : ℝ} (hx : 0 < x) : realSign x = 1 := by
  rw [realSign_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Evaluation of `realSign` on strictly negative inputs. -/
@[simp, grind =]
theorem realSign_of_neg {x : ℝ} (hx : x < 0) : realSign x = -1 := by
  have hnpos : ¬ 0 < x := not_lt.mpr hx.le
  rw [realSign_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnpos,
    ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Evaluation of `realSign` at `0`. -/
@[simp, grind =]
theorem realSign_zero : realSign 0 = 0 := by simp [realSign_def]

/-- `realSign` is an odd function on `ℝ`. -/
@[simp, grind =]
theorem realSign_neg (x : ℝ) : realSign (-x) = -realSign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSign_of_neg hx, realSign_of_pos (neg_pos.mpr hx), neg_neg]
  · rw [neg_zero, realSign_zero, neg_zero]
  · rw [realSign_of_pos hx, realSign_of_neg (neg_lt_zero.mpr hx)]

/-- For any nonzero real `x`, `|realSign x| = 1`. -/
@[simp, grind =]
theorem abs_realSign_of_ne_zero {x : ℝ} (hx : x ≠ 0) : |realSign x| = 1 := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [realSign_of_neg hlt, abs_neg, abs_one]
  · rw [realSign_of_pos hgt, abs_one]

/-- For any nonzero real `x`, `realSign x * realSign x = 1`. -/
@[simp, grind =]
theorem realSign_mul_self_of_ne_zero {x : ℝ} (hx : x ≠ 0) : realSign x * realSign x = 1 := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [realSign_of_neg hlt]; norm_num
  · rw [realSign_of_pos hgt]; norm_num

/-- `realSign` is completely multiplicative on `ℝ`. -/
theorem realSign_mul (x y : ℝ) : realSign (x * y) = realSign x * realSign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
    rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [realSign_of_neg hx, realSign_of_neg hy, realSign_of_pos (mul_pos_of_neg_of_neg hx hy)]
    norm_num
  · simp
  · rw [realSign_of_neg hx, realSign_of_pos hy, realSign_of_neg (mul_neg_of_neg_of_pos hx hy)]
    norm_num
  · simp
  · simp
  · simp
  · rw [realSign_of_pos hx, realSign_of_neg hy, realSign_of_neg (mul_neg_of_pos_of_neg hx hy)]
    norm_num
  · simp
  · rw [realSign_of_pos hx, realSign_of_pos hy, realSign_of_pos (mul_pos hx hy)]
    norm_num

/-- Pointwise bound `|realSign x| ≤ 1` for all `x : ℝ`. -/
theorem abs_realSign_le_one (x : ℝ) : |realSign x| ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [abs_realSign_of_ne_zero hx]

/-- `realSign x = 0` holds if and only if `x = 0`. -/
theorem realSign_eq_zero_iff {x : ℝ} : realSign x = 0 ↔ x = 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [realSign_of_neg hx, hx.ne]
  · simp
  · simp [realSign_of_pos hx, hx.ne']

/-! ### Section 3: Fold Residuals and Integrated Signals -/

/-- Piecewise-constant modulo-hysteresis fold residual
`ε_g(t) = 2 * lambdaH lam h * ∑_{(τ, s) ∈ folds} s * 𝟏_{[τ, ∞)}(t)`. -/
def foldResidual (lam h : ℝ) (folds : List (ℝ × ℝ)) (t : ℝ) : ℝ :=
  2 * lambdaH lam h * (folds.map fun p ↦ p.2 * (Set.Ici p.1).indicator (fun _ ↦ (1 : ℝ)) t).sum

/-- Definitional unfolding of `foldResidual`. -/
theorem foldResidual_def (lam h : ℝ) (folds : List (ℝ × ℝ)) (t : ℝ) :
    foldResidual lam h folds t =
      2 * lambdaH lam h *
        (folds.map fun p ↦ p.2 * (Set.Ici p.1).indicator (fun _ ↦ (1 : ℝ)) t).sum := by rfl

/-- Evaluation formula for `foldResidual`. -/
@[grind =]
theorem foldResidual_apply (lam h : ℝ) (folds : List (ℝ × ℝ)) (t : ℝ) :
    foldResidual lam h folds t =
      2 * lambdaH lam h *
        (folds.map fun p ↦ p.2 * (Set.Ici p.1).indicator (fun _ ↦ (1 : ℝ)) t).sum := by rfl

/-- With an empty fold list, `foldResidual` vanishes identically. -/
@[simp, grind =]
theorem foldResidual_nil (lam h t : ℝ) : foldResidual lam h [] t = 0 := by
  simp [foldResidual_def]

/-- Cons-step expansion for `foldResidual`. -/
@[simp, grind =]
theorem foldResidual_cons (lam h : ℝ) (p : ℝ × ℝ) (folds : List (ℝ × ℝ)) (t : ℝ) :
    foldResidual lam h (p :: folds) t =
      2 * lambdaH lam h * (p.2 * (Set.Ici p.1).indicator (fun _ ↦ (1 : ℝ)) t) +
        foldResidual lam h folds t := by
  simp [foldResidual_def]; ring

/-- Append linearity for `foldResidual`. -/
@[simp, grind =]
theorem foldResidual_append (lam h : ℝ) (folds₁ folds₂ : List (ℝ × ℝ)) (t : ℝ) :
    foldResidual lam h (folds₁ ++ folds₂) t =
      foldResidual lam h folds₁ t + foldResidual lam h folds₂ t := by
  simp [foldResidual_def]; ring

/-- Definite integral primitive `G(t) = ∫ s in 0..t, g s` anchored at `0`. -/
def primG (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, g s

/-- Definitional unfolding of `primG`. -/
theorem primG_def (g : ℝ → ℝ) (t : ℝ) : primG g t = ∫ s in (0 : ℝ)..t, g s := by rfl

/-- Evaluation formula for `primG`. -/
@[grind =]
theorem primG_apply (g : ℝ → ℝ) (t : ℝ) : primG g t = ∫ s in (0 : ℝ)..t, g s := by rfl

/-- At `t = 0`, `primG g 0 = 0`. -/
@[simp, grind =]
theorem primG_zero (g : ℝ → ℝ) : primG g 0 = 0 := by simp [primG_def]

/-- Fundamental Theorem of Calculus for `primG`: if `g` is continuous, `primG g` has derivative
`g t` at every `t : ℝ`. -/
theorem hasDerivAt_primG {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (primG g) (g t) t := by
  rw [funext (primG_def g)]
  exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable (μ := volume) 0 t)
    (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt

/-- Pointwise derivative `deriv (primG g) t = g t` for continuous `g`. -/
@[simp, grind =]
theorem deriv_primG {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    deriv (primG g) t = g t :=
  (hasDerivAt_primG hg t).deriv

/-- Difference of primitives `primG g b - primG g a` equals `∫ s in a..b, g s` for continuous `g`.
-/
theorem primG_sub_primG {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    primG g b - primG g a = ∫ s in a..b, g s := by
  rw [primG_def, primG_def]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) 0 a) (hg.intervalIntegrable (μ := volume) a b)
  linarith

/-- Piecewise-linear integrated fold residual
`E_g(t) = 2 * lambdaH lam h * ∑_{(τ, s) ∈ folds} s * 𝟏_{[τ, ∞)}(t) * (t - τ)`. -/
def primFoldResidual (lam h : ℝ) (folds : List (ℝ × ℝ)) (t : ℝ) : ℝ :=
  2 * lambdaH lam h *
    (folds.map fun p ↦ p.2 * (Set.Ici p.1).indicator (fun u ↦ u - p.1) t).sum

/-- Definitional unfolding of `primFoldResidual`. -/
theorem primFoldResidual_def (lam h : ℝ) (folds : List (ℝ × ℝ)) (t : ℝ) :
    primFoldResidual lam h folds t =
      2 * lambdaH lam h *
        (folds.map fun p ↦ p.2 * (Set.Ici p.1).indicator (fun u ↦ u - p.1) t).sum := by rfl

/-- Evaluation formula for `primFoldResidual`. -/
@[grind =]
theorem primFoldResidual_apply (lam h : ℝ) (folds : List (ℝ × ℝ)) (t : ℝ) :
    primFoldResidual lam h folds t =
      2 * lambdaH lam h *
        (folds.map fun p ↦ p.2 * (Set.Ici p.1).indicator (fun u ↦ u - p.1) t).sum := by rfl

/-- With an empty fold list, `primFoldResidual` vanishes identically. -/
@[simp, grind =]
theorem primFoldResidual_nil (lam h t : ℝ) : primFoldResidual lam h [] t = 0 := by
  simp [primFoldResidual_def]

/-- Cons-step expansion for `primFoldResidual`. -/
@[simp, grind =]
theorem primFoldResidual_cons (lam h : ℝ) (p : ℝ × ℝ) (folds : List (ℝ × ℝ)) (t : ℝ) :
    primFoldResidual lam h (p :: folds) t =
      2 * lambdaH lam h * (p.2 * (Set.Ici p.1).indicator (fun u ↦ u - p.1) t) +
        primFoldResidual lam h folds t := by
  simp [primFoldResidual_def]; ring

/-- Append linearity for `primFoldResidual`. -/
@[simp, grind =]
theorem primFoldResidual_append (lam h : ℝ) (folds₁ folds₂ : List (ℝ × ℝ)) (t : ℝ) :
    primFoldResidual lam h (folds₁ ++ folds₂) t =
      primFoldResidual lam h folds₁ t + primFoldResidual lam h folds₂ t := by
  simp [primFoldResidual_def]; ring

/-- Exact hinge identity `𝟏_{[τ, ∞)}(t) * (t - τ) = max (t - τ) 0` for all `τ, t : ℝ`. -/
theorem indicator_Ici_sub_eq_max (τ t : ℝ) :
    (Set.Ici τ).indicator (fun u ↦ u - τ) t = max (t - τ) 0 := by
  by_cases hτ : τ ≤ t
  · rw [Set.indicator_of_mem hτ, max_eq_left (sub_nonneg.mpr hτ)]
  · rw [Set.indicator_of_notMem hτ, max_eq_right (sub_nonpos.mpr (lt_of_not_ge hτ).le)]

private lemma intervalIntegrable_indicator_Ici_one (τ a b : ℝ) :
    IntervalIntegrable ((Set.Ici τ).indicator (fun _ : ℝ ↦ (1 : ℝ))) volume a b := by
  rw [intervalIntegrable_iff]
  exact (intervalIntegrable_const (μ := volume) (c := (1 : ℝ))).1.indicator measurableSet_Ici

private lemma integral_indicator_Ici_one_of_le {τ u v : ℝ} (huv : u ≤ v) :
    (∫ s in u..v, (Set.Ici τ).indicator (fun _ : ℝ ↦ (1 : ℝ)) s) =
      max (v - τ) 0 - max (u - τ) 0 := by
  have h_below : ∀ {p q : ℝ}, p ≤ q → q ≤ τ →
      (∫ s in p..q, (Set.Ici τ).indicator (fun _ : ℝ ↦ (1 : ℝ)) s) = 0 := by
    intro p q hpq hqτ
    rw [intervalIntegral.integral_of_le hpq, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hzero : EqOn ((Set.Ici τ).indicator (fun _ : ℝ ↦ (1 : ℝ))) 0 (Set.Ioo p q) :=
      fun s hs ↦ Set.indicator_of_notMem (not_le.mpr (lt_of_lt_of_le hs.2 hqτ)) _
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hzero]; simp
  have h_above : ∀ {p q : ℝ}, p ≤ q → τ ≤ p →
      (∫ s in p..q, (Set.Ici τ).indicator (fun _ : ℝ ↦ (1 : ℝ)) s) = q - p := by
    intro p q hpq hτp
    rw [intervalIntegral.integral_of_le hpq, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hone : EqOn ((Set.Ici τ).indicator (fun _ : ℝ ↦ (1 : ℝ)))
        (fun _ ↦ (1 : ℝ)) (Set.Ioo p q) :=
      fun s hs ↦ Set.indicator_of_mem (hτp.trans hs.1.le) _
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hone,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpq]
    simp
  by_cases hvτ : v ≤ τ
  · rw [h_below huv hvτ, max_eq_right (sub_nonpos.mpr hvτ),
      max_eq_right (sub_nonpos.mpr (huv.trans hvτ)), sub_self]
  · push Not at hvτ
    by_cases hτu : τ ≤ u
    · rw [h_above huv hτu, max_eq_left (sub_nonneg.mpr hvτ.le),
        max_eq_left (sub_nonneg.mpr hτu)]; ring
    · push Not at hτu
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_indicator_Ici_one τ u τ)
        (intervalIntegrable_indicator_Ici_one τ τ v)
      rw [← hadj, h_below hτu.le le_rfl, h_above hvτ.le le_rfl, zero_add,
        max_eq_left (sub_nonneg.mpr hvτ.le), max_eq_right (sub_nonpos.mpr hτu.le), sub_zero]

private lemma integral_indicator_Ici_one (τ a b : ℝ) :
    (∫ s in a..b, (Set.Ici τ).indicator (fun _ : ℝ ↦ (1 : ℝ)) s) =
      (Set.Ici τ).indicator (fun u ↦ u - τ) b -
        (Set.Ici τ).indicator (fun u ↦ u - τ) a := by
  rw [indicator_Ici_sub_eq_max, indicator_Ici_sub_eq_max]
  rcases le_total a b with hab | hba
  · exact integral_indicator_Ici_one_of_le hab
  · rw [intervalIntegral.integral_symm b a, integral_indicator_Ici_one_of_le hba]; ring

/-- The piecewise-constant fold residual `foldResidual lam h folds` is interval-integrable on every
interval `a..b`. -/
theorem intervalIntegrable_foldResidual (lam h : ℝ) (folds : List (ℝ × ℝ)) (a b : ℝ) :
    IntervalIntegrable (foldResidual lam h folds) volume a b := by
  induction folds with
  | nil =>
    rw [funext (foldResidual_nil lam h)]
    exact intervalIntegrable_const
  | cons p fs ih =>
    rw [funext (foldResidual_cons lam h p fs)]
    exact ((intervalIntegrable_indicator_Ici_one p.1 a b).const_mul p.2 |>.const_mul
      (2 * lambdaH lam h)).add ih

/-- Fundamental interval-integral identity for `foldResidual`: for all `a, b : ℝ` and any fold
list `folds`, `∫ s in a..b, foldResidual lam h folds s` equals
`primFoldResidual lam h folds b - primFoldResidual lam h folds a`. -/
theorem integral_foldResidual_eq_sub (lam h : ℝ) (folds : List (ℝ × ℝ)) (a b : ℝ) :
    (∫ s in a..b, foldResidual lam h folds s) =
      primFoldResidual lam h folds b - primFoldResidual lam h folds a := by
  induction folds with
  | nil => simp
  | cons p fs ih =>
    have hp_int : IntervalIntegrable
        (fun s ↦ 2 * lambdaH lam h * (p.2 * (Set.Ici p.1).indicator (fun _ ↦ (1 : ℝ)) s))
        volume a b :=
      (intervalIntegrable_indicator_Ici_one p.1 a b).const_mul p.2 |>.const_mul (2 * lambdaH lam h)
    have hfs_int := intervalIntegrable_foldResidual lam h fs a b
    rw [funext (foldResidual_cons lam h p fs), intervalIntegral.integral_add hp_int hfs_int, ih]
    have hp_eval :
        (∫ s in a..b, 2 * lambdaH lam h *
            (p.2 * (Set.Ici p.1).indicator (fun _ ↦ (1 : ℝ)) s)) =
          2 * lambdaH lam h *
            (p.2 * ((Set.Ici p.1).indicator (fun u ↦ u - p.1) b -
              (Set.Ici p.1).indicator (fun u ↦ u - p.1) a)) := by
      have hmul :
          (fun s ↦ 2 * lambdaH lam h * (p.2 * (Set.Ici p.1).indicator (fun _ ↦ (1 : ℝ)) s)) =
            fun s ↦ (2 * lambdaH lam h * p.2) * (Set.Ici p.1).indicator (fun _ ↦ (1 : ℝ)) s := by
        ext s; ring
      rw [hmul, intervalIntegral.integral_const_mul, integral_indicator_Ici_one, mul_assoc]
    rw [hp_eval, primFoldResidual_cons, primFoldResidual_cons]; ring

/-- When all fold times are nonnegative (`∀ p ∈ folds, 0 ≤ p.1`), `primFoldResidual` vanishes at
`t = 0`. -/
theorem primFoldResidual_zero_of_nonneg (lam h : ℝ) {folds : List (ℝ × ℝ)}
    (hfolds : ∀ p ∈ folds, 0 ≤ p.1) :
    primFoldResidual lam h folds 0 = 0 := by
  induction folds with
  | nil => simp
  | cons p fs ih =>
    have hp0 : 0 ≤ p.1 := hfolds p List.mem_cons_self
    rw [primFoldResidual_cons, indicator_Ici_sub_eq_max, max_eq_right (by linarith),
      mul_zero, mul_zero, zero_add, ih (fun q hq ↦ hfolds q (List.mem_cons_of_mem p hq))]

/-- When all fold times are nonnegative (`∀ p ∈ folds, 0 ≤ p.1`), `primFoldResidual` coincides
with the definite integral `∫ s in 0..t, foldResidual lam h folds s` for every `t : ℝ`. -/
theorem primFoldResidual_eq_integral_of_nonneg (lam h : ℝ) {folds : List (ℝ × ℝ)}
    (hfolds : ∀ p ∈ folds, 0 ≤ p.1) (t : ℝ) :
    primFoldResidual lam h folds t = ∫ s in (0 : ℝ)..t, foldResidual lam h folds s := by
  rw [integral_foldResidual_eq_sub, primFoldResidual_zero_of_nonneg lam h hfolds, sub_zero]

/-! ### Section 4: ASDM Trigger Sequence and MEDS Measurement Equations -/

/-- Effective ASDM interval charge
`q_k = (-1)^k * (2 * δ) - (-1)^k * b * (t (k + 1) - t k)`. -/
def asdmCharge (δ b : ℝ) (t : ℤ → ℝ) (k : ℤ) : ℝ :=
  (-1 : ℝ) ^ k * (2 * δ) - (-1 : ℝ) ^ k * b * (t (k + 1) - t k)

/-- Definitional unfolding of `asdmCharge`. -/
theorem asdmCharge_def (δ b : ℝ) (t : ℤ → ℝ) (k : ℤ) :
    asdmCharge δ b t k = (-1 : ℝ) ^ k * (2 * δ) - (-1 : ℝ) ^ k * b * (t (k + 1) - t k) := by rfl

/-- Evaluation formula for `asdmCharge`. -/
@[simp, grind =]
theorem asdmCharge_apply (δ b : ℝ) (t : ℤ → ℝ) (k : ℤ) :
    asdmCharge δ b t k = (-1 : ℝ) ^ k * (2 * δ) - (-1 : ℝ) ^ k * b * (t (k + 1) - t k) := by rfl

private lemma neg_one_zpow_mul_self (k : ℤ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]; norm_num

/-- Predicate characterizing an asynchronous sigma-delta modulator (ASDM) trigger sequence
`t : ℤ → ℝ` with Schmitt trigger threshold `δ` and bias `b` driven by input `x : ℝ → ℝ`. -/
def IsASDMTriggerSeq (δ b : ℝ) (x : ℝ → ℝ) (t : ℤ → ℝ) : Prop :=
  t 0 = 0 ∧ StrictMono t ∧
    ∀ k : ℤ, IntervalIntegrable x volume (t k) (t (k + 1)) ∧
      (∫ s in t k..t (k + 1), x s) = asdmCharge δ b t k

/-- Definitional unfolding of `IsASDMTriggerSeq`. -/
theorem isASDMTriggerSeq_def (δ b : ℝ) (x : ℝ → ℝ) (t : ℤ → ℝ) :
    IsASDMTriggerSeq δ b x t =
      (t 0 = 0 ∧ StrictMono t ∧
        ∀ k : ℤ, IntervalIntegrable x volume (t k) (t (k + 1)) ∧
          (∫ s in t k..t (k + 1), x s) = asdmCharge δ b t k) := by rfl

/-- Logical characterization of `IsASDMTriggerSeq`. -/
@[simp, grind =]
theorem isASDMTriggerSeq_iff {δ b : ℝ} {x : ℝ → ℝ} {t : ℤ → ℝ} :
    IsASDMTriggerSeq δ b x t ↔
      t 0 = 0 ∧ StrictMono t ∧
        ∀ k : ℤ, IntervalIntegrable x volume (t k) (t (k + 1)) ∧
          (∫ s in t k..t (k + 1), x s) = asdmCharge δ b t k := by rfl

/-- An ASDM trigger sequence is anchored at `t 0 = 0`. -/
theorem IsASDMTriggerSeq.zero {δ b : ℝ} {x : ℝ → ℝ} {t : ℤ → ℝ}
    (ht : IsASDMTriggerSeq δ b x t) : t 0 = 0 := ht.1

/-- An ASDM trigger sequence is strictly increasing on `ℤ`. -/
theorem IsASDMTriggerSeq.strictMono {δ b : ℝ} {x : ℝ → ℝ} {t : ℤ → ℝ}
    (ht : IsASDMTriggerSeq δ b x t) : StrictMono t := ht.2.1

/-- An ASDM input is interval-integrable across each inter-spike interval `[t k, t (k + 1)]`. -/
theorem IsASDMTriggerSeq.intervalIntegrable {δ b : ℝ} {x : ℝ → ℝ} {t : ℤ → ℝ}
    (ht : IsASDMTriggerSeq δ b x t) (k : ℤ) :
    IntervalIntegrable x volume (t k) (t (k + 1)) := (ht.2.2 k).1

/-- On each inter-spike interval `[t k, t (k + 1)]`, `∫ s in t k..t (k + 1), x s` equals
`asdmCharge δ b t k`. -/
theorem IsASDMTriggerSeq.integral_eq {δ b : ℝ} {x : ℝ → ℝ} {t : ℤ → ℝ}
    (ht : IsASDMTriggerSeq δ b x t) (k : ℤ) :
    (∫ s in t k..t (k + 1), x s) = asdmCharge δ b t k := (ht.2.2 k).2

/-- Equivalence between `(∫ s in t k..t (k + 1), x s) = asdmCharge δ b t k` and the ASDM
`t`-transform `(∫ s in t k..t (k + 1), (x s + (-1)^k * b)) = (-1)^k * (2 * δ)`. -/
theorem integral_add_bias_iff_eq_asdmCharge {δ b : ℝ} {x : ℝ → ℝ} {t : ℤ → ℝ} {k : ℤ}
    (hint : IntervalIntegrable x volume (t k) (t (k + 1))) :
    (∫ s in t k..t (k + 1), (x s + (-1 : ℝ) ^ k * b)) = (-1 : ℝ) ^ k * (2 * δ) ↔
      (∫ s in t k..t (k + 1), x s) = asdmCharge δ b t k := by
  rw [intervalIntegral.integral_add hint intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, asdmCharge_def]
  constructor <;> intro h <;> linarith

/-- Equivalence between `(∫ s in t k..t (k + 1), x s) = asdmCharge δ b t k` and the normalized
positive-integrand equation `(∫ s in t k..t (k + 1), ((-1)^k * x s + b)) = 2 * δ`. -/
theorem integral_signed_add_bias_iff_eq_asdmCharge {δ b : ℝ} {x : ℝ → ℝ} {t : ℤ → ℝ} {k : ℤ}
    (hint : IntervalIntegrable x volume (t k) (t (k + 1))) :
    (∫ s in t k..t (k + 1), ((-1 : ℝ) ^ k * x s + b)) = 2 * δ ↔
      (∫ s in t k..t (k + 1), x s) = asdmCharge δ b t k := by
  rw [intervalIntegral.integral_add (hint.const_mul ((-1 : ℝ) ^ k)) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    asdmCharge_def]
  have hsq := neg_one_zpow_mul_self k
  constructor
  · intro h
    calc (∫ s in t k..t (k + 1), x s)
        = (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * ∫ s in t k..t (k + 1), x s) := by
            rw [← mul_assoc, hsq, one_mul]
      _ = (-1 : ℝ) ^ k * (2 * δ - (t (k + 1) - t k) * b) := by congr 1; linarith
      _ = (-1 : ℝ) ^ k * (2 * δ) - (-1 : ℝ) ^ k * b * (t (k + 1) - t k) := by ring
  · intro h
    rw [h]
    calc (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * (2 * δ) - (-1 : ℝ) ^ k * b * (t (k + 1) - t k)) +
          (t (k + 1) - t k) * b
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (2 * δ) -
            ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k - 1) * b * (t (k + 1) - t k) := by ring
      _ = 2 * δ := by rw [hsq]; ring

/-- Every ASDM trigger sequence satisfies the `t`-transform integral equation. -/
theorem IsASDMTriggerSeq.integral_add_bias_eq {δ b : ℝ} {x : ℝ → ℝ} {t : ℤ → ℝ}
    (ht : IsASDMTriggerSeq δ b x t) (k : ℤ) :
    (∫ s in t k..t (k + 1), (x s + (-1 : ℝ) ^ k * b)) = (-1 : ℝ) ^ k * (2 * δ) :=
  (integral_add_bias_iff_eq_asdmCharge (ht.intervalIntegrable k)).mpr (ht.integral_eq k)

/-- Every ASDM trigger sequence satisfies `(∫ s in t k..t (k + 1), ((-1)^k * x s + b)) = 2 * δ`. -/
theorem IsASDMTriggerSeq.integral_signed_add_bias_eq {δ b : ℝ} {x : ℝ → ℝ} {t : ℤ → ℝ}
    (ht : IsASDMTriggerSeq δ b x t) (k : ℤ) :
    (∫ s in t k..t (k + 1), ((-1 : ℝ) ^ k * x s + b)) = 2 * δ :=
  (integral_signed_add_bias_iff_eq_asdmCharge (ht.intervalIntegrable k)).mpr (ht.integral_eq k)

/-- Bidirectional characterization of `IsASDMTriggerSeq` via the `t`-transform equation. -/
theorem isASDMTriggerSeq_iff_tTransform (δ b : ℝ) (x : ℝ → ℝ) (t : ℤ → ℝ) :
    IsASDMTriggerSeq δ b x t ↔
      t 0 = 0 ∧ StrictMono t ∧
        ∀ k : ℤ, IntervalIntegrable x volume (t k) (t (k + 1)) ∧
          (∫ s in t k..t (k + 1), (x s + (-1 : ℝ) ^ k * b)) = (-1 : ℝ) ^ k * (2 * δ) := by
  rw [isASDMTriggerSeq_def]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun _ ↦
    and_congr_right fun hint ↦ (integral_add_bias_iff_eq_asdmCharge hint).symm

/-- Bidirectional characterization of `IsASDMTriggerSeq` via the normalized positive-integrand
equation `(∫ s in t k..t (k + 1), ((-1)^k * x s + b)) = 2 * δ`. -/
theorem isASDMTriggerSeq_iff_signed_integral (δ b : ℝ) (x : ℝ → ℝ) (t : ℤ → ℝ) :
    IsASDMTriggerSeq δ b x t ↔
      t 0 = 0 ∧ StrictMono t ∧
        ∀ k : ℤ, IntervalIntegrable x volume (t k) (t (k + 1)) ∧
          (∫ s in t k..t (k + 1), ((-1 : ℝ) ^ k * x s + b)) = 2 * δ := by
  rw [isASDMTriggerSeq_def]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun _ ↦
    and_congr_right fun hint ↦ (integral_signed_add_bias_iff_eq_asdmCharge hint).symm

/-- Bi-infinite cumulative ASDM charge sequence `X(t_k)`, anchored by `asdmSampleX δ b t 0 = 0`
and satisfying `asdmSampleX δ b t (k + 1) - asdmSampleX δ b t k = asdmCharge δ b t k` for all
`k : ℤ`. -/
def asdmSampleX (δ b : ℝ) (t : ℤ → ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then ∑ m ∈ Finset.range k.toNat, asdmCharge δ b t (m : ℤ)
  else -∑ m ∈ Finset.range (-k).toNat, asdmCharge δ b t (k + (m : ℤ))

/-- Definitional unfolding of `asdmSampleX`. -/
theorem asdmSampleX_def (δ b : ℝ) (t : ℤ → ℝ) (k : ℤ) :
    asdmSampleX δ b t k =
      if 0 ≤ k then ∑ m ∈ Finset.range k.toNat, asdmCharge δ b t (m : ℤ)
      else -∑ m ∈ Finset.range (-k).toNat, asdmCharge δ b t (k + (m : ℤ)) := by rfl

/-- At `k = 0`, `asdmSampleX δ b t 0 = 0`. -/
@[simp, grind =]
theorem asdmSampleX_zero (δ b : ℝ) (t : ℤ → ℝ) : asdmSampleX δ b t 0 = 0 := by
  simp [asdmSampleX_def]

/-- For nonnegative integer indices `(k : ℕ)`, `asdmSampleX` equals the finite sum
`∑ m ∈ Finset.range k, asdmCharge δ b t m`. -/
@[simp, grind =]
theorem asdmSampleX_natCast (δ b : ℝ) (t : ℤ → ℝ) (k : ℕ) :
    asdmSampleX δ b t (k : ℤ) = ∑ m ∈ Finset.range k, asdmCharge δ b t (m : ℤ) := by
  simp [asdmSampleX_def]

/-- Exact first-difference recurrence `asdmSampleX δ b t (k + 1) - asdmSampleX δ b t k =
asdmCharge δ b t k` for every `k : ℤ`. -/
@[simp, grind =]
theorem asdmSampleX_add_one_sub (δ b : ℝ) (t : ℤ → ℝ) (k : ℤ) :
    asdmSampleX δ b t (k + 1) - asdmSampleX δ b t k = asdmCharge δ b t k := by
  by_cases hk : 0 ≤ k
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    have hn1 : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [hn1, asdmSampleX_natCast, asdmSampleX_natCast, Finset.sum_range_succ]; ring
  · push Not at hk
    by_cases hk1 : k = -1
    · subst hk1; simp [asdmSampleX_def]
    · have hk_lt : k + 1 < 0 := by omega
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -(k + 1))
      have hnk : (-k).toNat = n + 1 := by omega
      have hnk1 : (-(k + 1)).toNat = n := by omega
      have hnot0 : ¬ (0 ≤ k) := not_le.mpr hk
      have hnot1 : ¬ (0 ≤ k + 1) := not_le.mpr hk_lt
      rw [asdmSampleX_def, asdmSampleX_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot0,
        hnk1, hnk, Finset.sum_range_succ']
      have hshift :
          (∑ m ∈ Finset.range n, asdmCharge δ b t (k + ((m + 1 : ℕ) : ℤ))) =
            ∑ m ∈ Finset.range n, asdmCharge δ b t (k + 1 + (m : ℤ)) :=
        Finset.sum_congr rfl fun m _ ↦ by congr 1; omega
      rw [hshift]
      simp only [Nat.cast_zero, add_zero]; ring

/-- Under `IsASDMTriggerSeq δ b x t`, the input `x` is interval-integrable from `0` to `t k` for
every `k : ℤ`. -/
theorem IsASDMTriggerSeq.intervalIntegrable_zero_to {δ b : ℝ} {x : ℝ → ℝ} {t : ℤ → ℝ}
    (ht : IsASDMTriggerSeq δ b x t) (k : ℤ) :
    IntervalIntegrable x volume 0 (t k) := by
  induction k using Int.induction_on with
  | zero => rw [ht.zero]
  | succ n ih => exact ih.trans (ht.intervalIntegrable (n : ℤ))
  | pred n ih =>
    have hstep : IntervalIntegrable x volume (t (-(n : ℤ))) (t (-(n : ℤ) - 1)) := by
      have h1 := (ht.intervalIntegrable (-(n : ℤ) - 1)).symm
      simpa [sub_add_cancel] using h1
    exact ih.trans hstep

/-- Under `IsASDMTriggerSeq δ b x t`, the cumulative charge sample `asdmSampleX δ b t k` equals
the definite integral `∫ s in 0..t k, x s` for every `k : ℤ`. -/
theorem IsASDMTriggerSeq.asdmSampleX_eq_integral {δ b : ℝ} {x : ℝ → ℝ} {t : ℤ → ℝ}
    (ht : IsASDMTriggerSeq δ b x t) (k : ℤ) :
    asdmSampleX δ b t k = ∫ s in (0 : ℝ)..t k, x s := by
  induction k using Int.induction_on with
  | zero => rw [asdmSampleX_zero, ht.zero, intervalIntegral.integral_same]
  | succ n ih =>
    have hrec := asdmSampleX_add_one_sub δ b t (n : ℤ)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (ht.intervalIntegrable_zero_to (n : ℤ)) (ht.intervalIntegrable (n : ℤ))
    have hchg := ht.integral_eq (n : ℤ)
    linarith
  | pred n ih =>
    have hrec := asdmSampleX_add_one_sub δ b t (-(n : ℤ) - 1)
    have hsub : (-(n : ℤ) - 1) + 1 = -(n : ℤ) := by omega
    rw [hsub] at hrec
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (ht.intervalIntegrable_zero_to (-(n : ℤ) - 1)) (ht.intervalIntegrable (-(n : ℤ) - 1))
    rw [hsub] at hadj
    have hchg := ht.integral_eq (-(n : ℤ) - 1)
    rw [hsub] at hchg
    linarith

/-- Integrated MEDS sample decomposition: if `t` is an ASDM trigger sequence for
`x(s) = g(s) - foldResidual lam h folds s` with continuous `g` and nonnegative fold times, then
`asdmSampleX δ b t k = primG g (t k) - primFoldResidual lam h folds (t k)` for every `k : ℤ`. -/
theorem IsASDMTriggerSeq.asdmSampleX_eq_primG_sub_primFoldResidual {lam h δ b : ℝ} {g : ℝ → ℝ}
    {folds : List (ℝ × ℝ)} {t : ℤ → ℝ} (hg : Continuous g) (hfolds : ∀ p ∈ folds, 0 ≤ p.1)
    (ht : IsASDMTriggerSeq δ b (fun s ↦ g s - foldResidual lam h folds s) t) (k : ℤ) :
    asdmSampleX δ b t k = primG g (t k) - primFoldResidual lam h folds (t k) := by
  rw [ht.asdmSampleX_eq_integral k,
    intervalIntegral.integral_sub (hg.intervalIntegrable (μ := volume) 0 (t k))
      (intervalIntegrable_foldResidual lam h folds 0 (t k)),
    ← primG_def, ← primFoldResidual_eq_integral_of_nonneg lam h hfolds (t k)]

/-! ### Section 5: Nonuniform Finite Differences, Kernels, Thresholds, and Recovery Primitives -/

/-- Standard iterated forward difference operator `Δ^N` on integer-indexed sequences `ℤ → ℝ`. -/
def fwdDiff : ℕ → (ℤ → ℝ) → ℤ → ℝ
  | 0, f, k => f k
  | N + 1, f, k => fwdDiff N f (k + 1) - fwdDiff N f k

/-- Definitional unfolding of `fwdDiff`. -/
theorem fwdDiff_def (N : ℕ) (f : ℤ → ℝ) (k : ℤ) :
    fwdDiff N f k =
      match N with
      | 0 => f k
      | m + 1 => fwdDiff m f (k + 1) - fwdDiff m f k := by cases N <;> rfl

/-- Zeroth-order forward difference is the identity. -/
@[simp, grind =]
theorem fwdDiff_zero (f : ℤ → ℝ) (k : ℤ) : fwdDiff 0 f k = f k := by rfl

/-- Successor recurrence for `fwdDiff`. -/
@[simp, grind =]
theorem fwdDiff_succ (N : ℕ) (f : ℤ → ℝ) (k : ℤ) :
    fwdDiff (N + 1) f k = fwdDiff N f (k + 1) - fwdDiff N f k := by rfl

/-- First-order forward difference `Δ^1 f[k] = f(k + 1) - f(k)`. -/
theorem fwdDiff_one (f : ℤ → ℝ) (k : ℤ) : fwdDiff 1 f k = f (k + 1) - f k := by rfl

/-- Additivity of `fwdDiff`. -/
theorem fwdDiff_add (N : ℕ) (f g : ℤ → ℝ) (k : ℤ) :
    fwdDiff N (fun m ↦ f m + g m) k = fwdDiff N f k + fwdDiff N g k := by
  induction N generalizing k with
  | zero => simp
  | succ m ih => rw [fwdDiff_succ, fwdDiff_succ, fwdDiff_succ, ih, ih]; ring

/-- Subtraction linearity of `fwdDiff`. -/
theorem fwdDiff_sub (N : ℕ) (f g : ℤ → ℝ) (k : ℤ) :
    fwdDiff N (fun m ↦ f m - g m) k = fwdDiff N f k - fwdDiff N g k := by
  induction N generalizing k with
  | zero => simp
  | succ m ih => rw [fwdDiff_succ, fwdDiff_succ, fwdDiff_succ, ih, ih]; ring

/-- Scalar homogeneity of `fwdDiff`. -/
theorem fwdDiff_smul (N : ℕ) (c : ℝ) (f : ℤ → ℝ) (k : ℤ) :
    fwdDiff N (fun m ↦ c * f m) k = c * fwdDiff N f k := by
  induction N generalizing k with
  | zero => simp
  | succ m ih => rw [fwdDiff_succ, fwdDiff_succ, ih, ih]; ring

/-- Forward differences of positive order `1 ≤ N` annihilate constant sequences. -/
theorem fwdDiff_const_eq_zero {N : ℕ} (hN : 1 ≤ N) (c : ℝ) (k : ℤ) :
    fwdDiff N (fun _ ↦ c) k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  clear hN
  induction m generalizing k with
  | zero => simp
  | succ n ih => rw [fwdDiff_succ, ih (k + 1), ih k, sub_self]

/-- Divided-difference nonuniform finite difference operator `𝒟^N` associated with grid
`t : ℤ → ℝ`. -/
def nonuniformDiff (t : ℤ → ℝ) : ℕ → (ℤ → ℝ) → ℤ → ℝ
  | 0, f, k => f k
  | N + 1, f, k =>
    (nonuniformDiff t N f (k + 1) - nonuniformDiff t N f k) / (t (k + (N + 1 : ℕ)) - t k)

/-- Definitional unfolding of `nonuniformDiff`. -/
theorem nonuniformDiff_def (t : ℤ → ℝ) (N : ℕ) (f : ℤ → ℝ) (k : ℤ) :
    nonuniformDiff t N f k =
      match N with
      | 0 => f k
      | m + 1 =>
        (nonuniformDiff t m f (k + 1) - nonuniformDiff t m f k) /
          (t (k + (m + 1 : ℕ)) - t k) := by cases N <;> rfl

/-- Zeroth-order nonuniform difference is the identity. -/
@[simp, grind =]
theorem nonuniformDiff_zero (t : ℤ → ℝ) (f : ℤ → ℝ) (k : ℤ) :
    nonuniformDiff t 0 f k = f k := by rfl

/-- Successor recurrence for `nonuniformDiff`. -/
@[simp, grind =]
theorem nonuniformDiff_succ (t : ℤ → ℝ) (N : ℕ) (f : ℤ → ℝ) (k : ℤ) :
    nonuniformDiff t (N + 1) f k =
      (nonuniformDiff t N f (k + 1) - nonuniformDiff t N f k) /
        (t (k + (N + 1 : ℕ)) - t k) := by rfl

/-- First-order nonuniform difference `(f (k + 1) - f k) / (t (k + 1) - t k)`. -/
theorem nonuniformDiff_one (t : ℤ → ℝ) (f : ℤ → ℝ) (k : ℤ) :
    nonuniformDiff t 1 f k = (f (k + 1) - f k) / (t (k + 1) - t k) := by simp

/-- Additivity of `nonuniformDiff`. -/
theorem nonuniformDiff_add (t : ℤ → ℝ) (N : ℕ) (f g : ℤ → ℝ) (k : ℤ) :
    nonuniformDiff t N (fun m ↦ f m + g m) k =
      nonuniformDiff t N f k + nonuniformDiff t N g k := by
  induction N generalizing k with
  | zero => simp
  | succ m ih =>
    rw [nonuniformDiff_succ, nonuniformDiff_succ, nonuniformDiff_succ, ih, ih]; ring

/-- Negation linearity of `nonuniformDiff`. -/
theorem nonuniformDiff_neg (t : ℤ → ℝ) (N : ℕ) (f : ℤ → ℝ) (k : ℤ) :
    nonuniformDiff t N (fun m ↦ -f m) k = -nonuniformDiff t N f k := by
  induction N generalizing k with
  | zero => simp
  | succ m ih => rw [nonuniformDiff_succ, nonuniformDiff_succ, ih, ih]; ring

/-- Subtraction linearity of `nonuniformDiff`. -/
theorem nonuniformDiff_sub (t : ℤ → ℝ) (N : ℕ) (f g : ℤ → ℝ) (k : ℤ) :
    nonuniformDiff t N (fun m ↦ f m - g m) k =
      nonuniformDiff t N f k - nonuniformDiff t N g k := by
  induction N generalizing k with
  | zero => simp
  | succ m ih =>
    rw [nonuniformDiff_succ, nonuniformDiff_succ, nonuniformDiff_succ, ih, ih]; ring

/-- Scalar homogeneity of `nonuniformDiff`. -/
theorem nonuniformDiff_smul (t : ℤ → ℝ) (N : ℕ) (c : ℝ) (f : ℤ → ℝ) (k : ℤ) :
    nonuniformDiff t N (fun m ↦ c * f m) k = c * nonuniformDiff t N f k := by
  induction N generalizing k with
  | zero => simp
  | succ m ih => rw [nonuniformDiff_succ, nonuniformDiff_succ, ih, ih]; ring

/-- Nonuniform differences annihilate the identically zero sequence at all orders `N : ℕ`. -/
@[simp, grind =]
theorem nonuniformDiff_zero_fun (t : ℤ → ℝ) (N : ℕ) (k : ℤ) :
    nonuniformDiff t N (fun _ ↦ 0) k = 0 := by
  induction N generalizing k with
  | zero => simp
  | succ m ih => rw [nonuniformDiff_succ, ih (k + 1), ih k, sub_self, zero_div]

/-- Finite-sum linearity of `nonuniformDiff`. -/
theorem nonuniformDiff_finset_sum {ι : Type*} (t : ℤ → ℝ) (N : ℕ) (s : Finset ι)
    (f : ι → ℤ → ℝ) (k : ℤ) :
    nonuniformDiff t N (fun m ↦ ∑ i ∈ s, f i m) k =
      ∑ i ∈ s, nonuniformDiff t N (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ihs =>
    simp only [Finset.sum_insert ha]
    rw [nonuniformDiff_add, ihs]

/-- Nonuniform differences of positive order `1 ≤ N` annihilate constant sequences. -/
theorem nonuniformDiff_const_eq_zero (t : ℤ → ℝ) {N : ℕ} (hN : 1 ≤ N) (c : ℝ) (k : ℤ) :
    nonuniformDiff t N (fun _ ↦ c) k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  clear hN
  induction m generalizing k with
  | zero => simp
  | succ n ih => rw [nonuniformDiff_succ, ih (k + 1), ih k, sub_self, zero_div]

/-- Locality of `nonuniformDiff`: `nonuniformDiff t N f k` depends only on the stencil values
`f j` for `j ∈ Set.Icc k (k + N)`. -/
theorem nonuniformDiff_congr_Icc (t : ℤ → ℝ) (N : ℕ) {f g : ℤ → ℝ} {k : ℤ}
    (hfg : ∀ j ∈ Set.Icc k (k + (N : ℤ)), f j = g j) :
    nonuniformDiff t N f k = nonuniformDiff t N g k := by
  induction N generalizing k with
  | zero => exact hfg k ⟨le_rfl, by omega⟩
  | succ m ih =>
    rw [nonuniformDiff_succ, nonuniformDiff_succ]
    have h1 : nonuniformDiff t m f (k + 1) = nonuniformDiff t m g (k + 1) :=
      ih fun j ⟨hj1, hj2⟩ ↦ hfg j ⟨by omega, by omega⟩
    have h2 : nonuniformDiff t m f k = nonuniformDiff t m g k :=
      ih fun j ⟨hj1, hj2⟩ ↦ hfg j ⟨hj1, by omega⟩
    rw [h1, h2]

/-- Nonuniform fold-response kernel `μ_l^N[k]` defined for `N ≥ 2` by
`μ_l^2[k] = 𝟏_{k = l - 1} / (t (k + 2) - t k)` and the divided-difference step dividing by
`t (k + N + 1) - t k` (and set to `0` for `N < 2`). -/
def muKernel (t : ℤ → ℝ) (l : ℤ) : ℕ → ℤ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | 2, k => if k = l - 1 then 1 / (t (k + 2) - t k) else 0
  | N + 3, k =>
    (muKernel t l (N + 2) (k + 1) - muKernel t l (N + 2) k) / (t (k + (N + 3 : ℕ)) - t k)

/-- Definitional unfolding of `muKernel`. -/
theorem muKernel_def (t : ℤ → ℝ) (l : ℤ) (N : ℕ) (k : ℤ) :
    muKernel t l N k =
      match N with
      | 0 => 0
      | 1 => 0
      | 2 => if k = l - 1 then 1 / (t (k + 2) - t k) else 0
      | m + 3 =>
        (muKernel t l (m + 2) (k + 1) - muKernel t l (m + 2) k) /
          (t (k + (m + 3 : ℕ)) - t k) := by rcases N with _ | _ | _ | m <;> rfl

/-- `muKernel` vanishes at order `0`. -/
@[simp, grind =]
theorem muKernel_zero (t : ℤ → ℝ) (l k : ℤ) : muKernel t l 0 k = 0 := by rfl

/-- `muKernel` vanishes at order `1`. -/
@[simp, grind =]
theorem muKernel_one (t : ℤ → ℝ) (l k : ℤ) : muKernel t l 1 k = 0 := by rfl

/-- Base formula for `muKernel` at order `N = 2`. -/
@[simp, grind =]
theorem muKernel_two (t : ℤ → ℝ) (l k : ℤ) :
    muKernel t l 2 k = if k = l - 1 then 1 / (t (k + 2) - t k) else 0 := by rfl

/-- Divided-difference recurrence for `muKernel` for all `2 ≤ N`. -/
@[simp, grind =]
theorem muKernel_succ (t : ℤ → ℝ) (l : ℤ) {N : ℕ} (hN : 2 ≤ N) (k : ℤ) :
    muKernel t l (N + 1) k =
      (muKernel t l N (k + 1) - muKernel t l N k) / (t (k + (N + 1 : ℕ)) - t k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN; rfl

/-- Companion nonuniform fold-response kernel `β_l^N[k]` defined for `N ≥ 2` by
`β_l^2[k] = 𝟏_{k = l} / (t (k + 2) - t k)` and the divided-difference step dividing by
`t (k + N + 1) - t k` (and set to `0` for `N < 2`). -/
def betaKernel (t : ℤ → ℝ) (l : ℤ) : ℕ → ℤ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | 2, k => if k = l then 1 / (t (k + 2) - t k) else 0
  | N + 3, k =>
    (betaKernel t l (N + 2) (k + 1) - betaKernel t l (N + 2) k) / (t (k + (N + 3 : ℕ)) - t k)

/-- Definitional unfolding of `betaKernel`. -/
theorem betaKernel_def (t : ℤ → ℝ) (l : ℤ) (N : ℕ) (k : ℤ) :
    betaKernel t l N k =
      match N with
      | 0 => 0
      | 1 => 0
      | 2 => if k = l then 1 / (t (k + 2) - t k) else 0
      | m + 3 =>
        (betaKernel t l (m + 2) (k + 1) - betaKernel t l (m + 2) k) /
          (t (k + (m + 3 : ℕ)) - t k) := by rcases N with _ | _ | _ | m <;> rfl

/-- `betaKernel` vanishes at order `0`. -/
@[simp, grind =]
theorem betaKernel_zero (t : ℤ → ℝ) (l k : ℤ) : betaKernel t l 0 k = 0 := by rfl

/-- `betaKernel` vanishes at order `1`. -/
@[simp, grind =]
theorem betaKernel_one (t : ℤ → ℝ) (l k : ℤ) : betaKernel t l 1 k = 0 := by rfl

/-- Base formula for `betaKernel` at order `N = 2`. -/
@[simp, grind =]
theorem betaKernel_two (t : ℤ → ℝ) (l k : ℤ) :
    betaKernel t l 2 k = if k = l then 1 / (t (k + 2) - t k) else 0 := by rfl

/-- Divided-difference recurrence for `betaKernel` for all `2 ≤ N`. -/
@[simp, grind =]
theorem betaKernel_succ (t : ℤ → ℝ) (l : ℤ) {N : ℕ} (hN : 2 ≤ N) (k : ℤ) :
    betaKernel t l (N + 1) k =
      (betaKernel t l N (k + 1) - betaKernel t l N k) / (t (k + (N + 1 : ℕ)) - t k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN; rfl

/-- Shift symmetry relating `betaKernel` and `muKernel`:
`betaKernel t l N k = muKernel t (l + 1) N k` for all `N : ℕ` and `l, k : ℤ`. -/
theorem betaKernel_eq_muKernel_add_one (t : ℤ → ℝ) (l : ℤ) (N : ℕ) (k : ℤ) :
    betaKernel t l N k = muKernel t (l + 1) N k := by
  rcases lt_or_ge N 2 with hlt | hge
  · interval_cases N <;> simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hge
    clear hge
    induction m generalizing k with
    | zero => simp [add_sub_cancel_right]
    | succ n ih =>
      have hn : 2 ≤ n + 2 := by omega
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, betaKernel_succ t l hn,
        muKernel_succ t (l + 1) hn, ih (k + 1), ih k]

/-- Left stencil envelope coefficient `ϕ_{0,l}` used in the adaptive threshold `Ψ^N`. -/
def phi0 (t : ℤ → ℝ) (N : ℕ) (l : ℤ) : ℝ :=
  |muKernel t l N (l - (N : ℤ) + 1)| * |betaKernel t l N (l - (N : ℤ) + 2)| /
    (|muKernel t l N (l - (N : ℤ) + 1)| + |betaKernel t l N (l - (N : ℤ) + 2)| +
      |muKernel t l N (l - (N : ℤ) + 2)|)

/-- Definitional unfolding of `phi0`. -/
theorem phi0_def (t : ℤ → ℝ) (N : ℕ) (l : ℤ) :
    phi0 t N l =
      |muKernel t l N (l - (N : ℤ) + 1)| * |betaKernel t l N (l - (N : ℤ) + 2)| /
        (|muKernel t l N (l - (N : ℤ) + 1)| + |betaKernel t l N (l - (N : ℤ) + 2)| +
          |muKernel t l N (l - (N : ℤ) + 2)|) := by rfl

/-- Evaluation formula for `phi0`. -/
@[simp, grind =]
theorem phi0_apply (t : ℤ → ℝ) (N : ℕ) (l : ℤ) :
    phi0 t N l =
      |muKernel t l N (l - (N : ℤ) + 1)| * |betaKernel t l N (l - (N : ℤ) + 2)| /
        (|muKernel t l N (l - (N : ℤ) + 1)| + |betaKernel t l N (l - (N : ℤ) + 2)| +
          |muKernel t l N (l - (N : ℤ) + 2)|) := by rfl

/-- Right stencil envelope coefficient `ϕ_{1,l}` used in the adaptive threshold `Ψ^N`. -/
def phi1 (t : ℤ → ℝ) (N : ℕ) (l : ℤ) : ℝ :=
  |muKernel t l N (l - 1)| * |betaKernel t l N l| /
    (|muKernel t l N (l - 1)| + |betaKernel t l N l| + |betaKernel t l N (l - 1)|)

/-- Definitional unfolding of `phi1`. -/
theorem phi1_def (t : ℤ → ℝ) (N : ℕ) (l : ℤ) :
    phi1 t N l =
      |muKernel t l N (l - 1)| * |betaKernel t l N l| /
        (|muKernel t l N (l - 1)| + |betaKernel t l N l| + |betaKernel t l N (l - 1)|) := by rfl

/-- Evaluation formula for `phi1`. -/
@[simp, grind =]
theorem phi1_apply (t : ℤ → ℝ) (N : ℕ) (l : ℤ) :
    phi1 t N l =
      |muKernel t l N (l - 1)| * |betaKernel t l N l| /
        (|muKernel t l N (l - 1)| + |betaKernel t l N l| + |betaKernel t l N (l - 1)|) := by rfl

/-- Repaired time-varying detection threshold `Ψ^N[k]` with index `phi1 t N (k + 1)` matching
`k = K_1 - 1 ⇔ K_1 = k + 1` for all `N ≥ 2`. -/
def psiThreshold (lam h : ℝ) (t : ℤ → ℝ) (N : ℕ) (k : ℤ) : ℝ :=
  lambdaH lam h *
    min (min (phi0 t N (k + (N : ℤ) - 1)) (phi0 t N (k + (N : ℤ) - 2)))
      (min (phi1 t N (k + 1)) (phi1 t N k))

/-- Definitional unfolding of `psiThreshold`. -/
theorem psiThreshold_def (lam h : ℝ) (t : ℤ → ℝ) (N : ℕ) (k : ℤ) :
    psiThreshold lam h t N k =
      lambdaH lam h *
        min (min (phi0 t N (k + (N : ℤ) - 1)) (phi0 t N (k + (N : ℤ) - 2)))
          (min (phi1 t N (k + 1)) (phi1 t N k)) := by rfl

/-- Evaluation formula for `psiThreshold`. -/
@[simp, grind =]
theorem psiThreshold_apply (lam h : ℝ) (t : ℤ → ℝ) (N : ℕ) (k : ℤ) :
    psiThreshold lam h t N k =
      lambdaH lam h *
        min (min (phi0 t N (k + (N : ℤ) - 1)) (phi0 t N (k + (N : ℤ) - 2)))
          (min (phi1 t N (k + 1)) (phi1 t N k)) := by rfl

/-- Literal threshold formula from the compiled text with `phi1 t N (k - 1)` in place of
`phi1 t N (k + 1)`. -/
def psiThresholdPaper (lam h : ℝ) (t : ℤ → ℝ) (N : ℕ) (k : ℤ) : ℝ :=
  lambdaH lam h *
    min (min (phi0 t N (k + (N : ℤ) - 1)) (phi0 t N (k + (N : ℤ) - 2)))
      (min (phi1 t N (k - 1)) (phi1 t N k))

/-- Definitional unfolding of `psiThresholdPaper`. -/
theorem psiThresholdPaper_def (lam h : ℝ) (t : ℤ → ℝ) (N : ℕ) (k : ℤ) :
    psiThresholdPaper lam h t N k =
      lambdaH lam h *
        min (min (phi0 t N (k + (N : ℤ) - 1)) (phi0 t N (k + (N : ℤ) - 2)))
          (min (phi1 t N (k - 1)) (phi1 t N k)) := by rfl

/-- Evaluation formula for `psiThresholdPaper`. -/
@[simp, grind =]
theorem psiThresholdPaper_apply (lam h : ℝ) (t : ℤ → ℝ) (N : ℕ) (k : ℤ) :
    psiThresholdPaper lam h t N k =
      lambdaH lam h *
        min (min (phi0 t N (k + (N : ℤ) - 1)) (phi0 t N (k + (N : ℤ) - 2)))
          (min (phi1 t N (k - 1)) (phi1 t N k)) := by rfl

/-- Exceedance index set `{k : ℤ | psiThreshold lam h t N k ≤ |nonuniformDiff t N X k|}`. -/
def exceedanceSet (lam h : ℝ) (t : ℤ → ℝ) (N : ℕ) (X : ℤ → ℝ) : Set ℤ :=
  {k : ℤ | psiThreshold lam h t N k ≤ |nonuniformDiff t N X k|}

/-- Definitional unfolding of `exceedanceSet`. -/
theorem exceedanceSet_def (lam h : ℝ) (t : ℤ → ℝ) (N : ℕ) (X : ℤ → ℝ) :
    exceedanceSet lam h t N X =
      {k : ℤ | psiThreshold lam h t N k ≤ |nonuniformDiff t N X k|} := by rfl

/-- Membership characterization for `exceedanceSet`. -/
@[simp, grind =]
theorem mem_exceedanceSet_iff (lam h : ℝ) (t : ℤ → ℝ) (N : ℕ) (X : ℤ → ℝ) (k : ℤ) :
    k ∈ exceedanceSet lam h t N X ↔
      psiThreshold lam h t N k ≤ |nonuniformDiff t N X k| := by rfl

/-- Exceedance index set using the literal threshold `psiThresholdPaper`. -/
def exceedanceSetPaper (lam h : ℝ) (t : ℤ → ℝ) (N : ℕ) (X : ℤ → ℝ) : Set ℤ :=
  {k : ℤ | psiThresholdPaper lam h t N k ≤ |nonuniformDiff t N X k|}

/-- Definitional unfolding of `exceedanceSetPaper`. -/
theorem exceedanceSetPaper_def (lam h : ℝ) (t : ℤ → ℝ) (N : ℕ) (X : ℤ → ℝ) :
    exceedanceSetPaper lam h t N X =
      {k : ℤ | psiThresholdPaper lam h t N k ≤ |nonuniformDiff t N X k|} := by rfl

/-- Membership characterization for `exceedanceSetPaper`. -/
@[simp, grind =]
theorem mem_exceedanceSetPaper_iff (lam h : ℝ) (t : ℤ → ℝ) (N : ℕ) (X : ℤ → ℝ) (k : ℤ) :
    k ∈ exceedanceSetPaper lam h t N X ↔
      psiThresholdPaper lam h t N k ≤ |nonuniformDiff t N X k| := by rfl

/-- Estimated folding sign `s̃ = -realSign (nonuniformDiff t N X km)` at cluster minimum `km`. -/
def estFoldSign (t : ℤ → ℝ) (N : ℕ) (X : ℤ → ℝ) (km : ℤ) : ℝ :=
  -realSign (nonuniformDiff t N X km)

/-- Definitional unfolding of `estFoldSign`. -/
theorem estFoldSign_def (t : ℤ → ℝ) (N : ℕ) (X : ℤ → ℝ) (km : ℤ) :
    estFoldSign t N X km = -realSign (nonuniformDiff t N X km) := by rfl

/-- Evaluation formula for `estFoldSign`. -/
@[simp, grind =]
theorem estFoldSign_apply (t : ℤ → ℝ) (N : ℕ) (X : ℤ → ℝ) (km : ℤ) :
    estFoldSign t N X km = -realSign (nonuniformDiff t N X km) := by rfl

/-- Estimated folding time `τ̃` computed from cluster endpoints `(km, kM)` and difference order `N`
according to the three span cases `kM - km = N - 1`, `N - 2`, or `N - 3`. -/
def estFoldTime (t : ℤ → ℝ) (N : ℕ) (km kM : ℤ) : ℝ :=
  if kM - km = (N : ℤ) - 1 then (t kM + t (kM + 1)) / 2
  else if kM - km = (N : ℤ) - 2 then t (kM + 1)
  else (t (kM + 1) + t (kM + 2)) / 2

/-- Definitional unfolding of `estFoldTime`. -/
theorem estFoldTime_def (t : ℤ → ℝ) (N : ℕ) (km kM : ℤ) :
    estFoldTime t N km kM =
      if kM - km = (N : ℤ) - 1 then (t kM + t (kM + 1)) / 2
      else if kM - km = (N : ℤ) - 2 then t (kM + 1)
      else (t (kM + 1) + t (kM + 2)) / 2 := by rfl

/-- Evaluation of `estFoldTime` in Case 1 (`kM - km = N - 1`). -/
@[simp, grind =]
theorem estFoldTime_of_sub_eq_sub_one (t : ℤ → ℝ) (N : ℕ) {km kM : ℤ}
    (h : kM - km = (N : ℤ) - 1) :
    estFoldTime t N km kM = (t kM + t (kM + 1)) / 2 := by
  rw [estFoldTime_def, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]

/-- Evaluation of `estFoldTime` in Case 2 (`kM - km = N - 2`). -/
@[simp, grind =]
theorem estFoldTime_of_sub_eq_sub_two (t : ℤ → ℝ) (N : ℕ) {km kM : ℤ}
    (h : kM - km = (N : ℤ) - 2) :
    estFoldTime t N km kM = t (kM + 1) := by
  have hne1 : kM - km ≠ (N : ℤ) - 1 := by omega
  rw [estFoldTime_def, ite_eq_right_iff.mpr fun hc ↦ absurd hc hne1,
    ite_eq_left_iff.mpr fun hc ↦ absurd h hc]

/-- Evaluation of `estFoldTime` in Case 3 (`kM - km = N - 3`). -/
@[simp, grind =]
theorem estFoldTime_of_sub_eq_sub_three (t : ℤ → ℝ) (N : ℕ) {km kM : ℤ}
    (h : kM - km = (N : ℤ) - 3) :
    estFoldTime t N km kM = (t (kM + 1) + t (kM + 2)) / 2 := by
  have hne1 : kM - km ≠ (N : ℤ) - 1 := by omega
  have hne2 : kM - km ≠ (N : ℤ) - 2 := by omega
  rw [estFoldTime_def, ite_eq_right_iff.mpr fun hc ↦ absurd hc hne1,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc hne2]

private lemma finset_max'_congr {S₁ S₂ : Finset ℤ} (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty)
    (h : S₁ = S₂) : S₁.max' h₁ = S₂.max' h₂ := by
  subst h; rfl

/-- Sequential greedy clustering of a finite exceedance set `S : Finset ℤ` into endpoint pairs
`(km, kM)` of width at most `N - 1`. -/
def sequentialClusters (N : ℕ) (S : Finset ℤ) : List (ℤ × ℤ) :=
  if hS : S.Nonempty then
    let km : ℤ := S.min' hS
    let W : Finset ℤ := S.filter fun k ↦ k ≤ max km (km + (N : ℤ) - 1)
    have hkm_W : km ∈ W := Finset.mem_filter.mpr ⟨Finset.min'_mem S hS, le_max_left _ _⟩
    let kM : ℤ := W.max' ⟨km, hkm_W⟩
    (km, kM) :: sequentialClusters N (S.filter fun k ↦ kM < k)
  else []
termination_by S.card
decreasing_by
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (Finset.filter_subset _ S) |>.mpr ?_)
  refine ⟨S.min' hS, Finset.min'_mem S hS, ?_⟩
  rw [Finset.mem_filter, not_and]
  intro _
  have hkm_mem : S.min' hS ∈ S.filter fun k ↦ k ≤ max (S.min' hS) (S.min' hS + (N : ℤ) - 1) :=
    Finset.mem_filter.mpr ⟨Finset.min'_mem S hS, le_max_left _ _⟩
  have hle : S.min' hS ≤
      (S.filter fun k ↦ k ≤ max (S.min' hS) (S.min' hS + (N : ℤ) - 1)).max' ⟨S.min' hS, hkm_mem⟩ :=
    Finset.le_max' _ _ hkm_mem
  exact not_lt.mpr hle

/-- On the empty exceedance set, `sequentialClusters` returns `[]`. -/
@[simp, grind =]
theorem sequentialClusters_empty (N : ℕ) : sequentialClusters N ∅ = [] := by
  rw [sequentialClusters.eq_def]; simp

/-- Unfolding equation for `sequentialClusters` on any nonempty `S : Finset ℤ` when `1 ≤ N`. -/
theorem sequentialClusters_of_nonempty {N : ℕ} (hN : 1 ≤ N) {S : Finset ℤ} (hS : S.Nonempty) :
    let km := S.min' hS
    let hW : (S.filter fun k ↦ k ≤ km + (N : ℤ) - 1).Nonempty :=
      ⟨km, Finset.mem_filter.mpr ⟨Finset.min'_mem S hS, by omega⟩⟩
    let kM := (S.filter fun k ↦ k ≤ km + (N : ℤ) - 1).max' hW
    sequentialClusters N S = (km, kM) :: sequentialClusters N (S.filter fun k ↦ kM < k) := by
  dsimp only
  conv_lhs => rw [sequentialClusters.eq_def]
  rw [dite_eq_left_of_eq_true (eq_true hS)]
  have hmax : max (S.min' hS) (S.min' hS + (N : ℤ) - 1) = S.min' hS + (N : ℤ) - 1 :=
    max_eq_right (by omega)
  have hfilt :
      (S.filter fun k ↦ k ≤ max (S.min' hS) (S.min' hS + (N : ℤ) - 1)) =
        (S.filter fun k ↦ k ≤ S.min' hS + (N : ℤ) - 1) := by simp only [hmax]
  have hmax_eq :
      (S.filter fun k ↦ k ≤ max (S.min' hS) (S.min' hS + (N : ℤ) - 1)).max'
          ⟨S.min' hS, Finset.mem_filter.mpr ⟨Finset.min'_mem S hS, le_max_left _ _⟩⟩ =
        (S.filter fun k ↦ k ≤ S.min' hS + (N : ℤ) - 1).max'
          ⟨S.min' hS, Finset.mem_filter.mpr ⟨Finset.min'_mem S hS, by omega⟩⟩ :=
    finset_max'_congr _ _ hfilt
  dsimp only
  rw [hmax_eq]

/-- Greedy separation step: if `S₁` is nonempty, lies inside `[min' S₁, min' S₁ + N - 1]`, and
every element of `S₂` strictly exceeds `min' S₁ + N - 1`, then `sequentialClusters N (S₁ ∪ S₂)`
peels off `(S₁.min' hS₁, S₁.max' hS₁)` and recurses on `S₂`. -/
theorem sequentialClusters_union_cons {N : ℕ} (hN : 1 ≤ N) {S₁ S₂ : Finset ℤ}
    (hS₁ : S₁.Nonempty)
    (hS₁_ub : ∀ k ∈ S₁, k ≤ S₁.min' hS₁ + (N : ℤ) - 1)
    (hS₂_lb : ∀ k ∈ S₂, S₁.min' hS₁ + (N : ℤ) - 1 < k) :
    sequentialClusters N (S₁ ∪ S₂) =
      (S₁.min' hS₁, S₁.max' hS₁) :: sequentialClusters N S₂ := by
  have hU : (S₁ ∪ S₂).Nonempty := hS₁.mono Finset.subset_union_left
  have hmin : (S₁ ∪ S₂).min' hU = S₁.min' hS₁ := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.min'_mem S₁ hS₁))
    · refine Finset.le_min' _ _ _ fun k hk ↦ ?_
      rcases Finset.mem_union.mp hk with hk₁ | hk₂
      · exact Finset.min'_le S₁ k hk₁
      · have hgt := hS₂_lb k hk₂; omega
  have hstep := sequentialClusters_of_nonempty hN hU
  dsimp only at hstep
  have hW_eq :
      ((S₁ ∪ S₂).filter fun k ↦ k ≤ (S₁ ∪ S₂).min' hU + (N : ℤ) - 1) = S₁ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_union, hmin]
    exact ⟨fun ⟨h12, hle⟩ ↦ h12.elim id fun hk₂ ↦ absurd hle (not_le.mpr (hS₂_lb k hk₂)),
      fun hk₁ ↦ ⟨Or.inl hk₁, hS₁_ub k hk₁⟩⟩
  have hmax :
      ((S₁ ∪ S₂).filter fun k ↦ k ≤ (S₁ ∪ S₂).min' hU + (N : ℤ) - 1).max'
          ⟨(S₁ ∪ S₂).min' hU, Finset.mem_filter.mpr ⟨Finset.min'_mem _ hU, by omega⟩⟩ =
        S₁.max' hS₁ :=
    finset_max'_congr _ _ hW_eq
  have htail_eq : ((S₁ ∪ S₂).filter fun k ↦ S₁.max' hS₁ < k) = S₂ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_union]
    refine ⟨fun ⟨h12, hgt⟩ ↦ h12.elim
        (fun hk₁ ↦ absurd (Finset.le_max' S₁ k hk₁) (not_le.mpr hgt)) id,
      fun hk₂ ↦ ⟨Or.inr hk₂, ?_⟩⟩
    have h1 := hS₁_ub (S₁.max' hS₁) (Finset.max'_mem S₁ hS₁)
    have h2 := hS₂_lb k hk₂
    omega
  rw [hstep, hmax, htail_eq, hmin]

/-- ASDM inter-spike aspect ratio `C = (b + lam) / (b - lam)`. -/
def asdmRatioC (lam b : ℝ) : ℝ := (b + lam) / (b - lam)

/-- Definitional unfolding of `asdmRatioC`. -/
theorem asdmRatioC_def (lam b : ℝ) : asdmRatioC lam b = (b + lam) / (b - lam) := by rfl

/-- Evaluation formula for `asdmRatioC`. -/
@[simp, grind =]
theorem asdmRatioC_apply (lam b : ℝ) : asdmRatioC lam b = (b + lam) / (b - lam) := by rfl

/-- First sufficient recovery condition `S_1`:
`((C^2 / (b - lam)) * (2 * δ * Ω * e))^(N - 1) * gInf < lambdaH lam h / (C * N * e)`. -/
def S1Cond (lam h δ b Ω : ℝ) (N : ℕ) (gInf : ℝ) : Prop :=
  ((asdmRatioC lam b) ^ 2 / (b - lam) * (2 * δ * Ω * Real.exp 1)) ^ (N - 1) * gInf <
    lambdaH lam h / (asdmRatioC lam b * (N : ℝ) * Real.exp 1)

/-- Definitional unfolding of `S1Cond`. -/
theorem S1Cond_def (lam h δ b Ω : ℝ) (N : ℕ) (gInf : ℝ) :
    S1Cond lam h δ b Ω N gInf =
      (((asdmRatioC lam b) ^ 2 / (b - lam) * (2 * δ * Ω * Real.exp 1)) ^ (N - 1) * gInf <
        lambdaH lam h / (asdmRatioC lam b * (N : ℝ) * Real.exp 1)) := by rfl

/-- Logical characterization of `S1Cond`. -/
@[simp, grind =]
theorem S1Cond_iff {lam h δ b Ω : ℝ} {N : ℕ} {gInf : ℝ} :
    S1Cond lam h δ b Ω N gInf ↔
      ((asdmRatioC lam b) ^ 2 / (b - lam) * (2 * δ * Ω * Real.exp 1)) ^ (N - 1) * gInf <
        lambdaH lam h / (asdmRatioC lam b * (N : ℝ) * Real.exp 1) := by rfl

/-- Second sufficient recovery condition `S_2` (`N`-interval fold separation):
`N * (2 * δ * Ω * gInf / (b - lam)) ≤ hStar lam h`. -/
def S2Cond (lam h δ b Ω : ℝ) (N : ℕ) (gInf : ℝ) : Prop :=
  (N : ℝ) * (2 * δ * Ω * gInf / (b - lam)) ≤ hStar lam h

/-- Definitional unfolding of `S2Cond`. -/
theorem S2Cond_def (lam h δ b Ω : ℝ) (N : ℕ) (gInf : ℝ) :
    S2Cond lam h δ b Ω N gInf =
      ((N : ℝ) * (2 * δ * Ω * gInf / (b - lam)) ≤ hStar lam h) := by rfl

/-- Logical characterization of `S2Cond`. -/
@[simp, grind =]
theorem S2Cond_iff {lam h δ b Ω : ℝ} {N : ℕ} {gInf : ℝ} :
    S2Cond lam h δ b Ω N gInf ↔
      (N : ℝ) * (2 * δ * Ω * gInf / (b - lam)) ≤ hStar lam h := by rfl

/-- Strengthened `(N + 1)`-interval fold-separation condition ensuring greedy clustering windows of
radius `N - 1` never bridge adjacent fold stencils:
`(N + 1) * (2 * δ * Ω * gInf / (b - lam)) ≤ hStar lam h`. -/
def S2PlusOneCond (lam h δ b Ω : ℝ) (N : ℕ) (gInf : ℝ) : Prop :=
  ((N : ℝ) + 1) * (2 * δ * Ω * gInf / (b - lam)) ≤ hStar lam h

/-- Definitional unfolding of `S2PlusOneCond`. -/
theorem S2PlusOneCond_def (lam h δ b Ω : ℝ) (N : ℕ) (gInf : ℝ) :
    S2PlusOneCond lam h δ b Ω N gInf =
      (((N : ℝ) + 1) * (2 * δ * Ω * gInf / (b - lam)) ≤ hStar lam h) := by rfl

/-- Logical characterization of `S2PlusOneCond`. -/
@[simp, grind =]
theorem S2PlusOneCond_iff {lam h δ b Ω : ℝ} {N : ℕ} {gInf : ℝ} :
    S2PlusOneCond lam h δ b Ω N gInf ↔
      ((N : ℝ) + 1) * (2 * δ * Ω * gInf / (b - lam)) ≤ hStar lam h := by rfl

/-- Dimensionless factor `κ = min 1 (lambdaH lam h / (e^2 * hStar lam h * C^(2 + 1 / (N - 1))))`
entering the combined threshold bound for `δ`. -/
def kappaFactor (lam h b : ℝ) (N : ℕ) : ℝ :=
  min 1
    (lambdaH lam h /
      ((Real.exp 1) ^ 2 * hStar lam h * (asdmRatioC lam b) ^ ((2 : ℝ) + 1 / ((N : ℝ) - 1))))

/-- Definitional unfolding of `kappaFactor`. -/
theorem kappaFactor_def (lam h b : ℝ) (N : ℕ) :
    kappaFactor lam h b N =
      min 1
        (lambdaH lam h /
          ((Real.exp 1) ^ 2 * hStar lam h *
            (asdmRatioC lam b) ^ ((2 : ℝ) + 1 / ((N : ℝ) - 1)))) := by rfl

/-- Evaluation formula for `kappaFactor`. -/
@[simp, grind =]
theorem kappaFactor_apply (lam h b : ℝ) (N : ℕ) :
    kappaFactor lam h b N =
      min 1
        (lambdaH lam h /
          ((Real.exp 1) ^ 2 * hStar lam h *
            (asdmRatioC lam b) ^ ((2 : ℝ) + 1 / ((N : ℝ) - 1)))) := by rfl

end Papers.arxiv_2208_10234
