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

public import Papers.arxiv_2308_02324.Capacity
public import Papers.arxiv_2308_02324.NonCoherentRates

import PaperLib.Analysis.Asymptotics.ShiftedRiemannSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Coarse Time Synchronization via OFDM: Channel Model and Rate Definitions

Formalization of the Section IV OFDM channel model, definitions, and shared asymptotic
log-cosine Riemann-sum limit from Miretti, Caire, and Stańczak (`arXiv:2308.02324v1`), under
standard Lean axioms. See `CoarseSyncCapacity` and `CoarseSyncNCJT` for the worst-case capacity,
NCJT, Hoeffding concentration, and Case-1 counterexample theorems.

* `triPulse`, `delayInt`, `delayFrac`, `fracDelayDFT`, `dft_triPulse_shift_eq`,
  `subcarrierChannelCoeff`: triangular pulse, integer/fractional delay split, two-tap OFDM DFT
  identity, and per-subcarrier channel coefficients.
* `normSq_fracDelayDFT`, `normSq_fracDelayDFT_half`, `normSq_fracDelayDFT_half_le`,
  `normSq_fracDelayDFT_half_lt`: squared-modulus formulas showing half-sample delay minimizes
  every subcarrier gain.
* `ofdmCapacityRateAtDelay`, `ofdmWorstCaseErgodicCap`, `halfDelayCapacityRate`,
  `halfDelayCapacityLimit`, `ofdmOutageCapAtDelay`, `ofdmWorstCaseOutageCap`, `halfDelayOutageCap`,
  `halfDelayOutageCapLimit`: worst-case OFDM ergodic and outage capacity definitions.
* `ofdmNCJTRateAtDelay`, `ofdmWorstCaseNCJTRate`, `halfDelayNCJTRate`, `halfDelayNCJTRateLimit`,
  `ofdmPhaseDivSubcarrierRate`, `rBarSubcarrier`, `ofdmPhaseDivOutageAtDelay`,
  `ofdmWorstCasePhaseDivOutage`, `rBarSubcarrierHalf`, `halfDelayPhaseDivOutage`, `rBarAsync`,
  `halfDelayPhaseDivOutageLimit`: worst-case OFDM NCJT and phase-diversity definitions.
* `rBarSubcarrier_half_eq_rBar`, `tendsto_avg_log_one_add_half_cos`: half-sample `rBarSubcarrier`
  reduction and Appendix D Riemann-sum log-cosine limit.
-/

public section

namespace Papers.arxiv_2308_02324

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

/-! ### Triangular pulse, residual delays, and OFDM DFT -/

/-- Triangular composite pulse shape `1 - |x|` on `(-1, 1)` and `0` elsewhere. -/
noncomputable def triPulse (x : ℝ) : ℝ := if |x| < 1 then 1 - |x| else 0
/-- Definitional characterization of `triPulse`. -/
theorem triPulse_def : triPulse = fun x : ℝ ↦ if |x| < 1 then 1 - |x| else 0 := by rfl
/-- Evaluation formula for `triPulse`. -/
@[simp] theorem triPulse_apply (x : ℝ) : triPulse x = if |x| < 1 then 1 - |x| else 0 := by rfl
/-- Nonnegativity of `triPulse`. -/
theorem triPulse_nonneg (x : ℝ) : 0 ≤ triPulse x := by rw [triPulse_apply]; split_ifs <;> linarith
/-- Vanishing of `triPulse` when `1 ≤ |x|`. -/
theorem triPulse_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ |x|) : triPulse x = 0 := by
  rw [triPulse_apply, ite_eq_right_iff]; exact fun h ↦ absurd h (not_lt_of_ge hx)
/-- Value of `triPulse` inside `(-1, 1)`. -/
theorem triPulse_eq_of_abs_lt_one {x : ℝ} (hx : |x| < 1) : triPulse x = 1 - |x| := by
  rw [triPulse_apply, ite_eq_left_iff]; exact fun h ↦ absurd hx h

/-- Integer part `⌊τ⌋₊` of a residual delay `τ : ℝ`. -/
noncomputable def delayInt (τ : ℝ) : ℕ := Nat.floor τ
/-- Definitional characterization of `delayInt`. -/
theorem delayInt_def : delayInt = fun τ : ℝ ↦ Nat.floor τ := by rfl
/-- Evaluation formula for `delayInt`. -/
@[simp] theorem delayInt_apply (τ : ℝ) : delayInt τ = Nat.floor τ := by rfl
/-- Fractional part `τ - ⌊τ⌋₊` of a residual delay `τ : ℝ`. -/
noncomputable def delayFrac (τ : ℝ) : ℝ := τ - (Nat.floor τ : ℝ)
/-- Definitional characterization of `delayFrac`. -/
theorem delayFrac_def : delayFrac = fun τ : ℝ ↦ τ - (Nat.floor τ : ℝ) := by rfl
/-- Evaluation formula for `delayFrac`. -/
@[simp] theorem delayFrac_apply (τ : ℝ) : delayFrac τ = τ - (Nat.floor τ : ℝ) := by rfl
/-- Nonnegativity of `delayFrac τ` when `0 ≤ τ`. -/
theorem delayFrac_nonneg {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ delayFrac τ := sub_nonneg.mpr (Nat.floor_le hτ)
/-- Strict upper bound `delayFrac τ < 1`. -/
theorem delayFrac_lt_one (τ : ℝ) : delayFrac τ < 1 := by
  rw [delayFrac_apply]; linarith [Nat.lt_floor_add_one τ]
/-- Membership of `delayFrac τ` in `[0, 1)` when `0 ≤ τ`. -/
theorem delayFrac_mem_Ico {τ : ℝ} (hτ : 0 ≤ τ) : delayFrac τ ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨delayFrac_nonneg hτ, delayFrac_lt_one τ⟩
/-- Exact reconstruction `(delayInt τ : ℝ) + delayFrac τ = τ`. -/
theorem delayInt_add_delayFrac (τ : ℝ) : (delayInt τ : ℝ) + delayFrac τ = τ := by
  rw [delayInt_apply, delayFrac_apply]; ring
/-- When `τ < 1`, the integer part vanishes. -/
theorem delayInt_of_nonneg_lt_one {τ : ℝ} (h1 : τ < 1) : delayInt τ = 0 := Nat.floor_eq_zero.mpr h1
/-- When `τ < 1`, the fractional part equals `τ`. -/
theorem delayFrac_of_nonneg_lt_one {τ : ℝ} (h1 : τ < 1) : delayFrac τ = τ := by
  rw [delayFrac_apply, Nat.floor_eq_zero.mpr h1]; simp

/-- Fractional-delay DFT factor `(1 - δ) + δ exp (-I * 2π k / K)`. -/
noncomputable def fracDelayDFT (δ : ℝ) (K : ℕ) (k : Fin K) : ℂ :=
  (1 - δ : ℂ) + (δ : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi * (k : ℝ) / (K : ℝ)))
/-- Definitional characterization of `fracDelayDFT`. -/
theorem fracDelayDFT_def : fracDelayDFT = fun (δ : ℝ) (K : ℕ) (k : Fin K) ↦
    (1 - δ : ℂ) + (δ : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi * (k : ℝ) / (K : ℝ))) := by
  rfl
/-- Evaluation formula for `fracDelayDFT`. -/
@[simp] theorem fracDelayDFT_apply (δ : ℝ) (K : ℕ) (k : Fin K) : fracDelayDFT δ K k =
    (1 - δ : ℂ) + (δ : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi * (k : ℝ) / (K : ℝ))) := by
  rfl

/-- Exact two-tap `K`-point DFT identity connecting `triPulse (m - τ)` to
`fracDelayDFT (delayFrac τ) K k`. -/
theorem dft_triPulse_shift_eq {τ : ℝ} {K : ℕ} (hτ : 0 ≤ τ) (hfit : delayInt τ + 1 < K)
    (k : Fin K) : ∑ m : Fin K, (triPulse ((m : ℝ) - τ) : ℂ) *
        Complex.exp (-Complex.I * (2 * Real.pi * (k : ℝ) * (m : ℝ) / (K : ℝ))) =
      Complex.exp (-Complex.I * (2 * Real.pi * (k : ℝ) * (delayInt τ : ℝ) / (K : ℝ))) *
        fracDelayDFT (delayFrac τ) K k := by
  let d := delayInt τ; let δ := delayFrac τ
  have hd_add : (d : ℝ) + δ = τ := delayInt_add_delayFrac τ
  have hδ0 : 0 ≤ δ := delayFrac_nonneg hτ; have hδ1 : δ < 1 := delayFrac_lt_one τ
  let m₀ : Fin K := ⟨d, by omega⟩; let m₁ : Fin K := ⟨d + 1, hfit⟩
  let f : Fin K → ℂ := fun m ↦ (triPulse ((m : ℝ) - τ) : ℂ) *
    Complex.exp (-Complex.I * (2 * Real.pi * (k : ℝ) * (m : ℝ) / (K : ℝ)))
  have hrest : ∑ m ∈ (Finset.univ.erase m₀).erase m₁, f m = 0 := Finset.sum_eq_zero fun m hm ↦ by
    have h1 : m.1 ≠ d + 1 := fun h ↦ (Finset.mem_erase.mp hm).1 (Fin.ext h)
    have h0 : m.1 ≠ d := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 (Fin.ext h)
    have hge : 1 ≤ |(m : ℝ) - τ| := by
      rcases lt_or_gt_of_ne h0 with hlt | hgt
      · have : (m : ℝ) + 1 ≤ d := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_nonpos (by linarith)]; linarith
      · have : (d : ℝ) + 2 ≤ m := by exact_mod_cast (by omega : d + 2 ≤ m.1)
        rw [abs_of_nonneg (by linarith)]; linarith
    dsimp [f]; rw [triPulse_eq_zero_of_one_le hge, Complex.ofReal_zero, zero_mul]
  have hf0 : triPulse ((m₀ : ℝ) - τ) = 1 - δ := by
    rw [show (m₀ : ℝ) - τ = -δ by simp [m₀]; linarith,
      triPulse_eq_of_abs_lt_one (by simpa [abs_of_nonneg hδ0] using hδ1),
      abs_neg, abs_of_nonneg hδ0]
  have hf1 : triPulse ((m₁ : ℝ) - τ) = δ := by
    rw [show (m₁ : ℝ) - τ = 1 - δ by simp [m₁]; linarith]
    rcases hδ0.eq_or_lt with h0 | hpos
    · rw [← h0, sub_zero, triPulse_eq_zero_of_one_le (by norm_num)]
    · rw [triPulse_eq_of_abs_lt_one (by rw [abs_of_nonneg (by linarith)]; linarith),
        abs_of_nonneg (by linarith)]; ring
  change ∑ m : Fin K, f m = _
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ m₀),
    ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr
      ⟨Fin.ext_iff.not.mpr (by dsimp [m₀, m₁]; omega), Finset.mem_univ m₁⟩), hrest, add_zero]
  simp only [f, hf0, hf1, m₀]
  rw [show Complex.exp (-Complex.I * (2 * Real.pi * (k : ℝ) * (m₁ : ℝ) / (K : ℝ))) =
      Complex.exp (-Complex.I * (2 * Real.pi * (k : ℝ) * (d : ℝ) / (K : ℝ))) *
        Complex.exp (-Complex.I * (2 * Real.pi * (k : ℝ) / (K : ℝ))) by
      rw [← Complex.exp_add]; congr 1; simp [m₁]; ring, fracDelayDFT_apply]
  push_cast; ring

/-- Per-transmitter OFDM subcarrier channel coefficient `H_l[k]`. -/
noncomputable def subcarrierChannelCoeff (β : Bool) (θ τ : ℝ) (K : ℕ) (k : Fin K) : ℂ :=
  channelCoeff β (θ - 2 * Real.pi * (k : ℝ) * (delayInt τ : ℝ) / (K : ℝ)) *
    fracDelayDFT (delayFrac τ) K k
/-- Definitional characterization of `subcarrierChannelCoeff`. -/
theorem subcarrierChannelCoeff_def :
    subcarrierChannelCoeff = fun (β : Bool) (θ τ : ℝ) (K : ℕ) (k : Fin K) ↦
      channelCoeff β (θ - 2 * Real.pi * (k : ℝ) * (delayInt τ : ℝ) / (K : ℝ)) *
        fracDelayDFT (delayFrac τ) K k := by rfl
/-- Evaluation formula for `subcarrierChannelCoeff`. -/
@[simp] theorem subcarrierChannelCoeff_apply (β : Bool) (θ τ : ℝ) (K : ℕ) (k : Fin K) :
    subcarrierChannelCoeff β θ τ K k = channelCoeff β
      (θ - 2 * Real.pi * (k : ℝ) * (delayInt τ : ℝ) / (K : ℝ)) *
      fracDelayDFT (delayFrac τ) K k := by rfl

/-- Closed-form squared modulus `‖fracDelayDFT δ K k‖ ^ 2` in terms of `cos (2π k / K)`. -/
theorem normSq_fracDelayDFT (δ : ℝ) (K : ℕ) (k : Fin K) : ‖fracDelayDFT δ K k‖ ^ 2 =
    δ ^ 2 + (1 - δ) ^ 2 + 2 * δ * (1 - δ) * Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)) := by
  let φ : ℝ := 2 * Real.pi * (k : ℝ) / (K : ℝ)
  have hexp : Complex.exp (-Complex.I * (2 * Real.pi * (k : ℝ) / (K : ℝ))) =
      (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
    rw [show -Complex.I * (2 * Real.pi * (k : ℝ) / (K : ℝ)) = ((-φ : ℝ) : ℂ) * Complex.I by
        dsimp [φ]; push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
  rw [← Complex.normSq_eq_norm_sq, show fracDelayDFT δ K k =
      ((1 - δ + δ * Real.cos φ : ℝ) : ℂ) + ((-δ * Real.sin φ : ℝ) : ℂ) * Complex.I by
      rw [fracDelayDFT_apply, hexp]; push_cast; ring, Complex.normSq_add_mul_I]
  nlinarith [Real.cos_sq_add_sin_sq φ]

/-- Squared modulus of `fracDelayDFT` at half-sample offset `δ = 1 / 2`. -/
theorem normSq_fracDelayDFT_half (K : ℕ) (k : Fin K) : ‖fracDelayDFT (1 / 2) K k‖ ^ 2 =
    (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ))) / 2 := by rw [normSq_fracDelayDFT]; ring

/-- Half-sample delay `δ = 1 / 2` globally minimizes `‖fracDelayDFT δ K k‖ ^ 2`. -/
theorem normSq_fracDelayDFT_half_le (δ : ℝ) (K : ℕ) (k : Fin K) :
    ‖fracDelayDFT (1 / 2) K k‖ ^ 2 ≤ ‖fracDelayDFT δ K k‖ ^ 2 := by
  rw [normSq_fracDelayDFT_half, normSq_fracDelayDFT]
  linarith [mul_nonneg (mul_nonneg zero_le_two
    (sub_nonneg.mpr (Real.cos_le_one (2 * Real.pi * (k : ℝ) / (K : ℝ))))) (sq_nonneg (δ - 1 / 2))]

/-- Strict minimality of `δ = 1 / 2` at every nonzero subcarrier `k ≠ 0` when `2 ≤ K` and
`δ ≠ 1 / 2`. -/
theorem normSq_fracDelayDFT_half_lt {δ : ℝ} (hδ : δ ≠ 1 / 2) {K : ℕ} (hK : 2 ≤ K)
    {k : Fin K} (hk : k.1 ≠ 0) : ‖fracDelayDFT (1 / 2) K k‖ ^ 2 < ‖fracDelayDFT δ K k‖ ^ 2 := by
  rw [normSq_fracDelayDFT_half, normSq_fracDelayDFT]
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hφ_pos : 0 < 2 * Real.pi * (k : ℝ) / (K : ℝ) :=
    div_pos (mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))) hK_pos
  have hcos_lt : Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)) < 1 :=
    lt_of_le_of_ne (Real.cos_le_one _)
      (by rw [ne_eq, Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by
          rw [div_lt_iff₀ hK_pos]; nlinarith [Real.pi_pos, (Nat.cast_lt.mpr k.isLt : (k : ℝ) < K)])]
          exact hφ_pos.ne')
  linarith [mul_pos (mul_pos zero_lt_two (sub_pos.mpr hcos_lt))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hδ))]

/-- Unit upper bound `‖fracDelayDFT δ K k‖ ^ 2 ≤ 1` for `δ ∈ [0, 1]`. -/
theorem normSq_fracDelayDFT_le_one {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (K : ℕ) (k : Fin K) :
    ‖fracDelayDFT δ K k‖ ^ 2 ≤ 1 := by
  rw [normSq_fracDelayDFT]; have h1 := Real.cos_le_one (2 * Real.pi * (k : ℝ) / (K : ℝ))
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * δ * (1 - δ))]

/-- Squared modulus of `subcarrierChannelCoeff`. -/
theorem normSq_subcarrierChannelCoeff (β : Bool) (θ τ : ℝ) (K : ℕ) (k : Fin K) :
    ‖subcarrierChannelCoeff β θ τ K k‖ ^ 2 =
      (if β then (1 : ℝ) else 0) * ‖fracDelayDFT (delayFrac τ) K k‖ ^ 2 := by
  rw [subcarrierChannelCoeff_apply, norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq,
    normSq_channelCoeff]

/-- Unit norm bound `‖subcarrierChannelCoeff β θ τ K k‖ ≤ 1` whenever `0 ≤ τ`. -/
theorem norm_subcarrierChannelCoeff_le_one (β : Bool) (θ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (K : ℕ) (k : Fin K) : ‖subcarrierChannelCoeff β θ τ K k‖ ≤ 1 := by
  have hsq : ‖subcarrierChannelCoeff β θ τ K k‖ ^ 2 ≤ 1 := by
    rw [normSq_subcarrierChannelCoeff]
    have hf := normSq_fracDelayDFT_le_one (delayFrac_nonneg hτ) (delayFrac_lt_one τ).le K k
    cases β
    · simp
    · simpa using hf
  nlinarith [norm_nonneg (subcarrierChannelCoeff β θ τ K k)]

/-- Measurability of `subcarrierChannelCoeff` in `(b, t)`. -/
theorem measurable_subcarrierChannelCoeff (τ : ℝ) (K : ℕ) (k : Fin K) :
    Measurable (fun p : Bool × ℝ ↦ subcarrierChannelCoeff p.1 p.2 τ K k) :=
  (measurable_channelCoeff.comp (measurable_fst.prodMk
    (measurable_snd.sub measurable_const))).mul measurable_const

/-- Cyclic prefix length `D = 2` satisfies `⌈τ_max⌉₊ + 1 ≤ D` whenever `τ_max ≤ 1`. -/
theorem cp_length_two_sufficient_of_le_one {τ_max : ℝ} (h1 : τ_max ≤ 1) :
    Nat.ceil τ_max + 1 ≤ 2 := by
  have : Nat.ceil τ_max ≤ 1 := Nat.ceil_le.mpr (by simpa using h1); omega

/-- Concrete cyclic prefix check `⌈1 / 4⌉₊ + 1 ≤ 2`. -/
theorem cp_length_two_sufficient_quarter : Nat.ceil (1 / 4 : ℝ) + 1 ≤ 2 :=
  cp_length_two_sufficient_of_le_one (by norm_num)

/-! ### Worst-case OFDM rates and half-sample definitions -/

/-- Achievable OFDM ergodic capacity rate at fixed delay vector `τ : Fin L → ℝ`. -/
noncomputable def ofdmCapacityRateAtDelay (L K D : ℕ) (p_B : unitInterval) (P : ℝ)
    (τ : Fin L → ℝ) : ℝ := ((K + D : ℝ)⁻¹) * ∑ k : Fin K, ∫ b : Fin L → Bool,
  Real.log (1 + ∑ l : Fin L, (if b l then (1 : ℝ) else 0) *
    ‖fracDelayDFT (delayFrac (τ l)) K k‖ ^ 2 * P)
  ∂(Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B))
/-- Definitional characterization of `ofdmCapacityRateAtDelay`. -/
theorem ofdmCapacityRateAtDelay_def :
    ofdmCapacityRateAtDelay = fun (L K D : ℕ) (p_B : unitInterval) (P : ℝ) (τ : Fin L → ℝ) ↦
      ((K + D : ℝ)⁻¹) * ∑ k : Fin K, ∫ b : Fin L → Bool, Real.log (1 + ∑ l : Fin L,
        (if b l then (1 : ℝ) else 0) * ‖fracDelayDFT (delayFrac (τ l)) K k‖ ^ 2 * P)
        ∂(Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) := by rfl
/-- Evaluation formula for `ofdmCapacityRateAtDelay`. -/
@[simp] theorem ofdmCapacityRateAtDelay_apply (L K D : ℕ) (p_B : unitInterval) (P : ℝ)
    (τ : Fin L → ℝ) : ofdmCapacityRateAtDelay L K D p_B P τ = ((K + D : ℝ)⁻¹) * ∑ k : Fin K,
      ∫ b : Fin L → Bool, Real.log (1 + ∑ l : Fin L, (if b l then (1 : ℝ) else 0) *
        ‖fracDelayDFT (delayFrac (τ l)) K k‖ ^ 2 * P)
        ∂(Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) := by rfl

/-- Equivalence of `ofdmCapacityRateAtDelay` with the `modelMeasure` expectation of
`log (1 + ∑ l ‖H_l[k]‖² P)`. -/
theorem ofdmCapacityRateAtDelay_eq_integral_modelMeasure (L K D : ℕ) (p_B : unitInterval)
    (P : ℝ) (τ : Fin L → ℝ) :
    ofdmCapacityRateAtDelay L K D p_B P τ = ((K + D : ℝ)⁻¹) * ∑ k : Fin K,
      ∫ ω : (Fin L → Bool) × (Fin L → ℝ), Real.log (1 + ∑ l : Fin L,
        ‖subcarrierChannelCoeff (ω.1 l) (ω.2 l) (τ l) K k‖ ^ 2 * P) ∂(modelMeasure L p_B) := by
  rw [ofdmCapacityRateAtDelay_apply]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  let g : (Fin L → Bool) → ℝ := fun b ↦ Real.log (1 + ∑ l : Fin L,
    (if b l then (1 : ℝ) else 0) * ‖fracDelayDFT (delayFrac (τ l)) K k‖ ^ 2 * P)
  have hg_int : Integrable (fun ω : (Fin L → Bool) × (Fin L → ℝ) ↦ g ω.1)
      ((Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).prod
        (Measure.pi fun _ : Fin L ↦ phaseMeasure)) :=
    Integrable.of_bound ((Measurable.of_discrete (f := g)).comp
      measurable_fst).aestronglyMeasurable (∑ b, ‖g b‖) (Filter.Eventually.of_forall fun ω ↦
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ ω.1))
  simp_rw [show ∀ ω : (Fin L → Bool) × (Fin L → ℝ), Real.log (1 + ∑ l : Fin L,
      ‖subcarrierChannelCoeff (ω.1 l) (ω.2 l) (τ l) K k‖ ^ 2 * P) = g ω.1 from
    fun ω ↦ by dsimp [g]; simp_rw [normSq_subcarrierChannelCoeff]]
  rw [modelMeasure_def, integral_prod _ hg_int]
  exact integral_congr_ae (Filter.Eventually.of_forall fun b ↦ by
    dsimp only; rw [integral_const, probReal_univ, one_smul])

/-- Worst-case OFDM ergodic capacity over residual delays `τ ∈ [0, τ_max]^L`. -/
noncomputable def ofdmWorstCaseErgodicCap (L K D : ℕ) (p_B : unitInterval) (P τ_max : ℝ) : ℝ :=
  sInf { R : ℝ | ∃ τ : Fin L → ℝ, (∀ l, τ l ∈ Set.Icc 0 τ_max) ∧
    R = ofdmCapacityRateAtDelay L K D p_B P τ }
/-- Definitional characterization of `ofdmWorstCaseErgodicCap`. -/
theorem ofdmWorstCaseErgodicCap_def :
    ofdmWorstCaseErgodicCap = fun (L K D : ℕ) (p_B : unitInterval) (P τ_max : ℝ) ↦
      sInf { R : ℝ | ∃ τ : Fin L → ℝ, (∀ l, τ l ∈ Set.Icc 0 τ_max) ∧
        R = ofdmCapacityRateAtDelay L K D p_B P τ } := by rfl
/-- Evaluation formula for `ofdmWorstCaseErgodicCap`. -/
@[simp] theorem ofdmWorstCaseErgodicCap_apply (L K D : ℕ) (p_B : unitInterval) (P τ_max : ℝ) :
    ofdmWorstCaseErgodicCap L K D p_B P τ_max = sInf { R : ℝ | ∃ τ : Fin L → ℝ,
      (∀ l, τ l ∈ Set.Icc 0 τ_max) ∧ R = ofdmCapacityRateAtDelay L K D p_B P τ } := by rfl

/-- Closed-form half-sample OFDM ergodic capacity rate. -/
noncomputable def halfDelayCapacityRate (L K D : ℕ) (p_B : unitInterval) (P : ℝ) : ℝ :=
  ((K + D : ℝ)⁻¹) * ∑ k : Fin K, ∫ b : Fin L → Bool, Real.log (1 + (activeCount b : ℝ) *
    (P / 2) * (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ))))
    ∂(Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B))
/-- Definitional characterization of `halfDelayCapacityRate`. -/
theorem halfDelayCapacityRate_def :
    halfDelayCapacityRate = fun (L K D : ℕ) (p_B : unitInterval) (P : ℝ) ↦ ((K + D : ℝ)⁻¹) *
      ∑ k : Fin K, ∫ b : Fin L → Bool, Real.log (1 + (activeCount b : ℝ) * (P / 2) *
        (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ))))
        ∂(Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) := by rfl
/-- Evaluation formula for `halfDelayCapacityRate`. -/
@[simp] theorem halfDelayCapacityRate_apply (L K D : ℕ) (p_B : unitInterval) (P : ℝ) :
    halfDelayCapacityRate L K D p_B P = ((K + D : ℝ)⁻¹) * ∑ k : Fin K, ∫ b : Fin L → Bool,
      Real.log (1 + (activeCount b : ℝ) * (P / 2) *
        (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ))))
        ∂(Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) := by rfl

/-- Asymptotic limit of the half-sample OFDM ergodic capacity as `K → ∞`. -/
noncomputable def halfDelayCapacityLimit (L : ℕ) (p_B : unitInterval) (P : ℝ) : ℝ :=
  ∫ b : Fin L → Bool, Real.log (1 + (activeCount b : ℝ) * (P / 4) +
    (Real.sqrt (1 + (activeCount b : ℝ) * P) - 1) / 2)
    ∂(Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B))
/-- Definitional characterization of `halfDelayCapacityLimit`. -/
theorem halfDelayCapacityLimit_def :
    halfDelayCapacityLimit = fun (L : ℕ) (p_B : unitInterval) (P : ℝ) ↦ ∫ b : Fin L → Bool,
      Real.log (1 + (activeCount b : ℝ) * (P / 4) +
        (Real.sqrt (1 + (activeCount b : ℝ) * P) - 1) / 2)
        ∂(Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) := by rfl
/-- Evaluation formula for `halfDelayCapacityLimit`. -/
@[simp] theorem halfDelayCapacityLimit_apply (L : ℕ) (p_B : unitInterval) (P : ℝ) :
    halfDelayCapacityLimit L p_B P = ∫ b : Fin L → Bool, Real.log (1 + (activeCount b : ℝ) *
      (P / 4) + (Real.sqrt (1 + (activeCount b : ℝ) * P) - 1) / 2)
      ∂(Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) := by rfl

/-- Achievable OFDM outage capacity at fixed delay vector `τ : Fin L → ℝ`. -/
noncomputable def ofdmOutageCapAtDelay (L K D : ℕ) (p_B : unitInterval) (P : ℝ)
    (τ : Fin L → ℝ) : ℝ := outageRate (fun b : Fin L → Bool ↦ ((K + D : ℝ)⁻¹) * ∑ k : Fin K,
  Real.log (1 + ∑ l : Fin L, (if b l then (1 : ℝ) else 0) *
    ‖fracDelayDFT (delayFrac (τ l)) K k‖ ^ 2 * P))
  (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B))
/-- Definitional characterization of `ofdmOutageCapAtDelay`. -/
theorem ofdmOutageCapAtDelay_def :
    ofdmOutageCapAtDelay = fun (L K D : ℕ) (p_B : unitInterval) (P : ℝ) (τ : Fin L → ℝ) ↦
      outageRate (fun b ↦ ((K + D : ℝ)⁻¹) * ∑ k : Fin K, Real.log (1 + ∑ l : Fin L,
        (if b l then (1 : ℝ) else 0) * ‖fracDelayDFT (delayFrac (τ l)) K k‖ ^ 2 * P))
        (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) := by rfl
/-- Evaluation formula for `ofdmOutageCapAtDelay`. -/
@[simp] theorem ofdmOutageCapAtDelay_apply (L K D : ℕ) (p_B : unitInterval) (P : ℝ)
    (τ : Fin L → ℝ) : ofdmOutageCapAtDelay L K D p_B P τ = outageRate (fun b ↦ ((K + D : ℝ)⁻¹) *
      ∑ k : Fin K, Real.log (1 + ∑ l : Fin L, (if b l then (1 : ℝ) else 0) *
        ‖fracDelayDFT (delayFrac (τ l)) K k‖ ^ 2 * P))
      (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) := by rfl

/-- Worst-case OFDM outage capacity over residual delays `τ ∈ [0, τ_max]^L`. -/
noncomputable def ofdmWorstCaseOutageCap (L K D : ℕ) (p_B : unitInterval) (P τ_max : ℝ) : ℝ :=
  sInf { R : ℝ | ∃ τ : Fin L → ℝ, (∀ l, τ l ∈ Set.Icc 0 τ_max) ∧
    R = ofdmOutageCapAtDelay L K D p_B P τ }
/-- Definitional characterization of `ofdmWorstCaseOutageCap`. -/
theorem ofdmWorstCaseOutageCap_def :
    ofdmWorstCaseOutageCap = fun (L K D : ℕ) (p_B : unitInterval) (P τ_max : ℝ) ↦
      sInf { R : ℝ | ∃ τ : Fin L → ℝ, (∀ l, τ l ∈ Set.Icc 0 τ_max) ∧
        R = ofdmOutageCapAtDelay L K D p_B P τ } := by rfl
/-- Evaluation formula for `ofdmWorstCaseOutageCap`. -/
@[simp] theorem ofdmWorstCaseOutageCap_apply (L K D : ℕ) (p_B : unitInterval) (P τ_max : ℝ) :
    ofdmWorstCaseOutageCap L K D p_B P τ_max = sInf { R : ℝ | ∃ τ : Fin L → ℝ,
      (∀ l, τ l ∈ Set.Icc 0 τ_max) ∧ R = ofdmOutageCapAtDelay L K D p_B P τ } := by rfl

/-- Closed-form half-sample OFDM outage capacity. -/
noncomputable def halfDelayOutageCap (L K D : ℕ) (p_B : unitInterval) (P : ℝ) : ℝ :=
  if hL : 1 ≤ L then (Finset.Icc 1 L).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩ fun i ↦
    (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).real {b | i ≤ activeCount b} *
      (((K + D : ℝ)⁻¹) * ∑ k : Fin K, Real.log (1 + (i : ℝ) * (P / 2) *
        (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ))))) else 0
/-- Definitional characterization of `halfDelayOutageCap`. -/
theorem halfDelayOutageCap_def :
    halfDelayOutageCap = fun (L K D : ℕ) (p_B : unitInterval) (P : ℝ) ↦ if hL : 1 ≤ L then
      (Finset.Icc 1 L).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩ fun i ↦ (Measure.pi fun _ : Fin L ↦
        Ber(false, true, p_B)).real {b | i ≤ activeCount b} * (((K + D : ℝ)⁻¹) * ∑ k : Fin K,
        Real.log (1 + (i : ℝ) * (P / 2) * (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)))))
      else 0 := by rfl
/-- Evaluation formula for `halfDelayOutageCap`. -/
@[simp] theorem halfDelayOutageCap_apply (L K D : ℕ) (p_B : unitInterval) (P : ℝ) :
    halfDelayOutageCap L K D p_B P = if hL : 1 ≤ L then (Finset.Icc 1 L).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩ fun i ↦ (Measure.pi fun _ : Fin L ↦
        Ber(false, true, p_B)).real {b | i ≤ activeCount b} * (((K + D : ℝ)⁻¹) * ∑ k : Fin K,
        Real.log (1 + (i : ℝ) * (P / 2) * (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)))))
      else 0 := by rfl
/-- Simplified `sup'` expression for `halfDelayOutageCap` when `1 ≤ L`. -/
theorem halfDelayOutageCap_of_one_le {L : ℕ} (hL : 1 ≤ L) (K D : ℕ) (p_B : unitInterval)
    (P : ℝ) : halfDelayOutageCap L K D p_B P = (Finset.Icc 1 L).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩ fun i ↦ (Measure.pi fun _ : Fin L ↦
        Ber(false, true, p_B)).real {b | i ≤ activeCount b} * (((K + D : ℝ)⁻¹) * ∑ k : Fin K,
        Real.log (1 + (i : ℝ) * (P / 2) * (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ))))) :=
  by rw [halfDelayOutageCap_apply]; split_ifs; rfl

/-- Asymptotic limit of the half-sample OFDM outage capacity as `K → ∞`. -/
noncomputable def halfDelayOutageCapLimit (L : ℕ) (p_B : unitInterval) (P : ℝ) : ℝ :=
  if hL : 1 ≤ L then (Finset.Icc 1 L).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩ fun i ↦
    (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).real {b | i ≤ activeCount b} *
      Real.log (1 + (i : ℝ) * (P / 4) + (Real.sqrt (1 + (i : ℝ) * P) - 1) / 2) else 0
/-- Definitional characterization of `halfDelayOutageCapLimit`. -/
theorem halfDelayOutageCapLimit_def :
    halfDelayOutageCapLimit = fun (L : ℕ) (p_B : unitInterval) (P : ℝ) ↦ if hL : 1 ≤ L then
      (Finset.Icc 1 L).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩ fun i ↦ (Measure.pi fun _ : Fin L ↦
        Ber(false, true, p_B)).real {b | i ≤ activeCount b} * Real.log (1 + (i : ℝ) * (P / 4) +
        (Real.sqrt (1 + (i : ℝ) * P) - 1) / 2) else 0 := by rfl
/-- Evaluation formula for `halfDelayOutageCapLimit`. -/
@[simp] theorem halfDelayOutageCapLimit_apply (L : ℕ) (p_B : unitInterval) (P : ℝ) :
    halfDelayOutageCapLimit L p_B P = if hL : 1 ≤ L then (Finset.Icc 1 L).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩ fun i ↦ (Measure.pi fun _ : Fin L ↦
        Ber(false, true, p_B)).real {b | i ≤ activeCount b} * Real.log (1 + (i : ℝ) * (P / 4) +
        (Real.sqrt (1 + (i : ℝ) * P) - 1) / 2) else 0 := by rfl
/-- Simplified `sup'` expression for `halfDelayOutageCapLimit` when `1 ≤ L`. -/
theorem halfDelayOutageCapLimit_of_one_le {L : ℕ} (hL : 1 ≤ L) (p_B : unitInterval) (P : ℝ) :
    halfDelayOutageCapLimit L p_B P = (Finset.Icc 1 L).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩ fun i ↦
        (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).real {b | i ≤ activeCount b} *
          Real.log (1 + (i : ℝ) * (P / 4) + (Real.sqrt (1 + (i : ℝ) * P) - 1) / 2) := by
  rw [halfDelayOutageCapLimit_apply]; split_ifs; rfl

/-- Achievable OFDM non-coherent joint transmission (NCJT) ergodic rate at delay `τ`. -/
noncomputable def ofdmNCJTRateAtDelay (L K D : ℕ) (p_B : unitInterval) (P : ℝ)
    (τ : Fin L → ℝ) : ℝ := ((K + D : ℝ)⁻¹) * ∑ k : Fin K, ∫ ω : (Fin L → Bool) × (Fin L → ℝ),
  Real.log (1 + ‖∑ l : Fin L, subcarrierChannelCoeff (ω.1 l) (ω.2 l) (τ l) K k‖ ^ 2 * P)
  ∂(modelMeasure L p_B)
/-- Definitional characterization of `ofdmNCJTRateAtDelay`. -/
theorem ofdmNCJTRateAtDelay_def :
    ofdmNCJTRateAtDelay = fun (L K D : ℕ) (p_B : unitInterval) (P : ℝ) (τ : Fin L → ℝ) ↦
      ((K + D : ℝ)⁻¹) * ∑ k : Fin K, ∫ ω : (Fin L → Bool) × (Fin L → ℝ), Real.log (1 + ‖∑ l,
        subcarrierChannelCoeff (ω.1 l) (ω.2 l) (τ l) K k‖ ^ 2 * P) ∂(modelMeasure L p_B) := by
  rfl
/-- Evaluation formula for `ofdmNCJTRateAtDelay`. -/
@[simp] theorem ofdmNCJTRateAtDelay_apply (L K D : ℕ) (p_B : unitInterval) (P : ℝ)
    (τ : Fin L → ℝ) : ofdmNCJTRateAtDelay L K D p_B P τ = ((K + D : ℝ)⁻¹) * ∑ k : Fin K,
      ∫ ω : (Fin L → Bool) × (Fin L → ℝ), Real.log (1 + ‖∑ l,
        subcarrierChannelCoeff (ω.1 l) (ω.2 l) (τ l) K k‖ ^ 2 * P) ∂(modelMeasure L p_B) := by
  rfl

/-- Worst-case OFDM NCJT ergodic rate over residual delays `τ ∈ [0, τ_max]^L`. -/
noncomputable def ofdmWorstCaseNCJTRate (L K D : ℕ) (p_B : unitInterval) (P τ_max : ℝ) : ℝ :=
  sInf { R : ℝ | ∃ τ : Fin L → ℝ, (∀ l, τ l ∈ Set.Icc 0 τ_max) ∧
    R = ofdmNCJTRateAtDelay L K D p_B P τ }
/-- Definitional characterization of `ofdmWorstCaseNCJTRate`. -/
theorem ofdmWorstCaseNCJTRate_def :
    ofdmWorstCaseNCJTRate = fun (L K D : ℕ) (p_B : unitInterval) (P τ_max : ℝ) ↦
      sInf { R : ℝ | ∃ τ : Fin L → ℝ, (∀ l, τ l ∈ Set.Icc 0 τ_max) ∧
        R = ofdmNCJTRateAtDelay L K D p_B P τ } := by rfl
/-- Evaluation formula for `ofdmWorstCaseNCJTRate`. -/
@[simp] theorem ofdmWorstCaseNCJTRate_apply (L K D : ℕ) (p_B : unitInterval) (P τ_max : ℝ) :
    ofdmWorstCaseNCJTRate L K D p_B P τ_max = sInf { R : ℝ | ∃ τ : Fin L → ℝ,
      (∀ l, τ l ∈ Set.Icc 0 τ_max) ∧ R = ofdmNCJTRateAtDelay L K D p_B P τ } := by rfl

/-- Closed-form half-sample OFDM NCJT ergodic rate. -/
noncomputable def halfDelayNCJTRate (L K D : ℕ) (p_B : unitInterval) (P : ℝ) : ℝ :=
  ((K + D : ℝ)⁻¹) * ∑ k : Fin K, ∫ ω : (Fin L → Bool) × (Fin L → ℝ),
    Real.log (1 + ‖ncjtEffChannel ω.1 ω.2‖ ^ 2 * (P / 2) *
      (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)))) ∂(modelMeasure L p_B)
/-- Definitional characterization of `halfDelayNCJTRate`. -/
theorem halfDelayNCJTRate_def :
    halfDelayNCJTRate = fun (L K D : ℕ) (p_B : unitInterval) (P : ℝ) ↦ ((K + D : ℝ)⁻¹) *
      ∑ k : Fin K, ∫ ω : (Fin L → Bool) × (Fin L → ℝ), Real.log (1 + ‖ncjtEffChannel ω.1 ω.2‖ ^ 2
        * (P / 2) * (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ))))
        ∂(modelMeasure L p_B) := by rfl
/-- Evaluation formula for `halfDelayNCJTRate`. -/
@[simp] theorem halfDelayNCJTRate_apply (L K D : ℕ) (p_B : unitInterval) (P : ℝ) :
    halfDelayNCJTRate L K D p_B P = ((K + D : ℝ)⁻¹) * ∑ k : Fin K,
      ∫ ω : (Fin L → Bool) × (Fin L → ℝ), Real.log (1 + ‖ncjtEffChannel ω.1 ω.2‖ ^ 2 * (P / 2) *
        (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)))) ∂(modelMeasure L p_B) := by rfl

/-- Asymptotic limit of the half-sample OFDM NCJT ergodic rate as `K → ∞`. -/
noncomputable def halfDelayNCJTRateLimit (L : ℕ) (p_B : unitInterval) (P : ℝ) : ℝ :=
  ∫ ω : (Fin L → Bool) × (Fin L → ℝ), Real.log (1 + ‖ncjtEffChannel ω.1 ω.2‖ ^ 2 * (P / 4) +
    (Real.sqrt (1 + ‖ncjtEffChannel ω.1 ω.2‖ ^ 2 * P) - 1) / 2) ∂(modelMeasure L p_B)
/-- Definitional characterization of `halfDelayNCJTRateLimit`. -/
theorem halfDelayNCJTRateLimit_def :
    halfDelayNCJTRateLimit = fun (L : ℕ) (p_B : unitInterval) (P : ℝ) ↦
      ∫ ω : (Fin L → Bool) × (Fin L → ℝ), Real.log (1 + ‖ncjtEffChannel ω.1 ω.2‖ ^ 2 * (P / 4) +
        (Real.sqrt (1 + ‖ncjtEffChannel ω.1 ω.2‖ ^ 2 * P) - 1) / 2)
        ∂(modelMeasure L p_B) := by rfl
/-- Evaluation formula for `halfDelayNCJTRateLimit`. -/
@[simp] theorem halfDelayNCJTRateLimit_apply (L : ℕ) (p_B : unitInterval) (P : ℝ) :
    halfDelayNCJTRateLimit L p_B P = ∫ ω : (Fin L → Bool) × (Fin L → ℝ), Real.log (1 +
      ‖ncjtEffChannel ω.1 ω.2‖ ^ 2 * (P / 4) +
      (Real.sqrt (1 + ‖ncjtEffChannel ω.1 ω.2‖ ^ 2 * P) - 1) / 2) ∂(modelMeasure L p_B) := by rfl

/-- Per-subcarrier instantaneous rate `R_k` under OFDM phase diversity. -/
noncomputable def ofdmPhaseDivSubcarrierRate {L K : ℕ} (P : ℝ) (b : Fin L → Bool)
    (t : Fin L → ℝ) (φ : Fin L → Fin K → ℝ) (τ : Fin L → ℝ) (k : Fin K) : ℝ :=
  Real.log (1 + ‖∑ l : Fin L, subcarrierChannelCoeff (b l) (t l + φ l k) (τ l) K k‖ ^ 2 * P)
/-- Definitional characterization of `ofdmPhaseDivSubcarrierRate`. -/
theorem ofdmPhaseDivSubcarrierRate_def {L K : ℕ} :
    (ofdmPhaseDivSubcarrierRate : ℝ → (Fin L → Bool) → (Fin L → ℝ) → (Fin L → Fin K → ℝ) →
        (Fin L → ℝ) → Fin K → ℝ) = fun P b t φ τ k ↦ Real.log (1 + ‖∑ l : Fin L,
      subcarrierChannelCoeff (b l) (t l + φ l k) (τ l) K k‖ ^ 2 * P) := by rfl
/-- Evaluation formula for `ofdmPhaseDivSubcarrierRate`. -/
@[simp] theorem ofdmPhaseDivSubcarrierRate_apply {L K : ℕ} (P : ℝ) (b : Fin L → Bool)
    (t : Fin L → ℝ) (φ : Fin L → Fin K → ℝ) (τ : Fin L → ℝ) (k : Fin K) :
    ofdmPhaseDivSubcarrierRate P b t φ τ k = Real.log (1 + ‖∑ l : Fin L,
      subcarrierChannelCoeff (b l) (t l + φ l k) (τ l) K k‖ ^ 2 * P) := by rfl

/-- Conditional subcarrier expected rate `rBar_k(b)` given blockage profile `b`. -/
noncomputable def rBarSubcarrier {L : ℕ} (b : Fin L → Bool) (K : ℕ) (k : Fin K) (P : ℝ)
    (τ : Fin L → ℝ) : ℝ := ∫ t : Fin L → ℝ, Real.log (1 + ‖∑ l : Fin L,
  channelCoeff (b l) (t l) * fracDelayDFT (delayFrac (τ l)) K k‖ ^ 2 * P)
  ∂(Measure.pi fun _ : Fin L ↦ phaseMeasure)
/-- Definitional characterization of `rBarSubcarrier`. -/
theorem rBarSubcarrier_def {L : ℕ} :
    (rBarSubcarrier : (Fin L → Bool) → (K : ℕ) → Fin K → ℝ → (Fin L → ℝ) → ℝ) = fun b K k P τ ↦
      ∫ t : Fin L → ℝ, Real.log (1 + ‖∑ l : Fin L, channelCoeff (b l) (t l) *
        fracDelayDFT (delayFrac (τ l)) K k‖ ^ 2 * P)
        ∂(Measure.pi fun _ : Fin L ↦ phaseMeasure) := by rfl
/-- Evaluation formula for `rBarSubcarrier`. -/
@[simp] theorem rBarSubcarrier_apply {L : ℕ} (b : Fin L → Bool) (K : ℕ) (k : Fin K) (P : ℝ)
    (τ : Fin L → ℝ) : rBarSubcarrier b K k P τ = ∫ t : Fin L → ℝ, Real.log (1 + ‖∑ l : Fin L,
      channelCoeff (b l) (t l) * fracDelayDFT (delayFrac (τ l)) K k‖ ^ 2 * P)
      ∂(Measure.pi fun _ : Fin L ↦ phaseMeasure) := by rfl

/-- Asymptotically achievable OFDM phase-diversity outage rate at fixed delay `τ`. -/
noncomputable def ofdmPhaseDivOutageAtDelay (L K D : ℕ) (p_B : unitInterval) (P : ℝ)
    (τ : Fin L → ℝ) : ℝ :=
  outageRate (fun b : Fin L → Bool ↦ ((K + D : ℝ)⁻¹) * ∑ k : Fin K, rBarSubcarrier b K k P τ)
    (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B))
/-- Definitional characterization of `ofdmPhaseDivOutageAtDelay`. -/
theorem ofdmPhaseDivOutageAtDelay_def :
    ofdmPhaseDivOutageAtDelay = fun (L K D : ℕ) (p_B : unitInterval) (P : ℝ) (τ : Fin L → ℝ) ↦
      outageRate (fun b : Fin L → Bool ↦ ((K + D : ℝ)⁻¹) * ∑ k : Fin K, rBarSubcarrier b K k P τ)
        (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) := by rfl
/-- Evaluation formula for `ofdmPhaseDivOutageAtDelay`. -/
@[simp] theorem ofdmPhaseDivOutageAtDelay_apply (L K D : ℕ) (p_B : unitInterval) (P : ℝ)
    (τ : Fin L → ℝ) : ofdmPhaseDivOutageAtDelay L K D p_B P τ = outageRate
      (fun b : Fin L → Bool ↦ ((K + D : ℝ)⁻¹) * ∑ k : Fin K, rBarSubcarrier b K k P τ)
      (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) := by rfl

/-- Worst-case asymptotically achievable OFDM phase-diversity outage rate over
`τ ∈ [0, τ_max]^L`. -/
noncomputable def ofdmWorstCasePhaseDivOutage (L K D : ℕ) (p_B : unitInterval)
    (P τ_max : ℝ) : ℝ :=
  sInf { R : ℝ | ∃ τ : Fin L → ℝ, (∀ l, τ l ∈ Set.Icc 0 τ_max) ∧
    R = ofdmPhaseDivOutageAtDelay L K D p_B P τ }
/-- Definitional characterization of `ofdmWorstCasePhaseDivOutage`. -/
theorem ofdmWorstCasePhaseDivOutage_def :
    ofdmWorstCasePhaseDivOutage = fun (L K D : ℕ) (p_B : unitInterval) (P τ_max : ℝ) ↦
      sInf { R : ℝ | ∃ τ : Fin L → ℝ, (∀ l, τ l ∈ Set.Icc 0 τ_max) ∧
        R = ofdmPhaseDivOutageAtDelay L K D p_B P τ } := by rfl
/-- Evaluation formula for `ofdmWorstCasePhaseDivOutage`. -/
@[simp] theorem ofdmWorstCasePhaseDivOutage_apply (L K D : ℕ) (p_B : unitInterval)
    (P τ_max : ℝ) : ofdmWorstCasePhaseDivOutage L K D p_B P τ_max = sInf { R : ℝ |
      ∃ τ : Fin L → ℝ, (∀ l, τ l ∈ Set.Icc 0 τ_max) ∧
        R = ofdmPhaseDivOutageAtDelay L K D p_B P τ } := by rfl

/-- Half-sample expected subcarrier NCJT rate for `i` active transmitters. -/
noncomputable def rBarSubcarrierHalf (i K : ℕ) (k : Fin K) (P : ℝ) : ℝ :=
  ∫ t : Fin i → ℝ, Real.log (1 + ‖∑ l : Fin i, Complex.exp (Complex.I * t l)‖ ^ 2 * (P / 2) *
    (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)))) ∂(Measure.pi fun _ : Fin i ↦ phaseMeasure)
/-- Definitional characterization of `rBarSubcarrierHalf`. -/
theorem rBarSubcarrierHalf_def :
    rBarSubcarrierHalf = fun (i K : ℕ) (k : Fin K) (P : ℝ) ↦ ∫ t : Fin i → ℝ,
      Real.log (1 + ‖∑ l : Fin i, Complex.exp (Complex.I * t l)‖ ^ 2 * (P / 2) *
        (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ))))
        ∂(Measure.pi fun _ : Fin i ↦ phaseMeasure) := by rfl
/-- Evaluation formula for `rBarSubcarrierHalf`. -/
@[simp] theorem rBarSubcarrierHalf_apply (i K : ℕ) (k : Fin K) (P : ℝ) :
    rBarSubcarrierHalf i K k P = ∫ t : Fin i → ℝ, Real.log (1 + ‖∑ l : Fin i,
      Complex.exp (Complex.I * t l)‖ ^ 2 * (P / 2) *
      (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ))))
      ∂(Measure.pi fun _ : Fin i ↦ phaseMeasure) := by rfl

/-- Closed-form half-sample OFDM phase-diversity outage rate. -/
noncomputable def halfDelayPhaseDivOutage (L K D : ℕ) (p_B : unitInterval) (P : ℝ) : ℝ :=
  if hL : 1 ≤ L then (Finset.Icc 1 L).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩ fun i ↦
    (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).real {b | i ≤ activeCount b} *
      (((K + D : ℝ)⁻¹) * ∑ k : Fin K, rBarSubcarrierHalf i K k P) else 0
/-- Definitional characterization of `halfDelayPhaseDivOutage`. -/
theorem halfDelayPhaseDivOutage_def :
    halfDelayPhaseDivOutage = fun (L K D : ℕ) (p_B : unitInterval) (P : ℝ) ↦
      if hL : 1 ≤ L then (Finset.Icc 1 L).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩ fun i ↦
        (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).real {b | i ≤ activeCount b} *
          (((K + D : ℝ)⁻¹) * ∑ k : Fin K, rBarSubcarrierHalf i K k P) else 0 := by rfl
/-- Evaluation formula for `halfDelayPhaseDivOutage`. -/
@[simp] theorem halfDelayPhaseDivOutage_apply (L K D : ℕ) (p_B : unitInterval) (P : ℝ) :
    halfDelayPhaseDivOutage L K D p_B P = if hL : 1 ≤ L then (Finset.Icc 1 L).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩ fun i ↦ (Measure.pi fun _ : Fin L ↦
        Ber(false, true, p_B)).real {b | i ≤ activeCount b} *
        (((K + D : ℝ)⁻¹) * ∑ k : Fin K, rBarSubcarrierHalf i K k P) else 0 := by rfl
/-- Simplified `sup'` expression for `halfDelayPhaseDivOutage` when `1 ≤ L`. -/
theorem halfDelayPhaseDivOutage_of_one_le {L : ℕ} (hL : 1 ≤ L) (K D : ℕ) (p_B : unitInterval)
    (P : ℝ) : halfDelayPhaseDivOutage L K D p_B P = (Finset.Icc 1 L).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩ fun i ↦ (Measure.pi fun _ : Fin L ↦
        Ber(false, true, p_B)).real {b | i ≤ activeCount b} *
        (((K + D : ℝ)⁻¹) * ∑ k : Fin K, rBarSubcarrierHalf i K k P) := by
  rw [halfDelayPhaseDivOutage_apply]; split_ifs; rfl

/-- Asymptotic per-block expected rate `rBarAsync i P` under coarse synchronization. -/
noncomputable def rBarAsync (i : ℕ) (P : ℝ) : ℝ :=
  ∫ t : Fin i → ℝ, Real.log (1 + ‖∑ l : Fin i, Complex.exp (Complex.I * t l)‖ ^ 2 * (P / 4) +
    (Real.sqrt (1 + ‖∑ l : Fin i, Complex.exp (Complex.I * t l)‖ ^ 2 * P) - 1) / 2)
    ∂(Measure.pi fun _ : Fin i ↦ phaseMeasure)
/-- Definitional characterization of `rBarAsync`. -/
theorem rBarAsync_def : rBarAsync = fun (i : ℕ) (P : ℝ) ↦ ∫ t : Fin i → ℝ, Real.log (1 +
    ‖∑ l : Fin i, Complex.exp (Complex.I * t l)‖ ^ 2 * (P / 4) +
    (Real.sqrt (1 + ‖∑ l : Fin i, Complex.exp (Complex.I * t l)‖ ^ 2 * P) - 1) / 2)
    ∂(Measure.pi fun _ : Fin i ↦ phaseMeasure) := by rfl
/-- Evaluation formula for `rBarAsync`. -/
@[simp] theorem rBarAsync_apply (i : ℕ) (P : ℝ) : rBarAsync i P = ∫ t : Fin i → ℝ, Real.log (1 +
    ‖∑ l : Fin i, Complex.exp (Complex.I * t l)‖ ^ 2 * (P / 4) +
    (Real.sqrt (1 + ‖∑ l : Fin i, Complex.exp (Complex.I * t l)‖ ^ 2 * P) - 1) / 2)
    ∂(Measure.pi fun _ : Fin i ↦ phaseMeasure) := by rfl

/-- Asymptotic limit of the half-sample OFDM phase-diversity outage rate as `K → ∞`. -/
noncomputable def halfDelayPhaseDivOutageLimit (L : ℕ) (p_B : unitInterval) (P : ℝ) : ℝ :=
  if hL : 1 ≤ L then (Finset.Icc 1 L).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩ fun i ↦
    (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).real {b | i ≤ activeCount b} *
      rBarAsync i P else 0
/-- Definitional characterization of `halfDelayPhaseDivOutageLimit`. -/
theorem halfDelayPhaseDivOutageLimit_def :
    halfDelayPhaseDivOutageLimit = fun (L : ℕ) (p_B : unitInterval) (P : ℝ) ↦
      if hL : 1 ≤ L then (Finset.Icc 1 L).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩ fun i ↦
        (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).real {b | i ≤ activeCount b} *
          rBarAsync i P else 0 := by rfl
/-- Evaluation formula for `halfDelayPhaseDivOutageLimit`. -/
@[simp] theorem halfDelayPhaseDivOutageLimit_apply (L : ℕ) (p_B : unitInterval) (P : ℝ) :
    halfDelayPhaseDivOutageLimit L p_B P = if hL : 1 ≤ L then (Finset.Icc 1 L).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩ fun i ↦ (Measure.pi fun _ : Fin L ↦
        Ber(false, true, p_B)).real {b | i ≤ activeCount b} * rBarAsync i P else 0 := by rfl
/-- Simplified `sup'` expression for `halfDelayPhaseDivOutageLimit` when `1 ≤ L`. -/
theorem halfDelayPhaseDivOutageLimit_of_one_le {L : ℕ} (hL : 1 ≤ L) (p_B : unitInterval)
    (P : ℝ) : halfDelayPhaseDivOutageLimit L p_B P = (Finset.Icc 1 L).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩ fun i ↦ (Measure.pi fun _ : Fin L ↦
        Ber(false, true, p_B)).real {b | i ≤ activeCount b} * rBarAsync i P := by
  rw [halfDelayPhaseDivOutageLimit_apply]; split_ifs; rfl

/-! ### Shared half-sample subcarrier identity and Appendix D log-cosine Riemann limit -/

private lemma one_add_cos_nonneg (x : ℝ) : 0 ≤ 1 + Real.cos x := by
  linarith [Real.neg_one_le_cos x]

/-- Reduction of `rBarSubcarrierHalf` to `rBar` at effective power
`(P / 2) * (1 + cos (2π k / K))`. -/
theorem rBarSubcarrierHalf_eq_rBar (i K : ℕ) (k : Fin K) (P : ℝ) :
    rBarSubcarrierHalf i K k P =
      rBar i ((P / 2) * (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)))) := by
  rw [rBarSubcarrierHalf_apply, rBar_apply]; simp_rw [mul_assoc]

/-- At half-sample delays `τ = fun _ ↦ 1 / 2`, `rBarSubcarrier` depends only on `activeCount b`
and equals `rBarSubcarrierHalf (activeCount b) K k P`. -/
theorem rBarSubcarrier_half_eq_rBar {L : ℕ} (b : Fin L → Bool) (K : ℕ) (k : Fin K)
    {P : ℝ} (hP : 0 ≤ P) :
    rBarSubcarrier b K k P (fun _ ↦ 1 / 2) = rBarSubcarrierHalf (activeCount b) K k P := by
  let w := fracDelayDFT (delayFrac (1 / 2 : ℝ)) K k
  let Peff := (P / 2) * (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)))
  have hw : ‖w‖ ^ 2 = (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ))) / 2 := by
    dsimp [w]; rw [delayFrac_of_nonneg_lt_one (by norm_num), normSq_fracDelayDFT_half]
  rw [show rBarSubcarrier b K k P (fun _ ↦ 1 / 2) = ∫ t : Fin L → ℝ,
        Real.log (1 + ‖ncjtEffChannel b t‖ ^ 2 * Peff) ∂(Measure.pi fun _ ↦ phaseMeasure) by
      rw [rBarSubcarrier_apply]; refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      have hfac : ∑ l : Fin L, channelCoeff (b l) (t l) * w = ncjtEffChannel b t * w := by
        rw [← Finset.sum_mul, ncjtEffChannel_apply]
      dsimp [w] at hfac ⊢; rw [hfac, norm_mul, mul_pow, hw]
      dsimp [Peff]; congr 1; congr 1; ring,
    integral_ncjtEffChannel_phaseMeasure b (mul_nonneg (div_nonneg hP zero_le_two)
      (one_add_cos_nonneg _)), rBarSubcarrierHalf_eq_rBar]

/-- Appendix D shifted Riemann-sum plus log-cosine limit for half-sample OFDM rates: as `K → ∞`,
`((K + D)⁻¹) ∑ k, log (1 + a (P / 2) (1 + cos (2π k / K)))` converges to
`log (1 + a (P / 4) + (√(1 + a P) - 1) / 2)`. -/
theorem tendsto_avg_log_one_add_half_cos {a P : ℝ} (ha : 0 ≤ a) (hP : 0 ≤ P) (D : ℕ) :
    Filter.Tendsto (fun K : ℕ ↦ ((K + D : ℝ)⁻¹) * ∑ k : Fin K,
        Real.log (1 + a * (P / 2) * (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)))))
      Filter.atTop (𝓝 (Real.log (1 + a * (P / 4) + (Real.sqrt (1 + a * P) - 1) / 2))) := by
  let u : ℝ := a * P; have hu : 0 ≤ u := mul_nonneg ha hP
  let φ : ℝ → ℝ := fun x ↦ Real.log (1 + (u / 2) * (1 + Real.cos (2 * Real.pi * x)))
  have hpos : ∀ x : ℝ, 0 < 1 + (u / 2) * (1 + Real.cos (2 * Real.pi * x)) := fun x ↦
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by positivity) (one_add_cos_nonneg _))
  let intVal : ℝ := ∫ x in (0 : ℝ)..1, φ x
  have hI_val : intVal = Real.log (1 + a * (P / 4) + (Real.sqrt (1 + a * P) - 1) / 2) := by
    let s : ℝ := Real.sqrt (u / 4)
    have hnorm (θ : ℝ) : ‖(s : ℂ) + Complex.exp (Complex.I * θ) * (s : ℂ)‖ ^ 2 * 1 =
        (u / 2) * (1 + Real.cos θ) := by
      have h1e : ‖(1 : ℂ) + Complex.exp (Complex.I * θ)‖ ^ 2 = 2 * (1 + Real.cos θ) := by
        rw [show (1 : ℂ) + Complex.exp (Complex.I * θ) = ((1 + Real.cos θ : ℝ) : ℂ) +
              (Real.sin θ : ℂ) * Complex.I by
            rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
              ← Complex.ofReal_sin]; push_cast; ring,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
        nlinarith [Real.cos_sq_add_sin_sq θ]
      rw [show (s : ℂ) + Complex.exp (Complex.I * θ) * (s : ℂ) =
          (s : ℂ) * (1 + Complex.exp (Complex.I * θ)) by ring, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
        h1e]; ring
    have hsub : intVal = ∫ θ, Real.log (1 + ‖(s : ℂ) +
        Complex.exp (Complex.I * θ) * (s : ℂ)‖ ^ 2 * 1) ∂uniformMeasure 0 (2 * Real.pi) := by
      rw [integral_uniformMeasure Real.two_pi_pos.le, sub_zero, smul_eq_mul]
      dsimp [intVal]; rw [intervalIntegral.integral_comp_mul_left
          (fun θ : ℝ ↦ Real.log (1 + (u / 2) * (1 + Real.cos θ))) Real.two_pi_pos.ne',
        mul_zero, mul_one, smul_eq_mul]; simp_rw [hnorm]
    rw [hsub, expected_log_one_add_mul_norm_sq_phaseShift (s : ℂ) (s : ℂ) 1 zero_le_one,
      closedFormGain_apply, show ‖(s : ℂ)‖ ^ 2 * 1 = u / 4 by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (by positivity), mul_one],
      show (1 + (u / 4 + u / 4)) ^ 2 - 4 * (u / 4) * (u / 4) = 1 + u by ring]
    congr 1; dsimp [u]; ring
  have hrem := Asymptotics.tendsto_shiftedRiemannSum_sub_integral_of_contDiffOn
    ((ContDiff.log (by fun_prop) fun x ↦ (hpos x).ne').contDiffOn)
    (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
  rw [show φ 1 - φ 0 = 0 by simp [φ], mul_zero] at hrem
  have hratio : Filter.Tendsto (fun K : ℕ ↦ (K : ℝ) / ((K : ℝ) + (D : ℝ))) Filter.atTop (𝓝 1) := by
    have hdiv := ((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (D : ℝ))).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))).inv₀ (by norm_num)
    rw [mul_zero, add_zero, inv_one] at hdiv
    refine hdiv.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with K hK
    have hK0 : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'; dsimp; field_simp [hK0]
  have hscaled : Filter.Tendsto (fun K : ℕ ↦ ((K : ℝ) / ((K : ℝ) + (D : ℝ))) *
        ((K : ℝ)⁻¹ * (Asymptotics.shiftedRiemannSum K 0 φ - (K : ℝ) * intVal) + intVal))
      Filter.atTop (𝓝 intVal) := by
    simpa using hratio.mul (((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul
      hrem).add tendsto_const_nhds)
  rw [← hI_val]; refine hscaled.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with K hK
  have hK0 : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  rw [show Asymptotics.shiftedRiemannSum K 0 φ = ∑ k : Fin K, Real.log (1 + a * (P / 2) *
        (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)))) by
      rw [Asymptotics.shiftedRiemannSum_apply]
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
        (Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ Real.log (1 + a * (P / 2) *
          (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ))))) K).symm
      dsimp [φ, u]; rw [add_zero, show 2 * Real.pi * ((k : ℝ) / (K : ℝ)) =
        2 * Real.pi * (k : ℝ) / (K : ℝ) by ring]; congr 1; congr 1; ring]
  field_simp [hK0]; ring

end Papers.arxiv_2308_02324
