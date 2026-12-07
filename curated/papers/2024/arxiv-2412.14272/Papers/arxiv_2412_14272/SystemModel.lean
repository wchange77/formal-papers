module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikos G. Evgenidis, Nikos A. Mitsiou,
   Sotiris A. Tegos, Panagiotis D. Diamantoulakis, George K. Karagiannidis, "Split Learning in
   Computer Vision for Semantic Segmentation Delay Minimization", arXiv:2412.14272 (v1),
   https://arxiv.org/abs/2412.14272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2412_14272.Architecture

import PaperLib.Analysis.Convex.LogScale
import PaperLib.Analysis.Convex.PerspectiveRecession
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Wireless Channel, Shannon Rate, and Split-Learning Delay Model (`arXiv:2412.14272`)

Formalization of the wireless physical layer, Shannon capacity concavity, and split-learning
inference delay model from Sections II–V of Nikos G. Evgenidis, Nikos A. Mitsiou, Sotiris A.
Tegos, Panagiotis D. Diamantoulakis, and George K. Karagiannidis, *"Split Learning in Computer
Vision for Semantic Segmentation Delay Minimization"* (`arXiv:2412.14272v1`).

## Main declarations

- **Wireless Physical Layer & Shannon Rate (`Eq. (1)`)**: `WirelessChannel`, `pathLoss`,
  `effectiveSNR`, `shannonRate`, together with positivity, continuity, zero-limit at `0⁺`,
  strict monotonicity, concavity, and convexity of inverse rate `B ↦ d / shannonRate γ B`.
- **Inference Delay Components (`Eqs. (2)–(4)`)**: `EdgeDevice`, `inferenceDelay`,
  `localTxDelay`, `serverWorkload`, and bandwidth monotonicity/continuity/convexity of
  `localTxDelay`.
- **Concrete Segmentation Edge Devices (`Table IV`)**: `unitSNRDevice` and `sampleENetDevice`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.14272v1`):
- Section II: path loss $L_p(d)$ and Shannon rate Eq. `(1)`.
- Section III & Section IV: per-layer delay $J_{k,l}$, local-plus-transmission delay $C_{k,l}$, and
  server workload $F_{k,l}$.
- Section V: Table IV simulation parameters.

## Formalization Notes

None in Sections II–III.
-/

public section

namespace Papers.arxiv_2412_14272

open Set Filter Topology Real

/-! ### Wireless Physical Layer and Shannon Rate Convexity (Eq. (1)) -/

section Wireless

/-- Wireless channel and link characteristics for edge device $k$ (`Section II`, `Eq. (1)`). -/
@[ext]
structure WirelessChannel where
  /-- Transmit power $P_k > 0$ (W). -/
  power : ℝ
  /-- Transmitter antenna gain $G_t > 0$ (linear). -/
  gainTx : ℝ
  /-- Receiver antenna gain $G_r > 0$ (linear). -/
  gainRx : ℝ
  /-- Carrier wavelength $\lambda > 0$ (m). -/
  wavelength : ℝ
  /-- Distance $d > 0$ from the BS (m). -/
  distance : ℝ
  /-- Path loss exponent $n \ge 0$. -/
  pathLossExp : ℝ
  /-- Complex small-scale fading coefficient $h_k \ne 0$. -/
  fading : ℂ
  /-- Noise power spectral density $N_0 > 0$ (W/Hz). -/
  noisePSD : ℝ
  power_pos : 0 < power
  gainTx_pos : 0 < gainTx
  gainRx_pos : 0 < gainRx
  wavelength_pos : 0 < wavelength
  distance_pos : 0 < distance
  pathLossExp_nonneg : 0 ≤ pathLossExp
  fading_ne_zero : fading ≠ 0
  noisePSD_pos : 0 < noisePSD

/-- Free-space / environmental path loss $L_p(d) = (4 \pi d / \lambda)^{-n}$ (`Section II`). -/
noncomputable def pathLoss (d lam n : ℝ) : ℝ := (4 * Real.pi * d / lam) ^ (-n)
lemma pathLoss_def (d lam n : ℝ) : pathLoss d lam n = (4 * Real.pi * d / lam) ^ (-n) := by rfl

theorem pathLoss_pos {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) (n : ℝ) :
    0 < pathLoss d lam n := by
  rw [pathLoss_def]
  exact Real.rpow_pos_of_pos (div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hd) hlam) _

/-- Aggregate channel-to-noise coefficient
$\gamma_k = \frac{P_k G_t G_r L_p(d) |h_k|^2}{N_0}$ appearing in `Eq. (1)`. -/
noncomputable def effectiveSNR (w : WirelessChannel) : ℝ :=
  w.power * w.gainTx * w.gainRx * pathLoss w.distance w.wavelength w.pathLossExp *
    ‖w.fading‖ ^ 2 / w.noisePSD
lemma effectiveSNR_def (w : WirelessChannel) :
    effectiveSNR w = w.power * w.gainTx * w.gainRx *
      pathLoss w.distance w.wavelength w.pathLossExp * ‖w.fading‖ ^ 2 / w.noisePSD := by rfl

theorem effectiveSNR_pos (w : WirelessChannel) : 0 < effectiveSNR w := by
  rw [effectiveSNR_def]
  have hf : 0 < ‖w.fading‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr w.fading_ne_zero)
  exact div_pos
    (mul_pos (mul_pos (mul_pos (mul_pos w.power_pos w.gainTx_pos) w.gainRx_pos)
      (pathLoss_pos w.distance_pos w.wavelength_pos w.pathLossExp)) hf) w.noisePSD_pos

/-- Achievable transmission rate $R_k(B_k) = B_k \log_2 \left(1 + \frac{\gamma_k}{B_k}\right)$
from `Eq. (1)`. -/
noncomputable def shannonRate (γ B : ℝ) : ℝ := B * Real.logb 2 (1 + γ / B)
lemma shannonRate_def (γ B : ℝ) : shannonRate γ B = B * Real.logb 2 (1 + γ / B) := by rfl
@[simp, grind =] lemma shannonRate_apply (γ B : ℝ) :
    shannonRate γ B = B * Real.logb 2 (1 + γ / B) := by rfl

/-- Wireless rate of `WirelessChannel` at bandwidth `B`. -/
noncomputable def WirelessChannel.rate (w : WirelessChannel) (B : ℝ) : ℝ :=
  shannonRate (effectiveSNR w) B
lemma WirelessChannel.rate_def (w : WirelessChannel) (B : ℝ) :
    w.rate B = shannonRate (effectiveSNR w) B := by rfl

theorem shannonRate_pos {γ B : ℝ} (hγ : 0 < γ) (hB : 0 < B) : 0 < shannonRate γ B := by
  rw [shannonRate_apply]
  exact mul_pos hB (Real.logb_pos (by norm_num) (by linarith [div_pos hγ hB]))

theorem shannonRate_eq_div_log_two (γ B : ℝ) :
    shannonRate γ B = (B * Real.log (1 + γ / B)) / Real.log 2 := by
  rw [shannonRate_apply, Real.logb, mul_div_assoc']

/-- Continuity of `B ↦ shannonRate γ B` on `(0, ∞)` when `0 < γ`. -/
theorem continuousOn_shannonRate {γ : ℝ} (hγ : 0 < γ) :
    ContinuousOn (shannonRate γ) (Set.Ioi 0) :=
  ((continuousOn_id.mul (ContinuousOn.log
    (continuousOn_const.add (continuousOn_const.div continuousOn_id fun _ (hx : 0 < _) ↦ hx.ne'))
    fun _ (hx : 0 < _) ↦ (add_pos zero_lt_one (div_pos hγ hx)).ne')).div_const
      (Real.log 2)).congr fun x _ ↦ shannonRate_eq_div_log_two γ x

/-- Derivative of `B ↦ B * Real.log (1 + γ / B)` at `B > 0`. -/
theorem hasDerivAt_mul_log_one_add_div {γ B : ℝ} (hγ : 0 < γ) (hB : 0 < B) :
    HasDerivAt (fun x ↦ x * Real.log (1 + γ / x))
      (Real.log (1 + γ / B) - γ / (B + γ)) B := by
  have hBne : B ≠ 0 := hB.ne'
  have h1pos : 0 < 1 + γ / B := by positivity
  have hdiv : HasDerivAt (fun x ↦ 1 + γ / x) (-(γ / B ^ 2)) B := by
    simpa [div_eq_mul_inv, neg_div] using ((hasDerivAt_inv hBne).const_mul γ).const_add 1
  refine ((hasDerivAt_id B).mul (HasDerivAt.log hdiv h1pos.ne')).congr_deriv ?_
  have hBadd : B + γ ≠ 0 := (add_pos hB hγ).ne'
  simp only [id_eq, one_mul]; field_simp [hBne, hBadd]; ring

/-- Strict positivity of the first derivative of `B ↦ B * Real.log (1 + γ / B)` on `(0, ∞)`. -/
theorem deriv_mul_log_one_add_div_pos {γ B : ℝ} (hγ : 0 < γ) (hB : 0 < B) :
    0 < Real.log (1 + γ / B) - γ / (B + γ) := by
  have hlt1 : B / (B + γ) < 1 := (div_lt_one (add_pos hB hγ)).mpr (lt_add_of_pos_right B hγ)
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hB (add_pos hB hγ)) hlt1.ne
  have hinv : (B / (B + γ))⁻¹ = 1 + γ / B := by field_simp [hB.ne', (add_pos hB hγ).ne']
  have hneg : Real.log (B / (B + γ)) = -Real.log (1 + γ / B) := by
    rw [show B / (B + γ) = (1 + γ / B)⁻¹ by rw [← hinv, inv_inv], Real.log_inv]
  have hrhs : 1 - B / (B + γ) = γ / (B + γ) := by field_simp [(add_pos hB hγ).ne']; ring
  linarith

/-- For fixed `γ > 0`, `B ↦ shannonRate γ B` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_shannonRate {γ : ℝ} (hγ : 0 < γ) :
    StrictMonoOn (shannonRate γ) (Set.Ioi 0) := by
  have hmono : StrictMonoOn (fun x ↦ x * Real.log (1 + γ / x)) (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ fun x hx ↦ ?_
    · exact continuousOn_id.mul (ContinuousOn.log
        (continuousOn_const.add
          (continuousOn_const.div continuousOn_id fun _ (hx : 0 < _) ↦ hx.ne'))
        fun _ (hx : 0 < _) ↦ (add_pos zero_lt_one (div_pos hγ hx)).ne')
    · rw [interior_Ioi] at hx
      rw [(hasDerivAt_mul_log_one_add_div hγ hx).deriv]
      exact deriv_mul_log_one_add_div_pos hγ hx
  intro a ha b hb hab
  rw [shannonRate_eq_div_log_two, shannonRate_eq_div_log_two]
  exact div_lt_div_of_pos_right (hmono ha hb hab) (Real.log_pos (by norm_num))

/-- As bandwidth `B → 0⁺`, `shannonRate γ B → 0` (used to solve `C_k(B_k) = target` via IVT). -/
theorem tendsto_shannonRate_nhdsGT_zero {γ : ℝ} (hγ : 0 ≤ γ) :
    Tendsto (shannonRate γ) (𝓝[>] 0) (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ ↦ x * Real.log (1 + γ / x)) (𝓝[>] 0) (𝓝 0) := by
    rcases hγ.eq_or_lt with rfl | hγpos
    · simp only [zero_div, add_zero, Real.log_one, mul_zero]; exact tendsto_const_nhds
    · have hmul_log : Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
        refine (tendsto_log_div_rpow_nhdsGT_zero (r := (-1 : ℝ)) (by norm_num)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x _
        rw [Real.rpow_neg_one, div_inv_eq_mul, mul_comm]
      have hsum : Tendsto (fun x : ℝ ↦ x * Real.log (x + γ)) (𝓝[>] 0) (𝓝 0) := by
        have hadd : Tendsto (fun x : ℝ ↦ x + γ) (𝓝[>] 0) (𝓝 (0 + γ)) :=
          (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).add tendsto_const_nhds
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul
          ((Real.continuousAt_log (by linarith)).tendsto.comp hadd)
      have hdiff := hsum.sub hmul_log; rw [sub_zero] at hdiff
      refine hdiff.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      rw [show 1 + γ / x = (x + γ) / x by field_simp [hx.ne'],
        Real.log_div (add_pos hx hγpos).ne' hx.ne', mul_sub]
  have hdiv := hlog.div_const (Real.log 2); rw [zero_div] at hdiv
  exact hdiv.congr fun B ↦ (shannonRate_eq_div_log_two γ B).symm

/-- Concavity of `B ↦ shannonRate γ B` on `(0, ∞)` via `TauCeti.convexOn_realPerspective`. -/
theorem concaveOn_shannonRate {γ : ℝ} (hγ : 0 ≤ γ) :
    ConcaveOn ℝ (Set.Ioi 0) (shannonRate γ) := by
  have hf_conc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun x ↦ Real.log (1 + γ * x)) := by
    refine ⟨convex_Ioi 0, fun x (hx : 0 < x) y (hy : 0 < y) a b ha hb hab ↦ ?_⟩
    have hx' : 0 < 1 + γ * x := by positivity
    have hy' : 0 < 1 + γ * y := by positivity
    have hcombo : a * (1 + γ * x) + b * (1 + γ * y) = 1 + γ * (a * x + b * y) := by
      calc a * (1 + γ * x) + b * (1 + γ * y) = (a + b) + γ * (a * x + b * y) := by ring
        _ = 1 + γ * (a * x + b * y) := by rw [hab]
    rcases ha.eq_or_lt with rfl | ha'
    · simp at hab; simp [hab]
    · rcases hb.eq_or_lt with rfl | hb'
      · simp at hab; simp [hab]
      · by_cases hxy : 1 + γ * x = 1 + γ * y
        · simp only [smul_eq_mul]
          have haxby : 1 + γ * (a * x + b * y) = 1 + γ * x := by
            rw [← hcombo, hxy, ← add_mul, hab, one_mul]
          rw [haxby, ← hxy, ← add_mul, hab, one_mul]
        · simpa [smul_eq_mul, hcombo] using (strictConcaveOn_log_Ioi.2 hx' hy' hxy ha' hb' hab).le
  have hg_conv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x ↦ -Real.log (1 + γ * x)) := hf_conc.neg
  have hpersp := TauCeti.convexOn_realPerspective hg_conv
  have hconc_mul : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun B ↦ B * Real.log (1 + γ / B)) := by
    refine ⟨convex_Ioi 0, fun B₁ (hB₁ : 0 < B₁) B₂ (hB₂ : 0 < B₂) a b ha hb hab ↦ ?_⟩
    have hp₁ : ((1 : ℝ), B₁) ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Set.Ioi (0 : ℝ)} :=
      ⟨hB₁, by simpa [smul_eq_mul] using inv_pos.mpr hB₁⟩
    have hp₂ : ((1 : ℝ), B₂) ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Set.Ioi (0 : ℝ)} :=
      ⟨hB₂, by simpa [smul_eq_mul] using inv_pos.mpr hB₂⟩
    have hineq := hpersp.2 hp₁ hp₂ ha hb hab
    have hBcombo : 0 < a * B₁ + b * B₂ := by
      rcases ha.eq_or_lt with rfl | ha'
      · simp at hab; simpa [hab] using hB₂
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hB₁) (mul_nonneg hb hB₂.le)
    rw [TauCeti.realPerspective_of_pos _ hp₁.1, TauCeti.realPerspective_of_pos _ hp₂.1,
      TauCeti.realPerspective_of_pos _ (by simpa [smul_eq_mul] using hBcombo)] at hineq
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, mul_one,
      hab, ← div_eq_mul_inv] at hineq
    simp only [smul_eq_mul]; linarith
  refine ⟨convex_Ioi 0, fun B₁ hB₁ B₂ hB₂ a b ha hb hab ↦ ?_⟩
  have h := hconc_mul.2 hB₁ hB₂ ha hb hab
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [shannonRate_eq_div_log_two, smul_eq_mul] at h ⊢
  calc a * (B₁ * Real.log (1 + γ / B₁) / Real.log 2) +
          b * (B₂ * Real.log (1 + γ / B₂) / Real.log 2)
      = (a * (B₁ * Real.log (1 + γ / B₁)) + b * (B₂ * Real.log (1 + γ / B₂))) / Real.log 2 := by
        ring
    _ ≤ ((a * B₁ + b * B₂) * Real.log (1 + γ / (a * B₁ + b * B₂))) / Real.log 2 :=
        div_le_div_of_nonneg_right h hl2.le

/-- Inverse Shannon rate `B ↦ (shannonRate γ B)⁻¹` is convex on `(0, ∞)` when `0 < γ`. -/
theorem convexOn_inv_shannonRate {γ : ℝ} (hγ : 0 < γ) :
    ConvexOn ℝ (Set.Ioi 0) (fun B ↦ (shannonRate γ B)⁻¹) := by
  have hconc := concaveOn_shannonRate hγ.le
  refine ⟨convex_Ioi 0, fun B₁ (hB₁ : 0 < B₁) B₂ (hB₂ : 0 < B₂) a b ha hb hab ↦ ?_⟩
  have hr₁ := shannonRate_pos hγ hB₁; have hr₂ := shannonRate_pos hγ hB₂
  have hr_comb : a * shannonRate γ B₁ + b * shannonRate γ B₂ ≤ shannonRate γ (a * B₁ + b * B₂) :=
    by simpa [smul_eq_mul] using hconc.2 hB₁ hB₂ ha hb hab
  have hr_pos : 0 < a * shannonRate γ B₁ + b * shannonRate γ B₂ := by
    rcases ha.eq_or_lt with rfl | ha'
    · simp at hab; simpa [hab] using hr₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hr₁) (mul_nonneg hb hr₂.le)
  exact (inv_anti₀ hr_pos hr_comb).trans
    (by simpa [smul_eq_mul] using Convex.convexOn_inv_Ioi.2 hr₁ hr₂ ha hb hab)

/-- Nonnegative scaled inverse rate `B ↦ d / shannonRate γ B` is convex on `(0, ∞)`. -/
theorem convexOn_div_shannonRate {d γ : ℝ} (hd : 0 ≤ d) (hγ : 0 < γ) :
    ConvexOn ℝ (Set.Ioi 0) (fun B ↦ d / shannonRate γ B) := by
  simpa [div_eq_mul_inv] using (convexOn_inv_shannonRate hγ).smul hd

end Wireless

/-! ### Edge Devices and Delay Functions (Eqs. (2)–(4)) -/

section Delays

/-- Edge device $k$ equipped with a semantic segmentation architecture, pooling-index pairing,
wireless channel, and local processor frequency (`Sections II–III`). -/
structure EdgeDevice (L : ℕ) where
  /-- Device semantic segmentation architecture. -/
  arch : SegArchitecture L
  /-- Upsampling pairing map for pooling-index transmission $\tau_{k,l}$. -/
  pairedUpsample : Fin L → Option (Fin L)
  /-- Wireless channel to the base station. -/
  wireless : WirelessChannel
  /-- Local computational capacity $f_k > 0$ (FLOPS). -/
  deviceFreq : ℝ
  deviceFreq_pos : 0 < deviceFreq

/-- Effective data size $D_{k,l} + \tau_{k,l}$ transmitted when device $k$ slices at BM $l$. -/
def EdgeDevice.txDataBits {L : ℕ} (dev : EdgeDevice L) (l : Fin L) : ℝ :=
  (dev.arch.modules l).outputBits + dev.arch.indexDataBits dev.pairedUpsample l
lemma EdgeDevice.txDataBits_def {L : ℕ} (dev : EdgeDevice L) (l : Fin L) :
    dev.txDataBits l =
      (dev.arch.modules l).outputBits + dev.arch.indexDataBits dev.pairedUpsample l := by rfl

theorem EdgeDevice.txDataBits_nonneg {L : ℕ} (dev : EdgeDevice L) (l : Fin L) :
    0 ≤ dev.txDataBits l := by
  rw [EdgeDevice.txDataBits_def]
  exact add_nonneg (dev.arch.outputBits_nonneg l)
    (dev.arch.indexDataBits_nonneg dev.pairedUpsample l)

/-- Local processing plus transmission delay $C_{k,l}(B_k)$ from `Eq. (3)`. -/
noncomputable def localTxDelay {L : ℕ} (dev : EdgeDevice L) (l : Fin L) (B : ℝ) : ℝ :=
  dev.txDataBits l / dev.wireless.rate B + dev.arch.cumWorkload l / dev.deviceFreq
lemma localTxDelay_def {L : ℕ} (dev : EdgeDevice L) (l : Fin L) (B : ℝ) :
    localTxDelay dev l B =
      dev.txDataBits l / dev.wireless.rate B + dev.arch.cumWorkload l / dev.deviceFreq := by rfl
@[simp, grind =] lemma localTxDelay_apply {L : ℕ} (dev : EdgeDevice L) (l : Fin L) (B : ℝ) :
    localTxDelay dev l B =
      dev.txDataBits l / dev.wireless.rate B + dev.arch.cumWorkload l / dev.deviceFreq := by rfl

theorem localTxDelay_nonneg {L : ℕ} (dev : EdgeDevice L) (l : Fin L) {B : ℝ} (hB : 0 < B) :
    0 ≤ localTxDelay dev l B := by
  rw [localTxDelay_apply, WirelessChannel.rate_def]
  exact add_nonneg (div_nonneg (dev.txDataBits_nonneg l)
    (shannonRate_pos (effectiveSNR_pos dev.wireless) hB).le)
    (div_nonneg (dev.arch.cumWorkload_nonneg l) dev.deviceFreq_pos.le)

/-- Continuity of `B ↦ localTxDelay dev l B` on `(0, ∞)`. -/
theorem continuousOn_localTxDelay {L : ℕ} (dev : EdgeDevice L) (l : Fin L) :
    ContinuousOn (fun B ↦ localTxDelay dev l B) (Set.Ioi 0) := by
  have hγ := effectiveSNR_pos dev.wireless
  have hrate : ContinuousOn (fun B ↦ dev.wireless.rate B) (Set.Ioi 0) :=
    (continuousOn_shannonRate hγ).congr fun B _ ↦ WirelessChannel.rate_def dev.wireless B
  simp only [localTxDelay_apply]
  exact (continuousOn_const.div hrate fun B hB ↦ by
    rw [WirelessChannel.rate_def]; exact (shannonRate_pos hγ hB).ne').add continuousOn_const

/-- For `0 < dev.txDataBits l`, `B ↦ localTxDelay dev l B` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_localTxDelay {L : ℕ} (dev : EdgeDevice L) (l : Fin L)
    (hD : 0 < dev.txDataBits l) :
    StrictAntiOn (fun B ↦ localTxDelay dev l B) (Set.Ioi 0) := by
  have hγ := effectiveSNR_pos dev.wireless
  intro a ha b hb hab
  simp only [localTxDelay_apply, WirelessChannel.rate_def]
  exact add_lt_add_left (div_lt_div_of_pos_left hD (shannonRate_pos hγ ha)
    (strictMonoOn_shannonRate hγ ha hb hab)) _

/-- For fixed device and cut layer, `B ↦ localTxDelay dev l B` is antitone on `(0, ∞)`. -/
theorem antitoneOn_localTxDelay {L : ℕ} (dev : EdgeDevice L) (l : Fin L) :
    AntitoneOn (fun B ↦ localTxDelay dev l B) (Set.Ioi 0) := by
  rcases (dev.txDataBits_nonneg l).eq_or_lt with h0 | hpos
  · intro _ _ _ _ _; simp [localTxDelay_apply, ← h0]
  · exact (strictAntiOn_localTxDelay dev l hpos).antitoneOn

/-- As `B → 0⁺`, `localTxDelay dev l B → +∞` whenever `0 < dev.txDataBits l`. -/
theorem tendsto_localTxDelay_nhdsGT_zero {L : ℕ} (dev : EdgeDevice L) (l : Fin L)
    (hD : 0 < dev.txDataBits l) :
    Tendsto (fun B ↦ localTxDelay dev l B) (𝓝[>] 0) atTop := by
  have hγ := effectiveSNR_pos dev.wireless
  have hrate_gt : Tendsto (fun B ↦ dev.wireless.rate B) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_shannonRate_nhdsGT_zero hγ.le).congr fun B ↦
        (WirelessChannel.rate_def dev.wireless B).symm)
      (by filter_upwards [self_mem_nhdsWithin] with B hB
          rw [WirelessChannel.rate_def]; exact shannonRate_pos hγ hB)
  have hmul : Tendsto (fun B ↦ dev.txDataBits l / dev.wireless.rate B) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using
      Tendsto.const_mul_atTop hD (tendsto_inv_nhdsGT_zero.comp hrate_gt)
  simp only [localTxDelay_apply]; exact hmul.atTop_add tendsto_const_nhds

/-- For fixed device and cut layer, `B ↦ localTxDelay dev l B` is convex on `(0, ∞)`. -/
theorem convexOn_localTxDelay {L : ℕ} (dev : EdgeDevice L) (l : Fin L) :
    ConvexOn ℝ (Set.Ioi 0) (fun b ↦ localTxDelay dev l b) :=
  ((convexOn_div_shannonRate (dev.txDataBits_nonneg l) (effectiveSNR_pos dev.wireless)).add
    (convexOn_const (dev.arch.cumWorkload l / dev.deviceFreq) (convex_Ioi 0))).congr
      fun _ _ ↦ by simp [localTxDelay_apply, WirelessChannel.rate_def]

/-- Remaining server workload $F_{k,l} = \sum_{j=l+1}^{L} W_{k,j}$ from `Eq. (4)`. -/
def serverWorkload {L : ℕ} (dev : EdgeDevice L) (l : Fin L) : ℝ := dev.arch.remWorkload l
lemma serverWorkload_def {L : ℕ} (dev : EdgeDevice L) (l : Fin L) :
    serverWorkload dev l = dev.arch.remWorkload l := by rfl
@[simp, grind =] lemma serverWorkload_apply {L : ℕ} (dev : EdgeDevice L) (l : Fin L) :
    serverWorkload dev l = dev.arch.remWorkload l := by rfl

theorem serverWorkload_nonneg {L : ℕ} (dev : EdgeDevice L) (l : Fin L) :
    0 ≤ serverWorkload dev l := by
  rw [serverWorkload_apply]; exact dev.arch.remWorkload_nonneg l

/-- Total parallel inference delay $J_{k,l}(B_k, f_{k,s})$ from `Eq. (2)`. -/
noncomputable def inferenceDelay {L : ℕ} (dev : EdgeDevice L) (l : Fin L) (B fS : ℝ) : ℝ :=
  (dev.arch.modules l).outputBits / dev.wireless.rate B +
    dev.arch.indexDataBits dev.pairedUpsample l / dev.wireless.rate B +
    dev.arch.cumWorkload l / dev.deviceFreq +
    dev.arch.remWorkload l / fS
lemma inferenceDelay_def {L : ℕ} (dev : EdgeDevice L) (l : Fin L) (B fS : ℝ) :
    inferenceDelay dev l B fS =
      (dev.arch.modules l).outputBits / dev.wireless.rate B +
        dev.arch.indexDataBits dev.pairedUpsample l / dev.wireless.rate B +
        dev.arch.cumWorkload l / dev.deviceFreq +
        dev.arch.remWorkload l / fS := by rfl

/-- Decomposition $J_{k,l}(B_k, f_{k,s}) = C_{k,l}(B_k) + F_{k,l} / f_{k,s}$ (`Eqs. (2)–(4)`). -/
theorem inferenceDelay_eq_localTxDelay_add {L : ℕ} (dev : EdgeDevice L) (l : Fin L)
    (B fS : ℝ) :
    inferenceDelay dev l B fS = localTxDelay dev l B + serverWorkload dev l / fS := by
  simp only [inferenceDelay_def, localTxDelay_apply, EdgeDevice.txDataBits_def,
    serverWorkload_apply, add_div]

theorem inferenceDelay_nonneg {L : ℕ} (dev : EdgeDevice L) (l : Fin L) {B fS : ℝ}
    (hB : 0 < B) (hfS : 0 ≤ fS) : 0 ≤ inferenceDelay dev l B fS := by
  rw [inferenceDelay_eq_localTxDelay_add]
  exact add_nonneg (localTxDelay_nonneg dev l hB) (div_nonneg (serverWorkload_nonneg dev l) hfS)

end Delays

/-! ### Balanced Unit-SNR CNN Device and Table IV ENet Device -/

section ENetDevices

private noncomputable def unitDownBM (d : ℝ) : BottleneckModule where
  kind := .downsampling
  otherBranch := [.maxPool ⟨1, 1, 4, 4, 2, 2, 0, 0, 2, 2, 1, 1, 0, 0⟩]
  mainBranch := [.conv ⟨1, 1, 4, 4, 2, 2, 0, 0, 2, 2, 1, 1, 0, 0⟩]
  workload := 44
  outputBits := d - 3 / 2000
  indexBits := 1 / 2000

private def unitUpBM (m : ℕ) : BottleneckModule where
  kind := .upsampling
  otherBranch := [.maxUnpool ⟨1, m, 2, 2, 2, 2, 0, 0, 2, 2, 1, 1, 0, 0⟩]
  mainBranch := [.transposeConv ⟨1, m, 2, 2, 2, 2, 0, 0, 2, 2, 1, 1, 0, 0⟩]
  workload := 128 * (m : ℝ)
  outputBits := 128 * (m : ℝ)
  indexBits := 0

/-- Balanced 2-BM encoder-decoder `EdgeDevice` (`4×4 → 2×2 → 4×4`) with Table IV wireless link
parameters (`P_k = 1`, `G_t = 1`, `G_r = 10`, `λ = 0.05`, `d = 50`, `n = 2.4`, `effectiveSNR = 1`),
exact `Table II` `branchFlops` on both BMs (`44` and `128 * m`), positive pooling-index bits across
cut `0`, local delay `1 / 1000`, `localTxDelay = d` at `B = 1`, and `serverWorkload = 128 * m`. -/
noncomputable def unitSNRDevice (d : ℝ) (m : ℕ) (hd : 1 / 500 ≤ d) : EdgeDevice 2 where
  arch :=
    { modules := fun | 0 => unitDownBM d | 1 => unitUpBM m
      workload_nonneg := fun l ↦ by
        fin_cases l <;> simp only [unitDownBM, unitUpBM] <;> positivity
      outputBits_nonneg := fun l ↦ by
        fin_cases l <;> simp only [unitDownBM, unitUpBM]
        · linarith
        · positivity
      indexBits_nonneg := fun l ↦ by
        fin_cases l <;> simp only [unitDownBM, unitUpBM] <;> norm_num }
  pairedUpsample := fun | 0 => some 1 | _ => none
  wireless :=
    { power := 1, gainTx := 1, gainRx := 10, wavelength := 0.05, distance := 50,
      pathLossExp := 2.4, fading := 1, noisePSD := 10 * pathLoss 50 0.05 2.4,
      power_pos := by norm_num, gainTx_pos := by norm_num, gainRx_pos := by norm_num,
      wavelength_pos := by norm_num, distance_pos := by norm_num,
      pathLossExp_nonneg := by norm_num, fading_ne_zero := one_ne_zero,
      noisePSD_pos := mul_pos (by norm_num) (pathLoss_pos (by norm_num) (by norm_num) 2.4) }
  deviceFreq := 44000
  deviceFreq_pos := by norm_num

@[simp, grind =] lemma unitSNRDevice_txDataBits (d : ℝ) (m : ℕ) (hd : 1 / 500 ≤ d) :
    (unitSNRDevice d m hd).txDataBits 0 = d - 1 / 1000 := by
  simp [EdgeDevice.txDataBits_def, SegArchitecture.indexDataBits_def,
    SegArchitecture.indexCrossesCut_def, Fin.sum_univ_two, unitSNRDevice, unitDownBM, unitUpBM]
  ring

lemma unitSNRDevice_txDataBits_pos (d : ℝ) (m : ℕ) (hd : 1 / 500 ≤ d) :
    0 < (unitSNRDevice d m hd).txDataBits 0 := by
  rw [unitSNRDevice_txDataBits]; linarith

lemma unitSNRDevice_serverWorkload (d : ℝ) (m : ℕ) (hd : 1 / 500 ≤ d) :
    serverWorkload (unitSNRDevice d m hd) 0 = 128 * (m : ℝ) := by
  simp [serverWorkload_apply, SegArchitecture.remWorkload_def, unitSNRDevice, unitUpBM,
    Fin.sum_univ_two, show (0 : Fin 2) < 1 by decide]

lemma unitSNRDevice_effectiveSNR (d : ℝ) (m : ℕ) (hd : 1 / 500 ≤ d) :
    effectiveSNR (unitSNRDevice d m hd).wireless = 1 := by
  have hlp : pathLoss 50 0.05 2.4 ≠ 0 := (pathLoss_pos (by norm_num) (by norm_num) 2.4).ne'
  simp only [effectiveSNR_def, unitSNRDevice, norm_one, one_pow]
  field_simp [hlp]

lemma unitSNRDevice_localTxDelay (d : ℝ) (m : ℕ) (hd : 1 / 500 ≤ d) (B : ℝ) :
    localTxDelay (unitSNRDevice d m hd) 0 B = (d - 1 / 1000) / shannonRate 1 B + 1 / 1000 := by
  rw [localTxDelay_apply, unitSNRDevice_txDataBits, WirelessChannel.rate_def,
    unitSNRDevice_effectiveSNR]
  simp only [SegArchitecture.cumWorkload_def, Fin.sum_univ_two, unitSNRDevice, unitDownBM, unitUpBM,
    show (0 : Fin 2) ≤ 0 by decide, show ¬ ((1 : Fin 2) ≤ 0) by decide, ↓reduceIte]
  norm_num

lemma unitSNRDevice_localTxDelay_one (d : ℝ) (m : ℕ) (hd : 1 / 500 ≤ d) :
    localTxDelay (unitSNRDevice d m hd) 0 1 = d := by
  rw [unitSNRDevice_localTxDelay, shannonRate_apply, show (1 + 1 / (1 : ℝ)) = 2 by norm_num,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  ring

/-- Joint verification that `unitSNRDevice d m hd` (`0 < m`) satisfies all standing semantic
segmentation CNN and Table IV wireless properties: balanced downsampling/upsampling stages,
exact `Table II` `branchFlops` and positive workload/output bits on every BM, positive pooling-index
side-channel across cut `0`, and `pathLossExp = 2.4`. -/
theorem unitSNRDevice_standing_assumptions (d : ℝ) {m : ℕ} (hd : 1 / 500 ≤ d) (hm : 0 < m) :
    let dev := unitSNRDevice d m hd
    dev.arch.hasBalancedSampling ∧
      (∀ l : Fin 2, (dev.arch.modules l).workload = ((dev.arch.modules l).branchFlops : ℝ) ∧
        0 < (dev.arch.modules l).workload ∧ 0 < (dev.arch.modules l).outputBits) ∧
      0 < dev.arch.indexDataBits dev.pairedUpsample 0 ∧
      dev.wireless.pathLossExp = 2.4 ∧ effectiveSNR dev.wireless = 1 := by
  intro dev
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨?_, fun l ↦ ?_, ?_, rfl, unitSNRDevice_effectiveSNR d m hd⟩
  · rw [SegArchitecture.hasBalancedSampling_iff]
    have hc1 : (Finset.univ.filter fun l : Fin 2 ↦
        (dev.arch.modules l).kind = LayerKind.downsampling).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨0, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, rfl⟩, fun l hl ↦ ?_⟩⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      fin_cases l <;> simp_all [dev, unitSNRDevice, unitDownBM, unitUpBM]
    have hc2 : (Finset.univ.filter fun l : Fin 2 ↦
        (dev.arch.modules l).kind = LayerKind.upsampling).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨1, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, rfl⟩, fun l hl ↦ ?_⟩⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      fin_cases l <;> simp_all [dev, unitSNRDevice, unitDownBM, unitUpBM]
    exact hc1.trans hc2.symm
  · fin_cases l
    · refine ⟨?_, by simp [dev, unitSNRDevice, unitDownBM],
        by simp only [dev, unitSNRDevice, unitDownBM]; linarith⟩
      simp [dev, unitSNRDevice, unitDownBM, BottleneckModule.branchFlops_def]
    · refine ⟨?_, by simp only [dev, unitSNRDevice, unitUpBM]; positivity,
        by simp only [dev, unitSNRDevice, unitUpBM]; positivity⟩
      simp only [dev, unitSNRDevice, unitUpBM, BottleneckModule.branchFlops_def, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
        PrimitiveLayer.flops_maxUnpool, PrimitiveLayer.flops_transposeConv,
        transposeConvFlops_apply, transposeConvOutSize_apply]
      norm_num; ring
  · simp [dev, SegArchitecture.indexDataBits_def, SegArchitecture.indexCrossesCut_def,
      Fin.sum_univ_two, unitSNRDevice, unitDownBM, unitUpBM]

private def enetDownBM : BottleneckModule where
  kind := .downsampling
  otherBranch := [.maxPool ⟨3, 3, 2048, 1024, 2, 2, 0, 0, 2, 2, 1, 1, 0, 0⟩]
  mainBranch := [.conv ⟨3, 16, 2048, 1024, 2, 2, 0, 0, 2, 2, 1, 1, 0, 0⟩]
  workload := 206045184
  outputBits := 96e6
  indexBits := 2 * 512 * 1024

private def enetRegBM : BottleneckModule where
  kind := .regular
  otherBranch := []
  mainBranch :=
    [.conv ⟨16, 8, 1024, 512, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0⟩,
     .conv ⟨8, 8, 1024, 512, 3, 3, 1, 1, 1, 1, 1, 1, 0, 0⟩,
     .conv ⟨8, 16, 1024, 512, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0⟩]
  workload := 872415232
  outputBits := 48e6
  indexBits := 0

private def enetUpBM : BottleneckModule where
  kind := .upsampling
  otherBranch := [.maxUnpool ⟨16, 20, 1024, 512, 2, 2, 0, 0, 2, 2, 1, 1, 0, 0⟩]
  mainBranch := [.transposeConv ⟨16, 20, 1024, 512, 2, 2, 0, 0, 2, 2, 1, 1, 0, 0⟩]
  workload := 5368709120
  outputBits := 8 * 20 * 1024 * 2048
  indexBits := 0

/-- Concrete 3-BM encoder-regular-decoder `EdgeDevice` on Table IV scales
($1024 \times 2048$ 8-bit RGB input, $C_{\mathrm{out}} = 20$, $f_k = 30\text{ GFLOPS}$, $2$-bit
pooling indices), with every BM workload derived directly from its Table II `branchFlops`. -/
noncomputable def sampleENetDevice : EdgeDevice 3 where
  arch :=
    { modules := fun | 0 => enetDownBM | 1 => enetRegBM | 2 => enetUpBM
      workload_nonneg := fun l ↦ by fin_cases l <;> norm_num [enetDownBM, enetRegBM, enetUpBM]
      outputBits_nonneg := fun l ↦ by fin_cases l <;> norm_num [enetDownBM, enetRegBM, enetUpBM]
      indexBits_nonneg := fun l ↦ by fin_cases l <;> norm_num [enetDownBM, enetRegBM, enetUpBM] }
  pairedUpsample := fun | 0 => some 2 | _ => none
  wireless :=
    { power := 1, gainTx := 1, gainRx := 10, wavelength := 0.05, distance := 50,
      pathLossExp := 2.4, fading := 1, noisePSD := 1e-17, power_pos := by norm_num,
      gainTx_pos := by norm_num, gainRx_pos := by norm_num, wavelength_pos := by norm_num,
      distance_pos := by norm_num, pathLossExp_nonneg := by norm_num,
      fading_ne_zero := one_ne_zero, noisePSD_pos := by norm_num }
  deviceFreq := 30e9
  deviceFreq_pos := by norm_num

@[simp, grind =] lemma sampleENetDevice_deviceFreq : sampleENetDevice.deviceFreq = 30e9 := by rfl

/-- Explicit transmitted-data vector $(D_{k,l} + \tau_{k,l})_{l=0}^2$ of `sampleENetDevice`. -/
lemma sampleENetDevice_txDataBits_eq (l : Fin 3) :
    sampleENetDevice.txDataBits l =
      (![96e6 + 2 * 512 * 1024, 48e6 + 2 * 512 * 1024, 8 * 20 * 1024 * 2048] : Fin 3 → ℝ) l := by
  fin_cases l <;> simp [EdgeDevice.txDataBits_def, SegArchitecture.indexDataBits_def,
    SegArchitecture.indexCrossesCut_def, Fin.sum_univ_three, sampleENetDevice,
    enetDownBM, enetRegBM, enetUpBM]

/-- Explicit cumulative workload vector $(\sum_{j \le l} W_{k,j})_{l=0}^2$ of `sampleENetDevice`. -/
lemma sampleENetDevice_cumWorkload_eq (l : Fin 3) :
    sampleENetDevice.arch.cumWorkload l =
      (![206045184, 206045184 + 872415232, 206045184 + 872415232 + 5368709120] : Fin 3 → ℝ) l := by
  fin_cases l <;> simp [SegArchitecture.cumWorkload_def, Fin.sum_univ_three, sampleENetDevice,
    enetDownBM, enetRegBM, enetUpBM]

/-- Every cut layer of `sampleENetDevice` has strictly positive `txDataBits`. -/
theorem sampleENetDevice_txDataBits_pos (l : Fin 3) : 0 < sampleENetDevice.txDataBits l := by
  rw [sampleENetDevice_txDataBits_eq]; fin_cases l <;> norm_num

theorem sampleENetDevice_remWorkload_one_pos : 0 < serverWorkload sampleENetDevice 1 := by
  rw [serverWorkload_apply, SegArchitecture.remWorkload_def, Fin.sum_univ_three]
  simp only [show ¬ ((1 : Fin 3) < 0) by decide, show ¬ ((1 : Fin 3) < 1) by decide,
    show (1 : Fin 3) < 2 by decide, ↓reduceIte, sampleENetDevice, enetUpBM]
  norm_num

/-- Bounds $60\text{ Mbps} < R_k(20\text{ MHz}) < 80\text{ Mbps}$ on `sampleENetDevice` (`Table IV`
channel at $B_k = 20\text{ MHz}$). -/
theorem sampleENetDevice_rate_bounds :
    60e6 < sampleENetDevice.wireless.rate 20e6 ∧ sampleENetDevice.wireless.rate 20e6 < 80e6 := by
  have hbase_pos : (0 : ℝ) < 4 * Real.pi * 50 / 0.05 := by positivity
  have hbase_eq : 4 * Real.pi * 50 / (0.05 : ℝ) = 4000 * Real.pi := by ring
  have hrpow_lt : (4 * Real.pi * 50 / (0.05 : ℝ)) ^ (2.4 : ℝ) < 50000000000 / 7 := by
    by_contra! hge
    have hp5 := pow_le_pow_left₀ (by norm_num) hge 5
    rw [← Real.rpow_mul_natCast hbase_pos.le, show (2.4 : ℝ) * (5 : ℕ) = (12 : ℕ) by norm_num,
      Real.rpow_natCast] at hp5
    have hlt12 : (4 * Real.pi * 50 / (0.05 : ℝ)) ^ (12 : ℕ) < (12600 : ℝ) ^ (12 : ℕ) :=
      pow_lt_pow_left₀ (by rw [hbase_eq]; linarith [Real.pi_lt_d2]) hbase_pos.le (by decide)
    linarith [show (12600 : ℝ) ^ (12 : ℕ) < (50000000000 / 7 : ℝ) ^ (5 : ℕ) by norm_num]
  have hrpow_gt : (5000000000 : ℝ) < (4 * Real.pi * 50 / (0.05 : ℝ)) ^ (2.4 : ℝ) := by
    by_contra! hle
    have hp5 := pow_le_pow_left₀ (by positivity) hle 5
    rw [← Real.rpow_mul_natCast hbase_pos.le, show (2.4 : ℝ) * (5 : ℕ) = (12 : ℕ) by norm_num,
      Real.rpow_natCast] at hp5
    have hgt12 : (12000 : ℝ) ^ (12 : ℕ) < (4 * Real.pi * 50 / (0.05 : ℝ)) ^ (12 : ℕ) :=
      pow_lt_pow_left₀ (by rw [hbase_eq]; linarith [Real.pi_gt_three]) (by norm_num) (by decide)
    linarith [show (5000000000 : ℝ) ^ (5 : ℕ) < (12000 : ℝ) ^ (12 : ℕ) by norm_num]
  have hlp_gt : (7 / 50000000000 : ℝ) < pathLoss 50 0.05 2.4 := by
    rw [pathLoss_def, Real.rpow_neg hbase_pos.le,
      show (7 / 50000000000 : ℝ) = (50000000000 / 7 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hbase_pos _) hrpow_lt
  have hlp_lt : pathLoss 50 0.05 2.4 < (5000000000 : ℝ)⁻¹ := by
    rw [pathLoss_def, Real.rpow_neg hbase_pos.le]; exact inv_strictAnti₀ (by norm_num) hrpow_gt
  have hγ_eq : effectiveSNR sampleENetDevice.wireless = 1e18 * pathLoss 50 0.05 2.4 := by
    simp [effectiveSNR_def, sampleENetDevice]; ring
  rw [WirelessChannel.rate_def, shannonRate_apply]
  have hlog_gt : (3 : ℝ) < Real.logb 2 (1 + effectiveSNR sampleENetDevice.wireless / 20e6) := by
    have hlog3 : Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) = 3 := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    rw [← hlog3]; exact Real.logb_lt_logb (by norm_num) (by positivity) (by rw [hγ_eq]; linarith)
  have hlog_lt : Real.logb 2 (1 + effectiveSNR sampleENetDevice.wireless / 20e6) < 4 := by
    have hlog4 : Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) = 4 := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    rw [← hlog4]
    exact Real.logb_lt_logb (by norm_num) (by rw [hγ_eq]; linarith) (by rw [hγ_eq]; linarith)
  exact ⟨by linarith, by linarith⟩

/-- Joint verification that `sampleENetDevice` has balanced downsampling/upsampling, exact
Table II `branchFlops` matching `workload` on every BM, positive index transmission across cut `0`,
zero index transmission at cut `2`, and positive inference delay. -/
theorem sampleENetDevice_balanced_and_positive :
    sampleENetDevice.arch.hasBalancedSampling ∧
      (∀ l : Fin 3, (sampleENetDevice.arch.modules l).workload =
        ((sampleENetDevice.arch.modules l).branchFlops : ℝ)) ∧
      sampleENetDevice.arch.indexDataBits sampleENetDevice.pairedUpsample 0 = 2 * 512 * 1024 ∧
      sampleENetDevice.arch.indexDataBits sampleENetDevice.pairedUpsample 2 = 0 ∧
      0 < inferenceDelay sampleENetDevice 1 20e6 30e9 := by
  refine ⟨?_, fun l ↦ ?_, ?_,
    SegArchitecture.indexDataBits_last 2 sampleENetDevice.arch sampleENetDevice.pairedUpsample, ?_⟩
  · rw [SegArchitecture.hasBalancedSampling_iff]
    have hc1 : (Finset.univ.filter fun l : Fin 3 ↦
        (sampleENetDevice.arch.modules l).kind = LayerKind.downsampling).card = 1 := by decide
    have hc2 : (Finset.univ.filter fun l : Fin 3 ↦
        (sampleENetDevice.arch.modules l).kind = LayerKind.upsampling).card = 1 := by decide
    exact hc1.trans hc2.symm
  · fin_cases l <;>
      simp [sampleENetDevice, enetDownBM, enetRegBM, enetUpBM, BottleneckModule.branchFlops_def]
  · simp [SegArchitecture.indexDataBits_def, SegArchitecture.indexCrossesCut_def,
      sampleENetDevice, enetDownBM, enetRegBM, enetUpBM, Fin.sum_univ_three]
  · rw [inferenceDelay_eq_localTxDelay_add]
    linarith [localTxDelay_nonneg sampleENetDevice 1 (B := 20e6) (by norm_num),
      div_pos sampleENetDevice_remWorkload_one_pos (by norm_num : (0 : ℝ) < 30e9)]

end ENetDevices

end Papers.arxiv_2412_14272
