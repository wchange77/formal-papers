module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Wanchun Liu, Dusit Niyato,
   Daniel Quevedo, Branka Vucetic, Yonghui Li, "Wireless Human-Machine Collaboration in Industry
   5.0", arXiv:2410.14153 (v1), https://arxiv.org/abs/2410.14153. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14153.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Hypoexponential.Basic

/-!
# HARQ Schemes, Rayleigh Fading SNR Laws, and SH Delay Distribution

Wireless channel models, HARQ decoding error monotonicity, gamma/Erlang combined-SNR law for
Chase-Combining HARQ, and sensor-human (SH) retransmission delay PMF from Section III-A.2 and
Section III-C (`Human_Machine_Collaboration.tex`, `arXiv:2410.14153v1`).

## Main declarations

* `freeSpacePathLoss`, `rayleighSnr`, `hasLaw_const_mul_expMeasure`, `hasLaw_rayleighSnr`:
  free-space path loss and Rayleigh SNR exponential scaling (Section III-C, lines 523--524).
* `hasLaw_sum_rayleighSnr_gammaMeasure`, `hasPDF_sum_rayleighSnr`,
  `pdf_sum_rayleighSnr_eq_erlang`: CC-HARQ combined SNR gamma law and Erlang density
  (`\label{PDFforSumRayleigh}`, eq. 12, lines 306--310).
* `fblBlockErrorRate_strictAntiOn_snr`, `tiHarqErrorProb_antitone`,
  `ccHarqErrorProb_antitone`: FBL, TI-HARQ, and CC-HARQ error monotonicity
  (`\label{EqBLERinSHchannel}`, eq. 11).
* `shDelayProb`, `hasSum_shDelayProb_eq_one`, `shDelayPMF`, `shDelayProb_tail_eq`,
  `shDelayProb_tail_mono`, `shDelayProb_errorFree`: SH delay PMF (`\label{eq:S-Hdelay}`, lines
  316--329), normalization, tail survival, stochastic dominance, and error-free limit.

## Source correspondence

* `Human_Machine_Collaboration.tex` (`arXiv:2410.14153v1`), Section III-A.2 and Section
  III-C (free-space path loss and Rayleigh fading SNR, lines 523--524).

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2410_14153

open MeasureTheory ProbabilityTheory Filter Topology BigOperators

/-! ### Section III-C: Free-Space Path Loss and Rayleigh Fading SNR -/

section RayleighFadingChannel

/-- Free-space path loss gain $\bar{h} = A (3 \times 10^8 / (4 \pi f_c d))^{d_e}$. -/
noncomputable def freeSpacePathLoss (A fc d de : ℝ) : ℝ :=
  A * (3e8 / (4 * Real.pi * fc * d)) ^ de

lemma freeSpacePathLoss_def (A fc d de : ℝ) :
    freeSpacePathLoss A fc d de = A * (3e8 / (4 * Real.pi * fc * d)) ^ de := by rfl

/-- `freeSpacePathLoss` is strictly positive for positive `A`, `fc`, and `d`. -/
theorem freeSpacePathLoss_pos {A fc d : ℝ} (de : ℝ)
    (hA : 0 < A) (hfc : 0 < fc) (hd : 0 < d) : 0 < freeSpacePathLoss A fc d de := by
  rw [freeSpacePathLoss_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc : (0 : ℝ) < 3e8 := by norm_num
  positivity

/-- Instantaneous received SNR $\gamma = \bar{h} h P_{\mathrm{tx}} / \sigma^2$. -/
noncomputable def rayleighSnr (hBar h Ptx sigmaSq : ℝ) : ℝ :=
  hBar * h * Ptx / sigmaSq

lemma rayleighSnr_def (hBar h Ptx sigmaSq : ℝ) :
    rayleighSnr hBar h Ptx sigmaSq = hBar * h * Ptx / sigmaSq := by rfl

/-- Express `rayleighSnr` as the average SNR factor `hBar * Ptx / sigmaSq` times `h`. -/
lemma rayleighSnr_eq_mul (hBar h Ptx sigmaSq : ℝ) :
    rayleighSnr hBar h Ptx sigmaSq = (hBar * Ptx / sigmaSq) * h := by
  rw [rayleighSnr_def]; ring

/-- `rayleighSnr` is strictly positive when all channel and power parameters are positive. -/
theorem rayleighSnr_pos {hBar h Ptx sigmaSq : ℝ}
    (hhBar : 0 < hBar) (hh : 0 < h) (hPtx : 0 < Ptx) (hσ : 0 < sigmaSq) :
    0 < rayleighSnr hBar h Ptx sigmaSq := by
  rw [rayleighSnr_def]; positivity

/-- Scaling an `Exp(1)` random variable by `γBar > 0` yields `expMeasure γBar⁻¹`. -/
theorem hasLaw_const_mul_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {γBar : ℝ} (hγ : 0 < γBar) (hX : HasLaw X (expMeasure 1) P) :
    HasLaw (fun ω ↦ γBar * X ω) (expMeasure γBar⁻¹) P :=
  HasLaw.fun_comp ⟨(measurable_const_mul γBar).aemeasurable,
    by rw [TauCeti.Probability.expMeasure_map_const_mul hγ, one_div]⟩ hX

/-- Under $h \sim \mathrm{Exp}(1)$, `rayleighSnr` has law
`expMeasure (hBar * Ptx / sigmaSq)⁻¹`. -/
theorem hasLaw_rayleighSnr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → ℝ} {hBar Ptx sigmaSq : ℝ} (hhBar : 0 < hBar) (hPtx : 0 < Ptx) (hσ : 0 < sigmaSq)
    (hh : HasLaw h (expMeasure 1) P) :
    HasLaw (fun ω ↦ rayleighSnr hBar (h ω) Ptx sigmaSq)
      (expMeasure (hBar * Ptx / sigmaSq)⁻¹) P := by
  simpa only [rayleighSnr_eq_mul] using
    hasLaw_const_mul_expMeasure (div_pos (mul_pos hhBar hPtx) hσ) hh

end RayleighFadingChannel

/-! ### Section III-A.2: CC-HARQ Combined SNR Gamma Law and Erlang PDF -/

section CcHarqGammaSum

/-- Equation (12), law characterization: the sum of `r ≥ 1`
independent `Exp(1)` fading gains scaled by `γBar > 0` follows `gammaMeasure (r : ℝ) γBar⁻¹`. -/
theorem hasLaw_sum_rayleighSnr_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℕ} (hr : 1 ≤ r) {γBar : ℝ} (hγ : 0 < γBar) {h : Fin r → Ω → ℝ}
    (hindep : iIndepFun h P) (hh : ∀ i : Fin r, HasLaw (h i) (expMeasure 1) P) :
    HasLaw (fun ω ↦ ∑ i : Fin r, γBar * h i ω) (gammaMeasure (r : ℝ) γBar⁻¹) P := by
  have hindep_s := hindep.comp (fun _ ↦ (γBar * ·)) (fun _ ↦ measurable_const_mul γBar)
  have hhypo := hindep_s.hasLaw_sum_hypoexponentialMeasure
    fun i ↦ hasLaw_const_mul_expMeasure hγ (hh i)
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  rwa [TauCeti.Probability.hypoexponentialMeasure_const (inv_pos.mpr hγ), Fintype.card_fin] at
    hhypo

/-- Channel-parameterized version of `hasLaw_sum_rayleighSnr_gammaMeasure`. -/
theorem hasLaw_sum_rayleighSnr_channel_gammaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {r : ℕ} (hr : 1 ≤ r) {hBar Ptx sigmaSq : ℝ}
    (hhBar : 0 < hBar) (hPtx : 0 < Ptx) (hσ : 0 < sigmaSq)
    {h : Fin r → Ω → ℝ} (hindep : iIndepFun h P)
    (hh : ∀ i : Fin r, HasLaw (h i) (expMeasure 1) P) :
    HasLaw (fun ω ↦ ∑ i : Fin r, rayleighSnr hBar (h i ω) Ptx sigmaSq)
      (gammaMeasure (r : ℝ) (hBar * Ptx / sigmaSq)⁻¹) P := by
  simpa only [rayleighSnr_eq_mul] using
    hasLaw_sum_rayleighSnr_gammaMeasure hr (div_pos (mul_pos hhBar hPtx) hσ) hindep hh

/-- The $r$-attempt CC-HARQ combined SNR has a Lebesgue PDF. -/
theorem hasPDF_sum_rayleighSnr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℕ} (hr : 1 ≤ r) {γBar : ℝ} (hγ : 0 < γBar) {h : Fin r → Ω → ℝ}
    (hindep : iIndepFun h P) (hh : ∀ i : Fin r, HasLaw (h i) (expMeasure 1) P) :
    HasPDF (fun ω ↦ ∑ i : Fin r, γBar * h i ω) P :=
  TauCeti.Probability.hasPDF_of_hasLaw_gammaMeasure
    (hasLaw_sum_rayleighSnr_gammaMeasure hr hγ hindep hh)

/-- Equation (12): the Lebesgue PDF of the $r$-attempt CC-HARQ
combined SNR equals the Erlang density
$\hat{\gamma} \mapsto \frac{1}{\bar{\gamma}^r (r - 1)!} \hat{\gamma}^{r-1}
e^{-\hat{\gamma}/\bar{\gamma}}$ for $\hat{\gamma} \ge 0$ a.e. wrt `volume`. -/
theorem pdf_sum_rayleighSnr_eq_erlang {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℕ} (hr : 1 ≤ r) {γBar : ℝ} (hγ : 0 < γBar) {h : Fin r → Ω → ℝ}
    (hindep : iIndepFun h P) (hh : ∀ i : Fin r, HasLaw (h i) (expMeasure 1) P) :
    pdf (fun ω ↦ ∑ i : Fin r, γBar * h i ω) P =ᵐ[volume] fun x ↦
      ENNReal.ofReal (if 0 ≤ x then
        (1 / γBar ^ r) * x ^ (r - 1) * Real.exp (-(x / γBar)) / (r - 1).factorial else 0) := by
  refine (TauCeti.Probability.pdf_eq_gammaPDF_of_hasLaw_gammaMeasure
    (hasLaw_sum_rayleighSnr_gammaMeasure hr hγ hindep hh)).trans (.of_forall fun x ↦ ?_)
  dsimp only
  by_cases hx : 0 ≤ x
  · rw [gammaPDF, TauCeti.Probability.gammaPDFReal_nat_eq hr hx, ite_eq_left hx,
      inv_pow, one_div, inv_mul_eq_div]
    congr 1; ring
  · rw [gammaPDF_of_neg (not_le.mp hx), ite_eq_right hx, ENNReal.ofReal_zero]

end CcHarqGammaSum

/-! ### Section III-A.2: Monotonicity of FBL Block Error Rate and HARQ Schemes -/

section HarqMonotonicity

/-- For `0 < lp` and `0 ≤ b`, `fblBlockErrorRate lp b` is strictly decreasing on `(0, ∞)`. -/
theorem fblBlockErrorRate_strictAntiOn_snr {lp b : ℝ} (hlp : 0 < lp) (hb : 0 ≤ b) :
    StrictAntiOn (fblBlockErrorRate lp b) (Set.Ioi 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  rw [fblBlockErrorRate_eq_fblDecodingError hlp hγ₁,
    fblBlockErrorRate_eq_fblDecodingError hlp hγ₂]
  exact PaperLib.InformationTheory.strictAntiOn_fblDecodingError_const_snr
    Nat.one_pos hlp (div_nonneg hb hlp.le) hγ₁ hγ₂ hlt

/-- For `0 < lp` and `0 ≤ b`, `fblBlockErrorRate lp b` is antitone on `(0, ∞)`. -/
theorem fblBlockErrorRate_antiOn_snr {lp b : ℝ} (hlp : 0 < lp) (hb : 0 ≤ b) :
    AntitoneOn (fblBlockErrorRate lp b) (Set.Ioi 0) :=
  (fblBlockErrorRate_strictAntiOn_snr hlp hb).antitoneOn

/-- `tiHarqErrorProb` is strictly positive for any SNR vector. -/
theorem tiHarqErrorProb_pos (lp b : ℝ) {r : ℕ} (γ : Fin r → ℝ) :
    0 < tiHarqErrorProb lp b γ := by
  rw [tiHarqErrorProb_def]
  exact Finset.prod_pos fun i _ ↦ (fblBlockErrorRate_mem_Ioo lp b (γ i)).1

/-- `tiHarqErrorProb` is at most `1` for any SNR vector. -/
theorem tiHarqErrorProb_le_one (lp b : ℝ) {r : ℕ} (γ : Fin r → ℝ) :
    tiHarqErrorProb lp b γ ≤ 1 := by
  rw [tiHarqErrorProb_def]
  exact Finset.prod_le_one₀ (fun i _ ↦ (fblBlockErrorRate_mem_Ioo lp b (γ i)).1.le)
    fun i _ ↦ (fblBlockErrorRate_mem_Ioo lp b (γ i)).2.le

/-- `tiHarqErrorProb` is strictly less than `1` whenever `1 ≤ r`. -/
theorem tiHarqErrorProb_lt_one (lp b : ℝ) {r : ℕ} (hr : 1 ≤ r) (γ : Fin r → ℝ) :
    tiHarqErrorProb lp b γ < 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [tiHarqErrorProb_def, Fin.prod_univ_castSucc]
  exact (mul_lt_of_lt_one_right
    (Finset.prod_pos fun i _ ↦ (fblBlockErrorRate_mem_Ioo lp b (γ (Fin.castSucc i))).1)
    (fblBlockErrorRate_mem_Ioo lp b (γ (Fin.last k))).2).trans_le
    (Finset.prod_le_one₀
      (fun i _ ↦ (fblBlockErrorRate_mem_Ioo lp b (γ (Fin.castSucc i))).1.le)
      fun i _ ↦ (fblBlockErrorRate_mem_Ioo lp b (γ (Fin.castSucc i))).2.le)

/-- Appending one more TI-HARQ attempt strictly decreases the decoding error probability. -/
theorem tiHarqErrorProb_succ_lt (lp b : ℝ) (γ : ℕ → ℝ) (r : ℕ) :
    tiHarqErrorProb lp b (fun i : Fin (r + 1) ↦ γ i) <
      tiHarqErrorProb lp b (fun i : Fin r ↦ γ i) := by
  rw [tiHarqErrorProb_def, tiHarqErrorProb_def, Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  exact mul_lt_of_lt_one_right
    (Finset.prod_pos fun i _ ↦ (fblBlockErrorRate_mem_Ioo lp b (γ i)).1)
    (fblBlockErrorRate_mem_Ioo lp b (γ r)).2

/-- TI-HARQ decoding error probability is strictly decreasing in `r : ℕ`. -/
theorem tiHarqErrorProb_strictAnti (lp b : ℝ) (γ : ℕ → ℝ) :
    StrictAnti (fun r : ℕ ↦ tiHarqErrorProb lp b (fun i : Fin r ↦ γ i)) :=
  strictAnti_nat_of_succ_lt (tiHarqErrorProb_succ_lt lp b γ)

/-- TI-HARQ decoding error probability is nonincreasing in `r : ℕ`. -/
theorem tiHarqErrorProb_antitone (lp b : ℝ) (γ : ℕ → ℝ) :
    Antitone (fun r : ℕ ↦ tiHarqErrorProb lp b (fun i : Fin r ↦ γ i)) :=
  (tiHarqErrorProb_strictAnti lp b γ).antitone

/-- With zero transmission attempts (`r = 0`), `tiHarqErrorProb` equals `1`. -/
theorem tiHarqErrorProb_zero (lp b : ℝ) (γ : Fin 0 → ℝ) :
    tiHarqErrorProb lp b γ = 1 := by
  simp [tiHarqErrorProb_def]

/-- `ccHarqErrorProb` always lies strictly in `(0, 1)`. -/
theorem ccHarqErrorProb_mem_Ioo (lp b : ℝ) {r : ℕ} (γ : Fin r → ℝ) :
    ccHarqErrorProb lp b γ ∈ Set.Ioo 0 1 := by
  rw [ccHarqErrorProb_def]; exact fblBlockErrorRate_mem_Ioo lp b (∑ i : Fin r, γ i)

/-- Adding another CC-HARQ attempt strictly decreases decoding error for `1 ≤ r`. -/
theorem ccHarqErrorProb_succ_lt {lp b : ℝ} (hlp : 0 < lp) (hb : 0 ≤ b)
    {γ : ℕ → ℝ} (hγ : ∀ i, 0 < γ i) {r : ℕ} (hr : 1 ≤ r) :
    ccHarqErrorProb lp b (fun i : Fin (r + 1) ↦ γ i) <
      ccHarqErrorProb lp b (fun i : Fin r ↦ γ i) := by
  rw [ccHarqErrorProb_def, ccHarqErrorProb_def]
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  have hsum_pos : 0 < ∑ i : Fin r, γ i :=
    Finset.sum_pos (fun i _ ↦ hγ i) Finset.univ_nonempty
  have hsum_lt : ∑ i : Fin r, γ i < ∑ i : Fin (r + 1), γ i := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    exact lt_add_of_pos_right _ (hγ r)
  exact fblBlockErrorRate_strictAntiOn_snr hlp hb hsum_pos (hsum_pos.trans hsum_lt) hsum_lt

/-- For `0 < lp`, `0 ≤ b`, and positive SNRs, CC-HARQ error probability is strictly decreasing on
`1 ≤ r`. -/
theorem ccHarqErrorProb_strictAntiOn {lp b : ℝ} (hlp : 0 < lp) (hb : 0 ≤ b)
    {γ : ℕ → ℝ} (hγ : ∀ i, 0 < γ i) :
    StrictAntiOn (fun r : ℕ ↦ ccHarqErrorProb lp b (fun i : Fin r ↦ γ i)) (Set.Ici 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  clear hr₂
  induction r₂, hlt using Nat.le_induction with
  | base => exact ccHarqErrorProb_succ_lt hlp hb hγ hr₁
  | succ r₂ hle ih => exact (ccHarqErrorProb_succ_lt hlp hb hγ (by omega)).trans ih

/-- For `0 < lp`, `0 ≤ b`, and positive SNRs, CC-HARQ error probability is nonincreasing on
`1 ≤ r`. -/
theorem ccHarqErrorProb_antitone {lp b : ℝ} (hlp : 0 < lp) (hb : 0 ≤ b)
    {γ : ℕ → ℝ} (hγ : ∀ i, 0 < γ i) :
    AntitoneOn (fun r : ℕ ↦ ccHarqErrorProb lp b (fun i : Fin r ↦ γ i)) (Set.Ici 1) :=
  (ccHarqErrorProb_strictAntiOn hlp hb hγ).antitoneOn

/-- `irHarqErrorProb` always lies strictly in `(0, 1)`. -/
theorem irHarqErrorProb_mem_Ioo (lp b : ℝ) {r : ℕ} (γ : Fin r → ℝ) :
    irHarqErrorProb lp b γ ∈ Set.Ioo 0 1 := by
  rw [irHarqErrorProb_def]
  exact ⟨ProbabilityTheory.gaussianQ_pos _, ProbabilityTheory.gaussianQ_lt_one _⟩

end HarqMonotonicity

/-! ### Section III-A.2: SH HARQ Retransmission Delay Distribution -/

section ShDelayDistribution

/-- Equation (13): probability $w_k = \mathbb{P}[\tau_{SH}(t') = k]$ of
SH HARQ success on step `k`, given cycle limit `N` and `r`-attempt error rates `Θ r`. -/
def shDelayProb (N : ℕ) (Θ : ℕ → ℝ) (k : ℕ) : ℝ :=
  if N = 0 ∨ k = 0 then 0
  else
    let q := (k - 1) / N
    let r := (k - 1) % N + 1
    if r = 1 then (Θ N) ^ q * (1 - Θ 1)
    else (Θ N) ^ q * (Θ (r - 1) - Θ r)

lemma shDelayProb_def (N : ℕ) (Θ : ℕ → ℝ) (k : ℕ) :
    shDelayProb N Θ k =
      if N = 0 ∨ k = 0 then 0
      else
        let q := (k - 1) / N
        let r := (k - 1) % N + 1
        if r = 1 then (Θ N) ^ q * (1 - Θ 1)
        else (Θ N) ^ q * (Θ (r - 1) - Θ r) := by rfl

@[simp, grind =]
lemma shDelayProb_zero (N : ℕ) (Θ : ℕ → ℝ) : shDelayProb N Θ 0 = 0 := by
  rw [shDelayProb_def, ite_eq_left (Or.inr rfl)]

@[simp, grind =]
lemma shDelayProb_zero_max (Θ : ℕ → ℝ) (k : ℕ) : shDelayProb 0 Θ k = 0 := by
  rw [shDelayProb_def, ite_eq_left (Or.inl rfl)]

private lemma nat_div_mod_decomp {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    ((k - 1) / N) * N + ((k - 1) % N + 1) = k ∧
      1 ≤ (k - 1) % N + 1 ∧ (k - 1) % N + 1 ≤ N := by
  have hdiv : N * ((k - 1) / N) + (k - 1) % N = k - 1 := Nat.div_add_mod (k - 1) N
  rw [Nat.mul_comm] at hdiv
  exact ⟨by omega, Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_of_lt (Nat.mod_lt _ hN)⟩

/-- First branch of eq. (13): at `k = q * N + 1`, $w_{qN + 1} = \Theta(N)^q (1 - \Theta(1))$. -/
lemma shDelayProb_eq_first {N : ℕ} (hN : 1 ≤ N) (Θ : ℕ → ℝ) (q : ℕ) :
    shDelayProb N Θ (q * N + 1) = (Θ N) ^ q * (1 - Θ 1) := by
  rw [shDelayProb_def, ite_eq_right (by omega)]
  dsimp only
  rw [Nat.add_sub_cancel, Nat.mul_div_left q hN, Nat.mul_mod_left q N, zero_add, ite_eq_left rfl]

/-- Second branch of eq. (13): for `q * N + 2 ≤ k ≤ (q + 1) * N`,
$w_k = \Theta(N)^q (\Theta(k - qN - 1) - \Theta(k - qN))$. -/
lemma shDelayProb_eq_step (Θ : ℕ → ℝ) {N q k : ℕ}
    (hk_lo : q * N + 2 ≤ k) (hk_hi : k ≤ (q + 1) * N) :
    shDelayProb N Θ k = (Θ N) ^ q * (Θ (k - q * N - 1) - Θ (k - q * N)) := by
  have hN : 1 ≤ N := by nlinarith
  have hlt : k - q * N - 1 < N := by rw [Nat.add_mul, Nat.one_mul] at hk_hi; omega
  have hkm : k - 1 = (k - q * N - 1) + N * q := by
    have : N * q = q * N := Nat.mul_comm N q; omega
  rw [shDelayProb_def, ite_eq_right (by omega)]
  dsimp only
  rw [hkm, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hlt, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, ite_eq_right (by omega)]
  rw [show k - q * N - 1 + 1 = k - q * N by omega]

/-- Unified block evaluation for `k = q * N + r` with `1 ≤ r ≤ N`. -/
lemma shDelayProb_eq_block (Θ : ℕ → ℝ) {N q r : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N) :
    shDelayProb N Θ (q * N + r) =
      if r = 1 then (Θ N) ^ q * (1 - Θ 1) else (Θ N) ^ q * (Θ (r - 1) - Θ r) := by
  split_ifs with hr
  · subst hr; exact shDelayProb_eq_first (hr1.trans hrN) Θ q
  · rw [shDelayProb_eq_step Θ (q := q) (by omega) (by nlinarith), Nat.add_sub_cancel_left]

/-- Every entry `shDelayProb N Θ k` is nonnegative under `1 ≤ N`, `0 ≤ Θ N`, `Θ 1 ≤ 1`, and
stepwise monotonicity on `{1, ..., N}`. -/
theorem shDelayProb_nonneg {N : ℕ} {Θ : ℕ → ℝ} (hN : 1 ≤ N) (hΘN : 0 ≤ Θ N) (hΘ1 : Θ 1 ≤ 1)
    (hanti : ∀ r, 1 ≤ r → r < N → Θ (r + 1) ≤ Θ r) (k : ℕ) :
    0 ≤ shDelayProb N Θ k := by
  rw [shDelayProb_def]
  split_ifs with h0
  · exact le_rfl
  · dsimp only
    split_ifs with hr1
    · exact mul_nonneg (pow_nonneg hΘN _) (sub_nonneg.mpr hΘ1)
    · have hlt : (k - 1) % N < N := Nat.mod_lt _ hN
      rw [Nat.add_sub_cancel]
      exact mul_nonneg (pow_nonneg hΘN _) (sub_nonneg.mpr (hanti _ (by omega) hlt))

/-- Variant of `shDelayProb_nonneg` assuming `AntitoneOn Θ (Set.Icc 1 N)`. -/
theorem shDelayProb_nonneg_of_antitoneOn {N : ℕ} {Θ : ℕ → ℝ} (hN : 1 ≤ N)
    (hΘN : 0 ≤ Θ N) (hΘ1 : Θ 1 ≤ 1) (hanti : AntitoneOn Θ (Set.Icc 1 N)) (k : ℕ) :
    0 ≤ shDelayProb N Θ k :=
  shDelayProb_nonneg hN hΘN hΘ1 (fun r hr1 hrN ↦
    hanti ⟨hr1, hrN.le⟩ ⟨by omega, hrN⟩ (Nat.le_succ r)) k

/-- Telescoping partial block sum over `1 ≤ s ≤ r` inside block `q`. -/
theorem shDelayProb_partial_block_sum {N : ℕ} (Θ : ℕ → ℝ) (q : ℕ) {r : ℕ}
    (hr1 : 1 ≤ r) (hrN : r ≤ N) :
    ∑ s ∈ Finset.Icc 1 r, shDelayProb N Θ (q * N + s) = (Θ N) ^ q * (1 - Θ r) := by
  induction r, hr1 using Nat.le_induction with
  | base => simp [shDelayProb_eq_first hrN]
  | succ r hr1' ih =>
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext s; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      ih (Nat.le_of_succ_le hrN), shDelayProb_eq_block Θ (by omega) hrN,
      ite_eq_right (by omega), Nat.add_sub_cancel]
    ring

/-- Complete block telescoping sum: `N` terms of block `q` sum to `(Θ N) ^ q * (1 - Θ N)`. -/
theorem shDelayProb_block_sum {N : ℕ} (hN : 1 ≤ N) (Θ : ℕ → ℝ) (q : ℕ) :
    ∑ r ∈ Finset.Icc 1 N, shDelayProb N Θ (q * N + r) = (Θ N) ^ q * (1 - Θ N) :=
  shDelayProb_partial_block_sum Θ q hN le_rfl

private lemma sum_Ico_block_eq (N q r : ℕ) (Θ : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico (q * N + 1) (q * N + r + 1), shDelayProb N Θ k =
      ∑ s ∈ Finset.Icc 1 r, shDelayProb N Θ (q * N + s) := by
  refine Finset.sum_bij (fun k _ ↦ k - q * N) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_Icc]; omega
  · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
  · intro s hs; simp only [Finset.mem_Icc] at hs
    exact ⟨q * N + s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel_left _ _⟩
  · intro k hk; simp only [Finset.mem_Ico] at hk; congr 1; omega

/-- Sum of `shDelayProb N Θ` over the first `Q` complete blocks (`k < Q * N + 1`). -/
theorem shDelayProb_sum_range_block {N : ℕ} (hN : 1 ≤ N) (Θ : ℕ → ℝ) (Q : ℕ) :
    ∑ k ∈ Finset.range (Q * N + 1), shDelayProb N Θ k = 1 - (Θ N) ^ Q := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    have hle : Q * N + 1 ≤ (Q + 1) * N + 1 := by nlinarith
    rw [← Finset.sum_range_add_sum_Ico (shDelayProb N Θ) hle, ih,
      show (Q + 1) * N + 1 = Q * N + N + 1 by ring, sum_Ico_block_eq N Q N Θ,
      shDelayProb_block_sum hN Θ Q]
    ring

/-- The SH HARQ retransmission delay probabilities sum to `1` under `1 ≤ N`, `0 ≤ Θ N < 1`,
`Θ 1 ≤ 1`, and `AntitoneOn Θ (Set.Icc 1 N)`. -/
theorem hasSum_shDelayProb_eq_one {N : ℕ} {Θ : ℕ → ℝ} (hN : 1 ≤ N)
    (hΘN0 : 0 ≤ Θ N) (hΘN1 : Θ N < 1) (hΘ1 : Θ 1 ≤ 1)
    (hanti : AntitoneOn Θ (Set.Icc 1 N)) : HasSum (shDelayProb N Θ) 1 := by
  have hnonneg := shDelayProb_nonneg_of_antitoneOn hN hΘN0 hΘ1 hanti
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  set S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, shDelayProb N Θ k
  have hS_mono : Monotone S := fun m n hmn ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun k _ _ ↦ hnonneg k
  have hS_le : ∀ n, S n ≤ 1 := fun n ↦ by
    have hdiv := Nat.div_add_mod n N
    have hmod := Nat.mod_lt n hN
    calc
      S n ≤ S ((n / N + 1) * N + 1) := hS_mono (by nlinarith)
      _ = 1 - (Θ N) ^ (n / N + 1) := shDelayProb_sum_range_block hN Θ (n / N + 1)
      _ ≤ 1 := sub_le_self _ (pow_nonneg hΘN0 _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Q, hQ⟩ := (Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hΘN0 hΘN1)) ε hε
  refine ⟨Q * N + 1, fun n hn ↦ ?_⟩
  have hQ_lt : (Θ N) ^ Q < ε := by simpa [Real.dist_eq, abs_of_nonneg hΘN0] using hQ Q le_rfl
  have hSn_ge : 1 - (Θ N) ^ Q ≤ S n :=
    (shDelayProb_sum_range_block hN Θ Q).symm.trans_le (hS_mono hn)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith [hS_le n]⟩

/-- Summability of `shDelayProb N Θ` under the standing SH HARQ assumptions. -/
theorem shDelayProb_summable {N : ℕ} {Θ : ℕ → ℝ} (hN : 1 ≤ N)
    (hΘN0 : 0 ≤ Θ N) (hΘN1 : Θ N < 1) (hΘ1 : Θ 1 ≤ 1)
    (hanti : AntitoneOn Θ (Set.Icc 1 N)) : Summable (shDelayProb N Θ) :=
  (hasSum_shDelayProb_eq_one hN hΘN0 hΘN1 hΘ1 hanti).summable

/-- Total probability mass $\sum_{k=0}^\infty w_k = 1$. -/
theorem tsum_shDelayProb_eq_one {N : ℕ} {Θ : ℕ → ℝ} (hN : 1 ≤ N)
    (hΘN0 : 0 ≤ Θ N) (hΘN1 : Θ N < 1) (hΘ1 : Θ 1 ≤ 1)
    (hanti : AntitoneOn Θ (Set.Icc 1 N)) : ∑' k, shDelayProb N Θ k = 1 :=
  (hasSum_shDelayProb_eq_one hN hΘN0 hΘN1 hΘ1 hanti).tsum_eq

/-- Every delay probability `shDelayProb N Θ k` lies in `[0, 1]`. -/
theorem shDelayProb_mem_Icc {N : ℕ} {Θ : ℕ → ℝ} (hN : 1 ≤ N)
    (hΘN0 : 0 ≤ Θ N) (hΘN1 : Θ N < 1) (hΘ1 : Θ 1 ≤ 1)
    (hanti : AntitoneOn Θ (Set.Icc 1 N)) (k : ℕ) :
    shDelayProb N Θ k ∈ Set.Icc 0 1 := by
  have hnonneg := shDelayProb_nonneg_of_antitoneOn hN hΘN0 hΘ1 hanti
  exact ⟨hnonneg k, ((shDelayProb_summable hN hΘN0 hΘN1 hΘ1 hanti).le_tsum k
    fun m _ ↦ hnonneg m).trans_eq (tsum_shDelayProb_eq_one hN hΘN0 hΘN1 hΘ1 hanti)⟩

/-- The `PMF ℕ` representing the SH HARQ retransmission delay distribution `shDelayProb N Θ`. -/
noncomputable def shDelayPMF {N : ℕ} {Θ : ℕ → ℝ} (hN : 1 ≤ N)
    (hΘN0 : 0 ≤ Θ N) (hΘN1 : Θ N < 1) (hΘ1 : Θ 1 ≤ 1)
    (hanti : AntitoneOn Θ (Set.Icc 1 N)) : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (shDelayProb N Θ k), by
    refine CompleteLattice.summable.hasSum_iff_tendsto_nat.mpr ?_
    have ht : Tendsto (fun n ↦ ENNReal.ofReal (∑ k ∈ Finset.range n, shDelayProb N Θ k))
        atTop (nhds 1) := by
      simpa only [Function.comp_def, ENNReal.ofReal_one] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (hasSum_shDelayProb_eq_one hN hΘN0 hΘN1 hΘ1 hanti).tendsto_sum_nat
    exact ht.congr fun n ↦ ENNReal.ofReal_sum_of_nonneg
      fun k _ ↦ shDelayProb_nonneg_of_antitoneOn hN hΘN0 hΘ1 hanti k⟩

lemma shDelayPMF_def {N : ℕ} {Θ : ℕ → ℝ} (hN : 1 ≤ N)
    (hΘN0 : 0 ≤ Θ N) (hΘN1 : Θ N < 1) (hΘ1 : Θ 1 ≤ 1)
    (hanti : AntitoneOn Θ (Set.Icc 1 N)) :
    (shDelayPMF hN hΘN0 hΘN1 hΘ1 hanti : ℕ → ENNReal) =
      fun k ↦ ENNReal.ofReal (shDelayProb N Θ k) := by rfl

@[simp, grind =]
lemma shDelayPMF_apply {N : ℕ} {Θ : ℕ → ℝ} (hN : 1 ≤ N)
    (hΘN0 : 0 ≤ Θ N) (hΘN1 : Θ N < 1) (hΘ1 : Θ 1 ≤ 1)
    (hanti : AntitoneOn Θ (Set.Icc 1 N)) (k : ℕ) :
    shDelayPMF hN hΘN0 hΘN1 hΘ1 hanti k = ENNReal.ofReal (shDelayProb N Θ k) := by rfl

/-- Prefix sum of `shDelayProb N Θ` up to `k = q * N + r` (`1 ≤ r ≤ N`) is `1 - (Θ N)^q * Θ r`. -/
theorem shDelayProb_sum_range_succ_eq {N : ℕ} (Θ : ℕ → ℝ) (q : ℕ) {r : ℕ}
    (hr1 : 1 ≤ r) (hrN : r ≤ N) :
    ∑ m ∈ Finset.range (q * N + r + 1), shDelayProb N Θ m = 1 - (Θ N) ^ q * Θ r := by
  rw [← Finset.sum_range_add_sum_Ico (shDelayProb N Θ) (by omega : q * N + 1 ≤ q * N + r + 1),
    shDelayProb_sum_range_block (hr1.trans hrN) Θ q, sum_Ico_block_eq N q r Θ,
    shDelayProb_partial_block_sum Θ q hr1 hrN]
  ring

/-- Survival probability of SH HARQ delay: for `k = q * N + r` (`1 ≤ r ≤ N`),
$\mathbb{P}[\tau_{SH} > k] = \sum_{j=0}^\infty w_{k + 1 + j} = \Theta(N)^q \Theta(r)$. -/
theorem shDelayProb_tail_eq {N : ℕ} {Θ : ℕ → ℝ} (hN : 1 ≤ N)
    (hΘN0 : 0 ≤ Θ N) (hΘN1 : Θ N < 1) (hΘ1 : Θ 1 ≤ 1)
    (hanti : AntitoneOn Θ (Set.Icc 1 N)) (q : ℕ) {r : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N) :
    ∑' j, shDelayProb N Θ (q * N + r + 1 + j) = (Θ N) ^ q * Θ r := by
  have hsplit := (shDelayProb_summable hN hΘN0 hΘN1 hΘ1 hanti).sum_add_tsum_nat_add
    (q * N + r + 1)
  have htot := tsum_shDelayProb_eq_one hN hΘN0 hΘN1 hΘ1 hanti
  have hpref := shDelayProb_sum_range_succ_eq Θ q hr1 hrN
  have hshift : (∑' j, shDelayProb N Θ (j + (q * N + r + 1))) =
      ∑' j, shDelayProb N Θ (q * N + r + 1 + j) := tsum_congr fun j ↦ by rw [Nat.add_comm]
  linarith

/-- Stochastic dominance for SH HARQ delay: if `Θ' r ≤ Θ r` for `1 ≤ r ≤ N`, then for every
`k : ℕ`, the tail survival probability under `Θ'` is at most that under `Θ`. -/
theorem shDelayProb_tail_mono {N : ℕ} {Θ' Θ : ℕ → ℝ} (hN : 1 ≤ N)
    (hΘ'N : 0 ≤ Θ' N) (hΘN1 : Θ N < 1) (hΘ1 : Θ 1 ≤ 1)
    (hanti' : AntitoneOn Θ' (Set.Icc 1 N)) (hanti : AntitoneOn Θ (Set.Icc 1 N))
    (hmono : ∀ r ∈ Set.Icc 1 N, Θ' r ≤ Θ r) (k : ℕ) :
    ∑' j, shDelayProb N Θ' (k + 1 + j) ≤ ∑' j, shDelayProb N Θ (k + 1 + j) := by
  have hN_mem : N ∈ Set.Icc 1 N := ⟨hN, le_rfl⟩
  have hΘN0 : 0 ≤ Θ N := hΘ'N.trans (hmono N hN_mem)
  have hΘ'N1 : Θ' N < 1 := (hmono N hN_mem).trans_lt hΘN1
  have hΘ'1 : Θ' 1 ≤ 1 := (hmono 1 ⟨le_rfl, hN⟩).trans hΘ1
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have htail1 : ∀ (Ψ : ℕ → ℝ), 0 ≤ Ψ N → Ψ N < 1 → Ψ 1 ≤ 1 → AntitoneOn Ψ (Set.Icc 1 N) →
        ∑' j, shDelayProb N Ψ (0 + 1 + j) = 1 := fun Ψ h0 h1 hle ha ↦ by
      have ht := (shDelayProb_summable hN h0 h1 hle ha).sum_add_tsum_nat_add 1
      have htot := tsum_shDelayProb_eq_one hN h0 h1 hle ha
      have hs : (∑' j, shDelayProb N Ψ (0 + 1 + j)) = ∑' j, shDelayProb N Ψ (j + 1) :=
        tsum_congr fun j ↦ by rw [Nat.zero_add, Nat.add_comm]
      simp only [Finset.range_one, Finset.sum_singleton, shDelayProb_zero, zero_add] at ht
      linarith
    rw [htail1 Θ' hΘ'N hΘ'N1 hΘ'1 hanti', htail1 Θ hΘN0 hΘN1 hΘ1 hanti]
  · obtain ⟨hdecomp, hr1, hrN⟩ := nat_div_mod_decomp hN hk
    set q := (k - 1) / N; set r := (k - 1) % N + 1
    rw [← hdecomp, shDelayProb_tail_eq hN hΘ'N hΘ'N1 hΘ'1 hanti' q hr1 hrN,
      shDelayProb_tail_eq hN hΘN0 hΘN1 hΘ1 hanti q hr1 hrN]
    exact mul_le_mul (pow_le_pow_left₀ hΘ'N (hmono N hN_mem) q) (hmono r ⟨hr1, hrN⟩)
      (hΘ'N.trans (hanti' ⟨hr1, hrN⟩ hN_mem hrN)) (pow_nonneg hΘN0 q)

/-- Error-free specialization when `Θ` vanishes on `Set.Icc 1 N`: `shDelayProb N Θ` is the unit
point mass at `1`. -/
theorem shDelayProb_errorFree_of_eq_zero {N : ℕ} {Θ : ℕ → ℝ} (hN : 1 ≤ N)
    (hΘ : ∀ r ∈ Set.Icc 1 N, Θ r = 0) :
    shDelayProb N Θ 1 = 1 ∧ ∀ k, k ≠ 1 → shDelayProb N Θ k = 0 := by
  have h1 : Θ 1 = 0 := hΘ 1 ⟨le_rfl, hN⟩
  have hN0 : Θ N = 0 := hΘ N ⟨hN, le_rfl⟩
  refine ⟨by simpa [h1, hN0] using shDelayProb_eq_first hN Θ 0, fun k hk1 ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact shDelayProb_zero N Θ
  · obtain ⟨hdecomp, hr1, hrN⟩ := nat_div_mod_decomp hN hk0
    set q := (k - 1) / N; set r := (k - 1) % N + 1
    rw [← hdecomp, shDelayProb_eq_block Θ hr1 hrN]
    split_ifs with hr
    · rw [hN0, h1, zero_pow fun hq ↦ hk1 (by rw [← hdecomp, hq, hr, zero_mul, zero_add]),
        zero_mul]
    · rw [hΘ r ⟨hr1, hrN⟩, hΘ (r - 1) ⟨by omega, by omega⟩, sub_zero, mul_zero]

/-- Error-free specialization of eq. (13): under `1 ≤ N`, `Θ 1 = 0`, `Θ N = 0`, and
`AntitoneOn Θ (Set.Icc 1 N)`, `shDelayProb N Θ` is the unit point mass at `1`. -/
theorem shDelayProb_errorFree {N : ℕ} {Θ : ℕ → ℝ} (hN : 1 ≤ N)
    (hΘ1 : Θ 1 = 0) (hΘN : Θ N = 0) (hanti : AntitoneOn Θ (Set.Icc 1 N)) :
    shDelayProb N Θ 1 = 1 ∧ ∀ k, k ≠ 1 → shDelayProb N Θ k = 0 :=
  shDelayProb_errorFree_of_eq_zero hN fun _ hr ↦
    le_antisymm (hΘ1 ▸ hanti ⟨le_rfl, hN⟩ hr hr.1) (hΘN ▸ hanti hr ⟨hN, le_rfl⟩ hr.2)

end ShDelayDistribution

end Papers.arxiv_2410_14153
