module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liza Babaoglu, Shuangyi Chen, Ashish
   Khisti, "Multi-Bitwidth Quantization for LLMs Using Additive Codebooks", arXiv:2606.12876
   (v2), https://arxiv.org/abs/2606.12876v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Single-Letter Discrete Rate-Distortion Preliminaries

Single-letter discrete test channels, mutual information, rate-distortion function $R(D)$, and
distortion-rate function $D(R)$ from *Multi-Bitwidth Quantization for LLMs Using Additive
Codebooks* (`arXiv:2606.12876v2`) under standard Lean axioms.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2606_12876

/-! ### 3. Single-Letter Discrete Rate-Distortion and Distortion-Rate Functions -/

section DiscreteRateDistortion

variable {W W_hat : Type*}

/-- A discrete test channel from finite source alphabet `W` to reconstruction alphabet `W_hat`. -/
abbrev DiscreteTestChannel (W W_hat : Type*) : Type _ := W → PMF W_hat

/-- Output PMF induced by source `p : PMF W` and test channel `Q : DiscreteTestChannel W W_hat`. -/
@[expose]
noncomputable def channelOutputPMF (p : PMF W) (Q : DiscreteTestChannel W W_hat) : PMF W_hat :=
  p.bind Q

/-- Definitional unfolding of `channelOutputPMF`. -/
lemma channelOutputPMF_def (p : PMF W) (Q : DiscreteTestChannel W W_hat) :
    channelOutputPMF p Q = p.bind Q := rfl

variable [Fintype W] [Fintype W_hat]

/-- Discrete Shannon entropy in nats $H(q) = \sum_x -q(x) \log q(x)$ on a finite alphabet. -/
@[expose]
noncomputable def discreteEntropy {α : Type*} [Fintype α] (q : PMF α) : ℝ :=
  ∑ x : α, -(q x).toReal * Real.log (q x).toReal

/-- Shannon entropy of a point mass `PMF.pure a` is zero. -/
@[simp]
lemma discreteEntropy_pure {α : Type*} [Fintype α] (a : α) :
    discreteEntropy (PMF.pure a) = 0 := by
  classical
  simp only [discreteEntropy, PMF.pure_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases h : x = a <;> simp [h]

/-- Mutual information in bits $I(\mathsf{W}; \widehat{\mathsf{W}}) =
(H(\widehat{\mathsf{W}}) - \sum_w p(w) H(\widehat{\mathsf{W}} \mid \mathsf{W} = w)) / \log 2$
for a discrete source `p : PMF W` and test channel `Q : DiscreteTestChannel W W_hat`. -/
@[expose]
noncomputable def channelMutualInfo (p : PMF W) (Q : DiscreteTestChannel W W_hat) : ℝ :=
  (discreteEntropy (channelOutputPMF p Q) -
    ∑ w : W, (p w).toReal * discreteEntropy (Q w)) / Real.log 2

/-- Definitional unfolding of `channelMutualInfo`. -/
lemma channelMutualInfo_def (p : PMF W) (Q : DiscreteTestChannel W W_hat) :
    channelMutualInfo p Q =
      (discreteEntropy (channelOutputPMF p Q) -
        ∑ w : W, (p w).toReal * discreteEntropy (Q w)) / Real.log 2 := rfl

private lemma pmf_sum_toReal {α : Type*} [Fintype α] (q : PMF α) :
    ∑ x : α, (q x).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun x _ ↦ q.apply_ne_top x,
    show ∑ x : α, q x = ∑' x : α, q x from (tsum_fintype _).symm, q.tsum_coe, ENNReal.toReal_one]

/-- Nonnegativity of discrete channel mutual information $I(p, Q) \ge 0$ by Gibbs' inequality. -/
theorem channelMutualInfo_nonneg (p : PMF W) (Q : DiscreteTestChannel W W_hat) :
    0 ≤ channelMutualInfo p Q := by
  rw [channelMutualInfo_def]
  refine div_nonneg (sub_nonneg.mpr ?_) (Real.log_nonneg one_le_two)
  let q := channelOutputPMF p Q
  have hout : ∀ y : W_hat, (q y).toReal = ∑ w : W, (p w).toReal * (Q w y).toReal := fun y ↦ by
    rw [show q = p.bind Q from rfl, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun w _ ↦ ENNReal.mul_ne_top (p.apply_ne_top w) ((Q w).apply_ne_top y)]
    exact Finset.sum_congr rfl fun w _ ↦ ENNReal.toReal_mul
  have hdiff : ∑ w : W, (p w).toReal * discreteEntropy (Q w) - discreteEntropy q =
      ∑ w : W, ∑ y : W_hat, (p w).toReal * (Q w y).toReal *
        (Real.log (q y).toReal - Real.log (Q w y).toReal) := by
    have h1 : discreteEntropy q = ∑ w : W, ∑ y : W_hat,
        -((p w).toReal * (Q w y).toReal * Real.log (q y).toReal) := by
      simp only [discreteEntropy, hout, ← Finset.sum_neg_distrib, Finset.sum_mul, neg_mul]
      exact Finset.sum_comm
    rw [h1]
    simp only [discreteEntropy, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  suffices hle : ∑ w : W, (p w).toReal * discreteEntropy (Q w) - discreteEntropy q ≤ 0 by linarith
  rw [hdiff]
  have hterm : ∀ w : W, ∀ y : W_hat,
      (p w).toReal * (Q w y).toReal * (Real.log (q y).toReal - Real.log (Q w y).toReal) ≤
        (p w).toReal * ((q y).toReal - (Q w y).toReal) := fun w y ↦ by
    have hp0 : 0 ≤ (p w).toReal := ENNReal.toReal_nonneg
    have hQ0 : 0 ≤ (Q w y).toReal := ENNReal.toReal_nonneg
    have hq0 : 0 ≤ (q y).toReal := ENNReal.toReal_nonneg
    rcases hp0.eq_or_lt with hpz | hppos
    · rw [← hpz]; simp
    rcases hQ0.eq_or_lt with hQz | hQpos
    · rw [← hQz]; simp [mul_nonneg hp0 hq0]
    have hqpos : 0 < (q y).toReal := by
      rw [hout y]
      refine lt_of_lt_of_le (mul_pos hppos hQpos) ?_
      exact Finset.single_le_sum (f := fun w' ↦ (p w').toReal * (Q w' y).toReal)
        (fun w' _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ w)
    have hlog : Real.log (q y).toReal - Real.log (Q w y).toReal ≤
        (q y).toReal / (Q w y).toReal - 1 := by
      rw [← Real.log_div hqpos.ne' hQpos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hqpos hQpos)
    have hmul := mul_le_mul_of_nonneg_left hlog (mul_pos hppos hQpos).le
    have hQne : (Q w y).toReal ≠ 0 := hQpos.ne'
    calc (p w).toReal * (Q w y).toReal * (Real.log (q y).toReal - Real.log (Q w y).toReal)
        ≤ (p w).toReal * (Q w y).toReal * ((q y).toReal / (Q w y).toReal - 1) := hmul
      _ = (p w).toReal * ((q y).toReal - (Q w y).toReal) := by field_simp
  calc ∑ w : W, ∑ y : W_hat, (p w).toReal * (Q w y).toReal *
          (Real.log (q y).toReal - Real.log (Q w y).toReal)
      ≤ ∑ w : W, ∑ y : W_hat, (p w).toReal * ((q y).toReal - (Q w y).toReal) :=
        Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun y _ ↦ hterm w y
    _ = ∑ w : W, (p w).toReal * (∑ y : W_hat, (q y).toReal - ∑ y : W_hat, (Q w y).toReal) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    _ = 0 := by simp [pmf_sum_toReal]

/-- Expected distortion $\mathbb{E}[d(\mathsf{W}, \widehat{\mathsf{W}})] =
\sum_{w, \widehat{w}} p(w) Q(\widehat{w} \mid w) d(w, \widehat{w})$ of a discrete source `p : PMF W`
across a test channel `Q : DiscreteTestChannel W W_hat` under distortion measure
`d : W → W_hat → ℝ`. -/
@[expose]
noncomputable def expectedChannelDistortion (p : PMF W) (d : W → W_hat → ℝ)
    (Q : DiscreteTestChannel W W_hat) : ℝ :=
  ∑ w : W, ∑ w_hat : W_hat, (p w).toReal * (Q w w_hat).toReal * d w w_hat
/-- Definitional unfolding of `expectedChannelDistortion`. -/
lemma expectedChannelDistortion_def (p : PMF W) (d : W → W_hat → ℝ)
    (Q : DiscreteTestChannel W W_hat) : expectedChannelDistortion p d Q =
      ∑ w : W, ∑ w_hat : W_hat, (p w).toReal * (Q w w_hat).toReal * d w w_hat := rfl
/-- If the distortion measure `d` is pointwise nonnegative, then the expected distortion is
nonnegative for every source `p` and test channel `Q`. -/
theorem expectedChannelDistortion_nonneg (p : PMF W) {d : W → W_hat → ℝ}
    (hd : ∀ w w_hat, 0 ≤ d w w_hat) (Q : DiscreteTestChannel W W_hat) :
    0 ≤ expectedChannelDistortion p d Q :=
  Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun w_hat _ ↦
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hd w w_hat)
/-- Single-letter rate-distortion function
$R(D) = \inf \{I(p, Q) \mid \mathbb{E}_{p, Q}[d(\mathsf{W}, \widehat{\mathsf{W}})] \le D\}$
at distortion threshold `D : ℝ`. -/
@[expose]
noncomputable def singleLetterRateDistortion (p : PMF W) (d : W → W_hat → ℝ) (D : ℝ) : ℝ :=
  sInf (channelMutualInfo p ''
    {Q : DiscreteTestChannel W W_hat | expectedChannelDistortion p d Q ≤ D})
/-- Definitional unfolding of `singleLetterRateDistortion`. -/
lemma singleLetterRateDistortion_def (p : PMF W) (d : W → W_hat → ℝ) (D : ℝ) :
    singleLetterRateDistortion p d D = sInf (channelMutualInfo p ''
      {Q : DiscreteTestChannel W W_hat | expectedChannelDistortion p d Q ≤ D}) := rfl
/-- Single-letter distortion-rate function
$D(R) = \inf \{\mathbb{E}_{p, Q}[d(\mathsf{W}, \widehat{\mathsf{W}})] \mid I(p, Q) \le R\}$
at rate budget `R : ℝ`. -/
@[expose]
noncomputable def singleLetterDistortionRate (p : PMF W) (d : W → W_hat → ℝ) (R : ℝ) : ℝ :=
  sInf (expectedChannelDistortion p d ''
    {Q : DiscreteTestChannel W W_hat | channelMutualInfo p Q ≤ R})
/-- Definitional unfolding of `singleLetterDistortionRate`. -/
lemma singleLetterDistortionRate_def (p : PMF W) (d : W → W_hat → ℝ) (R : ℝ) :
    singleLetterDistortionRate p d R = sInf (expectedChannelDistortion p d ''
      {Q : DiscreteTestChannel W W_hat | channelMutualInfo p Q ≤ R}) := rfl
/-- The single-letter rate-distortion function $R(D)$ is always nonnegative. -/
theorem singleLetterRateDistortion_nonneg (p : PMF W) (d : W → W_hat → ℝ) (D : ℝ) :
    0 ≤ singleLetterRateDistortion p d D := by
  rw [singleLetterRateDistortion_def]
  exact Real.sInf_nonneg (by rintro _ ⟨Q, _, rfl⟩; exact channelMutualInfo_nonneg p Q)
/-- If the distortion measure `d` is pointwise nonnegative, then the single-letter distortion-rate
function $D(R)$ is nonnegative. -/
theorem singleLetterDistortionRate_nonneg (p : PMF W) {d : W → W_hat → ℝ}
    (hd : ∀ w w_hat, 0 ≤ d w w_hat) (R : ℝ) : 0 ≤ singleLetterDistortionRate p d R := by
  rw [singleLetterDistortionRate_def]
  exact Real.sInf_nonneg (by rintro _ ⟨Q, _, rfl⟩; exact expectedChannelDistortion_nonneg p hd Q)
/-- Any test channel `Q` achieving expected distortion at most `D` provides an upper bound
`singleLetterRateDistortion p d D ≤ channelMutualInfo p Q`. -/
theorem singleLetterRateDistortion_le_of_expectedChannelDistortion_le
    (p : PMF W) (d : W → W_hat → ℝ) {D : ℝ} {Q : DiscreteTestChannel W W_hat}
    (hQ : expectedChannelDistortion p d Q ≤ D) :
    singleLetterRateDistortion p d D ≤ channelMutualInfo p Q :=
  csInf_le ⟨0, by rintro _ ⟨Q', _, rfl⟩; exact channelMutualInfo_nonneg p Q'⟩ ⟨Q, hQ, rfl⟩
/-- Under a pointwise nonnegative distortion measure `d`, any test channel `Q` with mutual
information at most `R` provides an upper bound
`singleLetterDistortionRate p d R ≤ expectedChannelDistortion p d Q`. -/
theorem singleLetterDistortionRate_le_of_channelMutualInfo_le
    (p : PMF W) {d : W → W_hat → ℝ} (hd : ∀ w w_hat, 0 ≤ d w w_hat) {R : ℝ}
    {Q : DiscreteTestChannel W W_hat} (hQ : channelMutualInfo p Q ≤ R) :
    singleLetterDistortionRate p d R ≤ expectedChannelDistortion p d Q :=
  csInf_le ⟨0, by rintro _ ⟨Q', _, rfl⟩; exact expectedChannelDistortion_nonneg p hd Q'⟩
    ⟨Q, hQ, rfl⟩
/-- The single-letter rate-distortion function is antitone on feasible distortion levels: if the
feasible set at `D₁` is nonempty and `D₁ ≤ D₂`, then $R(D₂) \le R(D₁)$. -/
theorem singleLetterRateDistortion_antitone (p : PMF W) (d : W → W_hat → ℝ) {D₁ D₂ : ℝ}
    (hne : ∃ Q : DiscreteTestChannel W W_hat, expectedChannelDistortion p d Q ≤ D₁) (hD : D₁ ≤ D₂) :
    singleLetterRateDistortion p d D₂ ≤ singleLetterRateDistortion p d D₁ := by
  rcases hne with ⟨Q₀, hQ₀⟩
  refine csInf_le_csInf ⟨0, by rintro _ ⟨Q, _, rfl⟩; exact channelMutualInfo_nonneg p Q⟩
    ⟨channelMutualInfo p Q₀, ⟨Q₀, hQ₀, rfl⟩⟩ ?_
  rintro _ ⟨Q, hQ, rfl⟩; exact ⟨Q, hQ.trans hD, rfl⟩
/-- Under a pointwise nonnegative distortion measure `d`, the single-letter distortion-rate function
is antitone on feasible rate budgets: if the feasible set at `R₁` is nonempty and `R₁ ≤ R₂`, then
$D(R₂) \le D(R₁)$. -/
theorem singleLetterDistortionRate_antitone (p : PMF W) {d : W → W_hat → ℝ}
    (hd : ∀ w w_hat, 0 ≤ d w w_hat) {R₁ R₂ : ℝ}
    (hne : ∃ Q : DiscreteTestChannel W W_hat, channelMutualInfo p Q ≤ R₁) (hR : R₁ ≤ R₂) :
    singleLetterDistortionRate p d R₂ ≤ singleLetterDistortionRate p d R₁ := by
  rcases hne with ⟨Q₀, hQ₀⟩
  refine csInf_le_csInf ⟨0, by rintro _ ⟨Q, _, rfl⟩; exact expectedChannelDistortion_nonneg p hd Q⟩
    ⟨expectedChannelDistortion p d Q₀, ⟨Q₀, hQ₀, rfl⟩⟩ ?_
  rintro _ ⟨Q, hQ, rfl⟩; exact ⟨Q, hQ.trans hR, rfl⟩

/-- Deterministic constant test channel sending every input $w \in \mathcal{W}$ to the point mass at
$w_0 \in \widehat{\mathcal{W}}$. -/
@[expose]
def constChannel (w₀ : W_hat) : DiscreteTestChannel W W_hat := fun _ ↦ PMF.pure w₀
omit [Fintype W] [Fintype W_hat] in
/-- Definitional unfolding of `constChannel`. -/
lemma constChannel_def (w₀ : W_hat) : constChannel (W := W) w₀ = fun _ ↦ PMF.pure w₀ := rfl
omit [Fintype W] [Fintype W_hat] in
/-- Evaluating `constChannel w₀` at any source symbol `w` yields `PMF.pure w₀`. -/
@[simp, grind =]
theorem constChannel_apply (w₀ : W_hat) (w : W) : constChannel w₀ w = PMF.pure w₀ := rfl
omit [Fintype W] [Fintype W_hat] in
/-- The output distribution of `constChannel w₀` under any source `p` is `PMF.pure w₀`. -/
@[simp, grind =]
theorem channelOutputPMF_constChannel (p : PMF W) (w₀ : W_hat) :
    channelOutputPMF p (constChannel w₀) = PMF.pure w₀ := by
  rw [channelOutputPMF_def, constChannel_def, PMF.bind_const]
/-- A constant test channel carries zero mutual information for every input distribution `p`. -/
@[simp, grind =]
theorem channelMutualInfo_constChannel (p : PMF W) (w₀ : W_hat) :
    channelMutualInfo p (constChannel w₀) = 0 := by
  simp [channelMutualInfo_def, constChannel_apply, discreteEntropy_pure]

/-- Expected distortion of `constChannel w₀` equals $\sum_w p(w) d(w, w_0)$. -/
theorem expectedChannelDistortion_constChannel (p : PMF W) (d : W → W_hat → ℝ) (w₀ : W_hat) :
    expectedChannelDistortion p d (constChannel w₀) =
      ∑ w : W, (p w).toReal * d w w₀ := by
  classical
  rw [expectedChannelDistortion_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_eq_single w₀]
  · simp [constChannel_apply, PMF.pure_apply]
  · intro w_hat _ hne; simp [constChannel_apply, PMF.pure_apply, hne]
  · intro hw₀; exact False.elim (hw₀ (Finset.mem_univ w₀))

/-- For any nonnegative rate budget $R \ge 0$ and nonnegative distortion measure `d`, the
distortion-rate function $D(R)$ is bounded above by the distortion of any constant reconstruction
$w_0 \in \widehat{\mathcal{W}}$. -/
theorem singleLetterDistortionRate_le_expectedChannelDistortion_constChannel
    (p : PMF W) {d : W → W_hat → ℝ} (hd : ∀ w w_hat, 0 ≤ d w w_hat) {R : ℝ} (hR : 0 ≤ R)
    (w₀ : W_hat) :
    singleLetterDistortionRate p d R ≤ ∑ w : W, (p w).toReal * d w w₀ := by
  rw [← expectedChannelDistortion_constChannel p d w₀]
  refine singleLetterDistortionRate_le_of_channelMutualInfo_le p hd ?_
  rwa [channelMutualInfo_constChannel]

end DiscreteRateDistortion

end Papers.arxiv_2606_12876
