module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shizhe He, Avanika Narayan, Ishan S. Khare,
   Scott W. Linderman, Christopher Ré, Dan Biderman, "An Information Theoretic Perspective on
   Agentic System Design", arXiv:2512.21720 (v1), https://arxiv.org/abs/2512.21720v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21720.MonteCarloEstimator
public import Papers.arxiv_2512_21720.EstimatorBias
public import Papers.arxiv_2512_21720.RateDistortion
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# An Information Theoretic Perspective on Agentic System Design (`arXiv:2512.21720v1`)

Root module for the Lean 4 formalization of the mathematical definitions, theorems, and proofs in
Shizhe He, Avanika Narayan, Ishan S. Khare, Scott W. Linderman, Christopher Ré, and Dan Biderman,
*"An Information Theoretic Perspective on Agentic System Design"* (`arXiv:2512.21720v1`).

All declarations across this formalization live inside `namespace Papers.arxiv_2512_21720` and
rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
external megatheorems or unproved hypotheses. Empirical benchmark sweeps, prompt templates, and
fitted regression plots in Sections 3–4 and Appendices C–E are documented as empirical boundaries
in `Papers/arxiv_2512_21720/README.md`.

## Module overview

- `Papers.arxiv_2512_21720.MonteCarloEstimator`: two-stage compressor–predictor Markov cascade
  $X \to Z \to Y$ and data processing inequalities, leave-one-in Monte Carlo mutual information
  estimator $\hat{I}(X; Z)$ (with query conditioning and zero-clipping), samplewise $\log N$ upper
  bound across arbitrary alphabets, log-sum-exp shift decompositions, equality characterization,
  supremum tightness over strictly positive channels, and the binary symmetric channel
  counterexample to off-diagonal dominance (`sections/preliminaries.tex` lines 37–86;
  `sections/appendix.tex` lines 85–124).
- `Papers.arxiv_2512_21720.EstimatorBias`: empirical marginal distribution, population
  expectation ($M$-invariant across summary draws), conditional KL representation, exact InfoNCE
  KL bias identity, finite-$N$ unbiasedness characterization ($I(X; Z) = 0$), $(|Z| - 1)/N$ bias
  bound, $N \to \infty$ consistency, and the `Bool` counterexample to finite-$N$ unbiasedness
  (`sections/preliminaries.tex` lines 74–78; `sections/introduction.tex` line 18).
- `Papers.arxiv_2512_21720.RateDistortion`: bit efficiency $R = I / L$ and query-conditioned bit
  efficiency $I(X; Z \mid Q) / L$, classification distortion $D = 1 - \mathrm{ACC}$ bridged to
  Shannon Hamming rate-distortion, semantic cosine distortion on real inner product spaces,
  Gaussian rate-distortion two-sided inversion and 1D differential-entropy grounding, and offset
  exponential distortion decay to an irreducible floor $D_0$ (`sections/preliminaries.tex` lines
  99–106; `sections/appendix.tex` lines 126–150, 961–966).

## Main synthesis declarations

- `Papers.arxiv_2512_21720.compressor_predictor_bottleneck_and_mc_rate`: end-to-end inequality
  chain linking downstream predictor classification distortion $1 - \mathrm{ACC}(p, W_1 \circ W_2)$
  to end-to-end bit efficiency, compressor bit efficiency $R_{\mathrm{bit}}(p, W_1, L)$, and the
  Monte Carlo bit-efficiency lower bound $\mathbb{E}[\hat{I}_N(p, W_1)] / ((\ln 2) L)$ together
  with its $N \to \infty$ convergence.
- `Papers.arxiv_2512_21720.exists_nontrivial_compressor_predictor_pipeline`: concrete
  non-degenerate noisy cascade on `Bool` simultaneously inhabiting interior downstream distortion
  $0 < 1 - \mathrm{ACC}(p, W_1 \circ W_2) < 1$, strictly positive compressor bit efficiency,
  strict finite-$N$ downward bias $\mathbb{E}[\hat{I}_3(p, W_1)] < I_{\mathrm{nat}}(p, W_1)$, and
  strict upper bound $I_{\mathrm{nat}}(p, W_1) < \log 3$.

## Source correspondence

- `sections/preliminaries.tex` (`\label{sec:info-theoretic-setup}`, lines 37–106) and
  `sections/appendix.tex` (`\label{sec:mutual-information-bounds}`, lines 85–150): unified
  end-to-end compressor–predictor
  bottleneck chain `compressor_predictor_bottleneck_and_mc_rate`.

## Formalization Notes

See `README.md#formalization-notes` for formalization notes and compiling genuine-carrier
counterexamples covering `sections/preliminaries.tex` (line 80) and `sections/introduction.tex`
(line 18) in `arXiv:2512.21720v1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_21720

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

/-- **End-to-End Compressor–Predictor Information Bottleneck and Monte Carlo Rate Chain**:
for any discrete target/context prior `p : PMF Y`, compressor `W₁ : DiscreteChannel Y Z`,
predictor `W₂ : DiscreteChannel Z Y`, positive token length `0 < L`, and context sample size
`0 < N`:
1. Downstream Hamming rate-distortion at $D = 1 - \mathrm{ACC}(p, W_1 \circ W_2)$ is upper-bounded
   by end-to-end bit efficiency, which is upper-bounded by the compressor's bit efficiency
   $R_{\mathrm{bit}}(p, W_1, L)$.
2. The normalized population Monte Carlo rate $\mathbb{E}[\hat{I}_N(p, W_1)] / ((\ln 2) L)$ lies in
   $[0, \min(R_{\mathrm{bit}}(p, W_1, L), (\log_2 N) / L)]$ and converges to
   $R_{\mathrm{bit}}(p, W_1, L)$ as $N \to \infty$. -/
theorem compressor_predictor_bottleneck_and_mc_rate {Y Z : Type*} [Fintype Y] [DecidableEq Y]
    [Fintype Z] (p : PMF Y) (W₁ : DiscreteChannel Y Z) (W₂ : DiscreteChannel Z Y) {L : ℝ}
    (hL : 0 < L) {N : ℕ} (hN : 0 < N) :
    let W_tot := compDiscreteChannel W₁ W₂
    let mcRate := fun n : ℕ ↦ expectedPMFMCEstimator n p W₁ / (Real.log 2 * L)
    rateDistortion p (hammingDistortion Y) (accuracyDistortion (channelAccuracy p W_tot)) /
        (Real.log 2 * L) ≤ channelBitEfficiency p W_tot L ∧
      channelBitEfficiency p W_tot L ≤ channelBitEfficiency p W₁ L ∧
      0 ≤ mcRate N ∧
      mcRate N ≤ channelBitEfficiency p W₁ L ∧
      mcRate N ≤ Real.logb 2 N / L ∧
      Filter.Tendsto mcRate Filter.atTop (nhds (channelBitEfficiency p W₁ L)) := by
  dsimp only
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdenom : 0 < Real.log 2 * L := mul_pos hlog2 hL
  have hconv : ∀ x : ℝ, x / (Real.log 2 * L) = (x / Real.log 2) / L := fun x ↦ by
    rw [div_div]
  refine ⟨rateDistortion_hamming_div_le_channelBitEfficiency p (compDiscreteChannel W₁ W₂) hL,
    by rw [channelBitEfficiency_apply, channelBitEfficiency_apply]
       exact informationRate_mono_left hL (channelMutualInfo_compDiscreteChannel_le p W₁ W₂),
    div_nonneg (expectedPMFMCEstimator_nonneg N p W₁) hdenom.le, ?_, ?_, ?_⟩
  · rw [channelBitEfficiency_apply, informationRate_apply]
    have hle := div_le_div_of_nonneg_right
      (expectedPMFMCEstimator_le_channelMutualInfoNat hN p W₁) hdenom.le
    rwa [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo,
      mul_div_mul_left _ _ hlog2.ne'] at hle
  · have hle := div_le_div_of_nonneg_right (expectedPMFMCEstimator_le_log hN p W₁) hdenom.le
    rwa [hconv (Real.log N), ← Real.logb] at hle
  · rw [channelBitEfficiency_apply, informationRate_apply]
    have htend := (tendsto_expectedPMFMCEstimator_atTop p W₁).div_const (Real.log 2 * L)
    have hlim : channelMutualInfoNat p W₁ / (Real.log 2 * L) = channelMutualInfo p W₁ / L := by
      rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo, mul_div_mul_left _ _ hlog2.ne']
    rwa [hlim] at htend

/-- Concrete non-degenerate noisy compressor–predictor cascade on `Bool` (`W₁ = BSC(1/4)`,
`W₂ = BSC(1/4)`, uniform prior `p`, `N = 3`, `L = 2`) jointly inhabiting interior downstream
distortion $0 < 1 - \mathrm{ACC}(p, W_1 \circ W_2) < 1$, strictly positive compressor bit
efficiency, strict finite-$N$ downward bias
$\mathbb{E}[\hat{I}_3(p, W_1)] < I_{\mathrm{nat}}(p, W_1)$,
and strict upper bound $I_{\mathrm{nat}}(p, W_1) < \log 3$. -/
theorem exists_nontrivial_compressor_predictor_pipeline :
    ∃ (p : PMF Bool) (W₁ W₂ : DiscreteChannel Bool Bool),
      0 < accuracyDistortion (channelAccuracy p (compDiscreteChannel W₁ W₂)) ∧
      accuracyDistortion (channelAccuracy p (compDiscreteChannel W₁ W₂)) < 1 ∧
      0 < channelBitEfficiency p W₁ 2 ∧
      expectedPMFMCEstimator 3 p W₁ < channelMutualInfoNat p W₁ ∧
      channelMutualInfoNat p W₁ < Real.log 3 := by
  let p : PMF Bool := PMF.uniformFintype Bool
  let W : DiscreteChannel Bool Bool := binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num)
  have hacc : channelAccuracy p (compDiscreteChannel W W) = 5 / 8 := by
    rw [channelAccuracy_apply, Fintype.sum_bool]
    simp only [p, PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      compDiscreteChannel_apply, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    have htt : (W true true * W true true + W true false * W false true).toReal = 5 / 8 := by
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ((W true).apply_ne_top _)
          ((W true).apply_ne_top _))
        (ENNReal.mul_ne_top ((W true).apply_ne_top _) ((W false).apply_ne_top _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul]
      simp only [W, toReal_binarySymmetricChannel_apply, reduceCtorEq, ↓reduceIte]
      norm_num
    have hff : (W false true * W true false + W false false * W false false).toReal = 5 / 8 := by
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ((W false).apply_ne_top _)
          ((W true).apply_ne_top _))
        (ENNReal.mul_ne_top ((W false).apply_ne_top _) ((W false).apply_ne_top _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul]
      simp only [W, toReal_binarySymmetricChannel_apply, reduceCtorEq, ↓reduceIte]
      norm_num
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, htt, hff]
    norm_num
  have hmi_pos : 0 < channelMutualInfo p W := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hne : W false ≠ PMF.uniformFintype Bool := fun heq ↦ by
      have h := congr_arg (fun q : PMF Bool ↦ (q false).toReal) heq
      simp only [W, toReal_binarySymmetricChannel_apply, ↓reduceIte,
        PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h
      norm_num at h
    have hent_lt : pmfShannonEntropyReal (W false) < Real.log 2 := by
      have hle := pmfShannonEntropyReal_le_log_card (W false)
      rw [Fintype.card_bool, Nat.cast_ofNat] at hle
      exact lt_of_le_of_ne hle fun heq_ent ↦
        hne ((pmfShannonEntropyReal_eq_log_card_iff (W false)).mp
          (by simpa [Fintype.card_bool] using heq_ent))
    rw [pmfShannonEntropyReal_binarySymmetricChannel_apply] at hent_lt
    have hq_lt : Real.qaryEntropyBase 2 (1 / 4) < 1 :=
      lt_of_mul_lt_mul_left (by simpa [mul_one] using hent_lt) hlog2.le
    change 0 < channelMutualInfo (PMF.uniformFintype Bool)
      (binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num))
    rw [channelMutualInfo_uniformFintype_binarySymmetricChannel]
    linarith
  have hmi_nat_pos : 0 < channelMutualInfoNat p W := by
    rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo]
    exact mul_pos (Real.log_pos one_lt_two) hmi_pos
  refine ⟨p, W, W, ?_, ?_, ?_, ?_, ?_⟩
  · rw [accuracyDistortion_apply, hacc]; norm_num
  · rw [accuracyDistortion_apply, hacc]; norm_num
  · rw [channelBitEfficiency_apply, informationRate_apply]
    exact div_pos hmi_pos zero_lt_two
  · refine lt_of_le_of_ne (expectedPMFMCEstimator_le_channelMutualInfoNat (by norm_num) p W) ?_
    intro heq
    exact hmi_nat_pos.ne' ((expectedPMFMCEstimator_eq_channelMutualInfoNat_iff
      (by norm_num) p W).mp heq)
  · have hle := channelMutualInfoNat_le_log_card_left p W
    rw [Fintype.card_bool, Nat.cast_ofNat] at hle
    exact hle.trans_lt (Real.log_lt_log zero_lt_two (by norm_num))

end Papers.arxiv_2512_21720
