module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fubin Yan, Ruxuan Dong, Ruoxuan Shi, Duolei
   Wang, Kenneth W. Shum, "Aligning Information Theory and Formal Verification: A Lean
   Formalization of Rate-Distortion Theory", arXiv:2610.22404 (v1),
   https://arxiv.org/abs/2610.22404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22404.RateDistortionProps
public import Papers.arxiv_2610_22404.RandomCoding

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Rate-Distortion Direct Coding Theorems (Strict Rate, Boundary Rate, and Base-2)

Formalization of the direct (achievability) theorems in Sections 2, 5.7, 6.2, and 6.3 of
`CIEIT2026.tex`: deterministic codebook selection from the average random-coding miss probability,
diagonal code sequence construction eliminating finite-block slacks, strict-rate achievability
for `R > R_I(D)`, equality-rate achievability at the boundary `R = R_I(D)` via test-channel mixing
and zero-rate constant codes, base-2 coding-rate achievability, and non-vacuity checks on the
binary source example and uniform binary Hamming source.

## Main declarations

- Deterministic codebook selection: `exists_nat_forall_exists_testChannelCode_bound`.
- Diagonal code sequence and strict-rate achievability:
  `exists_diagonalCodeSequence_of_eventually_codes`, `asymptoticDistortion_le_of_diagonal_error`,
  `exists_codeSequence_testChannel_achieves`, `isAchievablePointwise_of_rateDistortionFunction_lt`,
  `rate_distortion_achievability`.
- Equality-rate achievability at `R_I(D)`:
  `exists_testChannel_strict_rate_with_distortion_slack`,
  `rate_distortion_zero_rate_achievable_pointwise`,
  `rate_distortion_achievability_at_boundary_pointwise`,
  `rate_distortion_achievability_at_boundary`.
- Base-2 coding-rate achievability: `hasPointwiseBitsRateBound`, `hasPointwiseBitsRateBound_iff`,
  `hasPointwiseBitsRateBound_iff_hasPointwiseRateBound`, `isAchievableBitsPointwise`,
  `isAchievableBitsPointwise_iff`, `isAchievableBitsPointwise_iff_isAchievablePointwise`,
  `rate_distortion_achievability_bits`, `rate_distortion_achievability_bits_at_boundary`.
- Non-vacuity checks: `exampleBinarySource_rd_pos`,
  `exampleBinarySource_zero_rate_achievable_at_dMax`, `exampleBinarySource_achievable_at_dMax`,
  `binaryHammingDistortion`, `binaryHammingDistortion_apply`,
  `uniformBool_hamming_nonvacuous_achievability`.

## Source correspondence

From `CIEIT2026.tex` (`arXiv:2610.22404v1`):
- Section 2 / 2.1: base-2 rate achievability
  (`rate_distortion_achievability_bits`), Theorem 2.7 item 1, Example 2.3 binary source (`D_max
  = 0.6`, positive
  rate-distortion value at `D = 0.3`).
- Section 5.7: Theorem 5.1 item 1
  (, `rate_distortion_achievability`).
- Section 6.2: `exists_nat_forall_exists_testChannelCode_bound`,
  `exists_diagonalCodeSequence_of_eventually_codes`, `asymptoticDistortion_le_of_diagonal_error`,
  `exists_codeSequence_testChannel_achieves`, `isAchievablePointwise_of_rateDistortionFunction_lt`.
- Section 6.3: `exists_testChannel_strict_rate_with_distortion_slack`,
  `rate_distortion_zero_rate_achievable_pointwise`,
  `rate_distortion_achievability_at_boundary_pointwise`,
  `rate_distortion_achievability_at_boundary`.

## Formalization Notes

None.
-/

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2610_22404

public section

noncomputable section

/-! ### Section 6.2: Deterministic codebook selection from random coding -/

section DeterministicCodebookSelection

variable {X Y : Type*}

private lemma exists_le_of_pmf_sum_mul_le {α : Type*} [Fintype α]
    (μ : PMF α) (f : α → ℝ≥0∞) {B : ℝ≥0∞} (hsum : ∑ a : α, μ a * f a ≤ B) :
    ∃ a : α, f a ≤ B := by
  classical
  by_contra hnone
  push Not at hnone
  obtain ⟨a₀, ha₀_mem⟩ := μ.support_nonempty
  have hBtop : B ≠ ⊤ := ((hnone a₀).trans_le le_top).ne
  have ha₀_ne0 : μ a₀ ≠ 0 := (μ.mem_support_iff a₀).mp ha₀_mem
  have ha₀_top : μ a₀ ≠ ⊤ := μ.apply_ne_top a₀
  have htot : ∑ a : α, μ a = 1 := (tsum_fintype fun a ↦ μ a).symm.trans μ.tsum_coe
  let R : ℝ≥0∞ := ∑ a ∈ Finset.univ.erase a₀, μ a * B
  have hR_le : R ≤ B := by
    calc R ≤ ∑ a : α, μ a * B :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ bot_le
      _ = (∑ a : α, μ a) * B := (Finset.sum_mul _ _ _).symm
      _ = B := by rw [htot, one_mul]
  have hR_top : R ≠ ⊤ := (hR_le.trans_lt (lt_top_iff_ne_top.mpr hBtop)).ne
  have hlt1 : μ a₀ * B < μ a₀ * f a₀ := by
    rw [mul_comm (μ a₀) B, mul_comm (μ a₀) (f a₀)]
    exact ENNReal.mul_lt_mul_left ha₀_ne0 ha₀_top (hnone a₀)
  have hle2 : R ≤ ∑ a ∈ Finset.univ.erase a₀, μ a * f a :=
    Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hnone a).le bot_le
  have hsplit_B : B = μ a₀ * B + R := by
    calc B = (∑ a : α, μ a) * B := by rw [htot, one_mul]
      _ = ∑ a : α, μ a * B := Finset.sum_mul _ _ _
      _ = μ a₀ * B + R := (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)).symm
  have hsplit_f : ∑ a : α, μ a * f a = μ a₀ * f a₀ + ∑ a ∈ Finset.univ.erase a₀, μ a * f a :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)).symm
  have hlt : B < ∑ a : α, μ a * f a := by
    rw [hsplit_B, hsplit_f]
    exact (ENNReal.add_lt_add_right hR_top hlt1).trans_le (add_le_add le_rfl hle2)
  exact (hlt.trans_le hsum).false

private lemma codeExpectedDistortion_codebookCode_le [Fintype X] [Fintype Y]
    (n M : ℕ) (hn : 0 < n) (hM : 0 < M)
    (P : PMF X) (W : X → PMF Y) (d : Distortion (X := X) (Y := Y))
    (distortionThreshold : ℝ≥0∞) (informationThreshold : ℝ)
    (codebook : Index M → Yblock n Y) :
    let good := goodBlockPair n hn P W d distortionThreshold informationThreshold
    codeExpectedDistortion n M hn (codebookCode n M hM codebook good) P d ≤
      distortionThreshold + (distortionBound d : ℝ≥0∞) *
        ∑' x : Xblock n X, {x | ∀ j : Index M, ¬ good x (codebook j)}.indicator
          (iidBlockPMF n P) x := by
  classical
  intro good
  let code := codebookCode n M hM codebook good
  have hpt : ∀ x : Xblock n X,
      iidBlockPMF n P x * blockDistortion n hn d x (code.decoder (code.encoder x)) ≤
        iidBlockPMF n P x * distortionThreshold + (distortionBound d : ℝ≥0∞) *
          {x | ∀ j : Index M, ¬ good x (codebook j)}.indicator (iidBlockPMF n P) x := by
    intro x
    by_cases hex : ∃ j : Index M, good x (codebook j)
    · have hnot : ¬ (∀ j : Index M, ¬ good x (codebook j)) := by push Not; exact hex
      rw [Set.indicator_of_notMem (by simpa using hnot), mul_zero, add_zero]
      have hdist := blockDistortion_codebookCode_le_of_exists n M hn hM P W d
        distortionThreshold informationThreshold codebook x hex
      exact mul_le_mul_of_nonneg_left hdist bot_le
    · have hall : ∀ j : Index M, ¬ good x (codebook j) := by push Not at hex; exact hex
      rw [Set.indicator_of_mem hall]
      have hbd : blockDistortion n hn d x (code.decoder (code.encoder x)) ≤
          (distortionBound d : ℝ≥0∞) := blockDistortion_le_distortionBound n hn d _ _
      exact (mul_le_mul_of_nonneg_left hbd bot_le).trans
        ((mul_comm _ _).le.trans le_add_self)
  rw [codeExpectedDistortion_def]
  calc ∑' x : Xblock n X,
        iidBlockPMF n P x * blockDistortion n hn d x (code.decoder (code.encoder x))
      ≤ ∑' x : Xblock n X, (iidBlockPMF n P x * distortionThreshold +
          (distortionBound d : ℝ≥0∞) *
            {x | ∀ j : Index M, ¬ good x (codebook j)}.indicator (iidBlockPMF n P) x) :=
        tsum_le_tsum hpt
    _ = (∑' x : Xblock n X, iidBlockPMF n P x) * distortionThreshold +
          (distortionBound d : ℝ≥0∞) * ∑' x : Xblock n X,
            {x | ∀ j : Index M, ¬ good x (codebook j)}.indicator (iidBlockPMF n P) x := by
        rw [tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ = distortionThreshold + (distortionBound d : ℝ≥0∞) *
          ∑' x : Xblock n X, {x | ∀ j : Index M, ¬ good x (codebook j)}.indicator
            (iidBlockPMF n P) x := by
        rw [(iidBlockPMF n P).tsum_coe, one_mul]

/-- Deterministic codebook selection: for any test channel `W` with expected distortion at most
`D ≠ ⊤` and mutual information strictly below `R`, and any positive slacks `η, δ > 0`, all
sufficiently large blocklengths `n` admit a deterministic `(n, ⌊exp(nR)⌋)` rate-distortion code
of rate at most `R` and expected distortion at most
`D + ENNReal.ofReal η + distortionBound d * (3 * ENNReal.ofReal δ)`. -/
theorem exists_nat_forall_exists_testChannelCode_bound [Fintype X] [Fintype Y]
    (P : PMF X) (W : X → PMF Y) (d : Distortion (X := X) (Y := Y))
    (D : ℝ≥0∞) (R : ℝ) (hDtop : D ≠ ⊤)
    (hW : expectedDistortionSingle P W d ≤ D)
    (hI : mutualInformationEntropy (inducedJoint P W) < R)
    (η δ : ℝ) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ hn : 0 < n,
      ∃ code : RateDistortionCode X Y n (exponentialCodebookSize n R),
        codeRate n (exponentialCodebookSize n R) hn ≤ R ∧
        codeExpectedDistortion n (exponentialCodebookSize n R) hn code P d ≤
          D + ENNReal.ofReal η + (distortionBound d : ℝ≥0∞) * (3 * ENNReal.ofReal δ) := by
  let I : ℝ := mutualInformationEntropy (inducedJoint P W)
  have hR_pos : 0 < R := (mutualInformationEntropy_nonneg _).trans_lt hI
  let a : ℝ := (I + R) / 2
  let εi : ℝ := (R - I) / 2
  have hεi_pos : 0 < εi := half_pos (sub_pos.mpr hI)
  have hRa_pos : 0 < R - a := by dsimp [a]; linarith
  let dt : ℝ≥0∞ := D + ENNReal.ofReal η
  have hdt_top : dt ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hDtop, ENNReal.ofReal_ne_top⟩
  have hdt_slack : (expectedDistortionSingle P W d).toReal + η ≤ dt.toReal := by
    dsimp [dt]
    rw [ENNReal.toReal_add hDtop ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη.le]
    exact add_le_add (ENNReal.toReal_mono hDtop hW) le_rfl
  have hinfo_slack : ∀ n : ℕ, (n : ℝ) * (I + εi) ≤ (n : ℝ) * a := fun n ↦ by
    dsimp [I, εi, a]; linarith
  obtain ⟨N₁, hN₁_pos, hgood₁⟩ := exists_nat_one_sub_le_goodBlockPairProbability
    P W d dt (fun n ↦ (n : ℝ) * a) η εi δ hη hεi_pos hδ hdt_top hdt_slack hinfo_slack
  have htend_R : Tendsto (fun n : ℕ ↦ (n : ℝ) * R) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hR_pos
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (htend_R.eventually_ge_atTop (Real.log 2))
  have htend_exp :
      Tendsto (fun n : ℕ ↦ Real.exp (-(1 / 4 * Real.exp ((n : ℝ) * (R - a))))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp <| tendsto_neg_atTop_atBot.comp <|
      (Real.tendsto_exp_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const hRa_pos)).const_mul_atTop (by norm_num)
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (htend_exp.eventually (Iic_mem_nhds hδ))
  refine ⟨max N₁ (max N₂ N₃), fun n hn_ge ↦ ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn_ge
  have hn₂ : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn_ge
  have hn₃ : N₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn_ge
  have hn : 0 < n := hN₁_pos.trans_le hn₁
  have hlarge : 2 ≤ Real.exp ((n : ℝ) * R) := by
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp ((n : ℝ) * R) := Real.exp_le_exp.mpr (hN₂ n hn₂)
  have hexp_le : ENNReal.ofReal (Real.exp (-(1 / 4 * Real.exp ((n : ℝ) * (R - a))))) ≤
      ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (hN₃ n hn₃)
  have hsource := one_sub_two_mul_le_codewordHitProbability_conditionalGood
    n hn P W d dt ((n : ℝ) * a) (ENNReal.ofReal δ) (hgood₁ n hn₁ hn)
  have havg := averageCodebookMissProbability_le_two_mul_add_exp_neg_quarter_exp_rateGap
    n R a hlarge hn P W d dt (ENNReal.ofReal δ) hsource
  have havg3 : averageCodebookMissProbability (exponentialCodebookSize n R)
      (iidBlockPMF n P) (iidBlockPMF n (P.bind W))
      (goodBlockPair n hn P W d dt ((n : ℝ) * a)) ≤ 3 * ENNReal.ofReal δ := by
    refine havg.trans ?_
    calc 2 * ENNReal.ofReal δ +
          ENNReal.ofReal (Real.exp (-(1 / 4 * Real.exp ((n : ℝ) * (R - a)))))
        ≤ 2 * ENNReal.ofReal δ + ENNReal.ofReal δ := add_le_add le_rfl hexp_le
      _ = 3 * ENNReal.ofReal δ := by ring
  let M := exponentialCodebookSize n R
  let good := goodBlockPair n hn P W d dt ((n : ℝ) * a)
  have hsum_cb : ∑ c : Index M → Yblock n Y, memorylessCodebookPMF M n P W c *
      (∑' x : Xblock n X, {x | ∀ j : Index M, ¬ good x (c j)}.indicator
        (iidBlockPMF n P) x) ≤ 3 * ENNReal.ofReal δ := by
    rw [averageCodebookMissProbability_def, tsum_fintype] at havg3
    simpa only [memorylessCodebookPMF_def, randomCodebookPMF_def] using havg3
  obtain ⟨c, hc⟩ := exists_le_of_pmf_sum_mul_le (memorylessCodebookPMF M n P W) _ hsum_cb
  have hM : 0 < M := exponentialCodebookSize_pos_of_nonneg n hR_pos.le
  refine ⟨hn, codebookCode n M hM c good, codeRate_exponentialCodebookSize_le n hn hR_pos.le, ?_⟩
  exact (codeExpectedDistortion_codebookCode_le n M hn hM P W d dt ((n : ℝ) * a) c).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc bot_le))

end DeterministicCodebookSelection

/-! ### Section 6.2: Diagonal code sequence and strict-rate achievability -/

section DiagonalAndDirectTheorem

variable {X Y : Type*}

private def diagThresh (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => N 0
  | k + 1 => max (diagThresh N k + 1) (N (k + 1))

private lemma diagThresh_strictMono (N : ℕ → ℕ) : StrictMono (diagThresh N) :=
  strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma le_diagThresh (N : ℕ → ℕ) (k : ℕ) : N k ≤ diagThresh N k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_max_right _ _

private lemma id_le_diagThresh (N : ℕ → ℕ) (k : ℕ) : k ≤ diagThresh N k :=
  (diagThresh_strictMono N).id_le k

private def diagIndex (N : ℕ → ℕ) (n : ℕ) : ℕ :=
  let S := (Finset.range (n + 2)).filter (fun k ↦ diagThresh N k ≤ n + 1)
  if h : S.Nonempty then S.max' h else 0

private lemma tendsto_diagIndex (N : ℕ → ℕ) : Tendsto (diagIndex N) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun K ↦ ⟨diagThresh N K, fun n hn ↦ ?_⟩
  have hn1 : diagThresh N K ≤ n + 1 := hn.trans (Nat.le_succ n)
  have hK_range : K ∈ Finset.range (n + 2) :=
    Finset.mem_range.mpr ((id_le_diagThresh N K).trans_lt (Nat.lt_succ_of_le hn1))
  have hK_mem : K ∈ (Finset.range (n + 2)).filter (fun k ↦ diagThresh N k ≤ n + 1) :=
    Finset.mem_filter.mpr ⟨hK_range, hn1⟩
  have hne : ((Finset.range (n + 2)).filter (fun k ↦ diagThresh N k ≤ n + 1)).Nonempty :=
    ⟨K, hK_mem⟩
  simp only [diagIndex, hne, ↓reduceDIte]
  exact Finset.le_max' _ K hK_mem

private lemma N_diagIndex_le (N : ℕ → ℕ) {n : ℕ} (hn : diagThresh N 0 ≤ n + 1) :
    N (diagIndex N n) ≤ n + 1 := by
  have h0_mem : 0 ∈ (Finset.range (n + 2)).filter (fun k ↦ diagThresh N k ≤ n + 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), hn⟩
  have hne : ((Finset.range (n + 2)).filter (fun k ↦ diagThresh N k ≤ n + 1)).Nonempty :=
    ⟨0, h0_mem⟩
  simp only [diagIndex, hne, ↓reduceDIte]
  have hmem := Finset.max'_mem _ hne
  exact (le_diagThresh N _).trans (Finset.mem_filter.mp hmem).2

/-- Diagonal code sequence selection: given an eventual sequence of codes at every precision
level `k` with rate at most `R` and expected distortion at most `D + err k`, produces a single
`CodeSequence` with pointwise rate bound `R` and eventual diagonal error bound
`D + err (k_fn n)` with `k_fn → ∞`. -/
theorem exists_diagonalCodeSequence_of_eventually_codes [Nonempty Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞) (R : ℝ) (hR : 0 ≤ R)
    (err : ℕ → ℝ≥0∞) (N : ℕ → ℕ)
    (hcodes : ∀ k n : ℕ, N k ≤ n → ∀ hn : 0 < n,
      ∃ M : ℕ, 0 < M ∧ ∃ code : RateDistortionCode X Y n M,
        codeRate n M hn ≤ R ∧
        codeExpectedDistortion n M hn code P d ≤ D + err k) :
    ∃ seq : CodeSequence X Y, hasPointwiseRateBound seq R ∧
      ∃ k_fn : ℕ → ℕ, Tendsto k_fn atTop atTop ∧
        ∀ᶠ n in atTop,
          codeExpectedDistortion (n + 1) (seq.M n) (Nat.succ_pos n) (seq.code n) P d ≤
            D + err (k_fn n) := by
  classical
  let y₀ : Y := Classical.arbitrary Y
  let k_fn : ℕ → ℕ := diagIndex N
  let chosen : ∀ n : ℕ,
      { p : Σ M : ℕ, RateDistortionCode X Y (n + 1) M //
        0 < p.1 ∧ codeRate (n + 1) p.1 (Nat.succ_pos n) ≤ R ∧
        (diagThresh N 0 ≤ n + 1 →
          codeExpectedDistortion (n + 1) p.1 (Nat.succ_pos n) p.2 P d ≤ D + err (k_fn n)) } :=
    fun n ↦
      if h : diagThresh N 0 ≤ n + 1 then
        let hex := hcodes (k_fn n) (n + 1) (N_diagIndex_le N h) (Nat.succ_pos n)
        ⟨⟨hex.choose, hex.choose_spec.2.choose⟩, hex.choose_spec.1,
          hex.choose_spec.2.choose_spec.1, fun _ ↦ hex.choose_spec.2.choose_spec.2⟩
      else
        ⟨⟨1, ⟨fun _ ↦ 0, fun _ _ ↦ y₀⟩⟩, Nat.one_pos,
          (codeRate_one (n + 1) (Nat.succ_pos n)).symm ▸ hR, fun h' ↦ absurd h' h⟩
  let seq : CodeSequence X Y :=
    { M := fun n ↦ (chosen n).1.1
      hM := fun n ↦ (chosen n).2.1
      code := fun n ↦ (chosen n).1.2 }
  refine ⟨seq, hasPointwiseRateBound_iff.mpr fun n ↦ (chosen n).2.2.1,
    k_fn, tendsto_diagIndex N, ?_⟩
  refine eventually_atTop.mpr ⟨diagThresh N 0, fun n hn ↦ ?_⟩
  exact (chosen n).2.2.2 (hn.trans (Nat.le_succ n))

/-- Vanishing diagonal distortion error implies `asymptoticDistortion seq P d ≤ D`. -/
theorem asymptoticDistortion_le_of_diagonal_error
    (seq : CodeSequence X Y) (P : PMF X) (d : Distortion (X := X) (Y := Y))
    (D : ℝ≥0∞) (err : ℕ → ℝ≥0∞) (k_fn : ℕ → ℕ)
    (herr : Tendsto err atTop (nhds 0))
    (hk : Tendsto k_fn atTop atTop)
    (hle : ∀ᶠ n in atTop,
      codeExpectedDistortion (n + 1) (seq.M n) (Nat.succ_pos n) (seq.code n) P d ≤
        D + err (k_fn n)) :
    asymptoticDistortion seq P d ≤ D := by
  rw [asymptoticDistortion_def]
  rcases eq_or_ne D ⊤ with rfl | hDtop
  · exact le_top
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hcomp : Tendsto (fun n ↦ err (k_fn n)) atTop (nhds 0) := herr.comp hk
    have hlt : ∀ᶠ n in atTop, err (k_fn n) < (ε : ℝ≥0∞) :=
      hcomp.eventually (Iio_mem_nhds (ENNReal.coe_pos.mpr hε))
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hle, hlt] with n hn_le hn_lt
    exact hn_le.trans (add_le_add le_rfl hn_lt.le)

/-- Single-channel direct theorem: any test channel `W` with expected distortion at most
`D ≠ ⊤` and mutual information strictly below `R` induces a `CodeSequence` with pointwise rate
bound `R` and asymptotic expected distortion at most `D`. -/
theorem exists_codeSequence_testChannel_achieves [Fintype X] [Fintype Y]
    (P : PMF X) (W : X → PMF Y) (d : Distortion (X := X) (Y := Y))
    (D : ℝ≥0∞) (R : ℝ) (hDtop : D ≠ ⊤)
    (hW : expectedDistortionSingle P W d ≤ D)
    (hI : mutualInformationEntropy (inducedJoint P W) < R) :
    ∃ seq : CodeSequence X Y, hasPointwiseRateBound seq R ∧ asymptoticDistortion seq P d ≤ D := by
  have hY : Nonempty Y := ⟨(W P.support_nonempty.choose).support_nonempty.choose⟩
  have hR_pos : 0 < R := (mutualInformationEntropy_nonneg _).trans_lt hI
  let s : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let err : ℕ → ℝ≥0∞ :=
    fun k ↦ ENNReal.ofReal (s k) + (distortionBound d : ℝ≥0∞) * (3 * ENNReal.ofReal (s k))
  have hex : ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ hn : 0 < n,
      ∃ code : RateDistortionCode X Y n (exponentialCodebookSize n R),
        codeRate n (exponentialCodebookSize n R) hn ≤ R ∧
        codeExpectedDistortion n (exponentialCodebookSize n R) hn code P d ≤ D + err k := by
    intro k
    obtain ⟨N_k, hN_k⟩ := exists_nat_forall_exists_testChannelCode_bound P W d D R hDtop hW hI
      (s k) (s k) (by positivity) (by positivity)
    refine ⟨N_k, fun n hn_ge ↦ ?_⟩
    obtain ⟨hn, code, hr, hd⟩ := hN_k n hn_ge
    exact ⟨hn, code, hr, hd.trans_eq (add_assoc _ _ _)⟩
  let N : ℕ → ℕ := fun k ↦ (hex k).choose
  obtain ⟨seq, hrate, k_fn, hk, hle⟩ := exists_diagonalCodeSequence_of_eventually_codes P d D R
    hR_pos.le err N fun k n hn_ge _ ↦ by
      obtain ⟨_, code, hr, hd⟩ := (hex k).choose_spec n hn_ge
      exact ⟨exponentialCodebookSize n R, exponentialCodebookSize_pos_of_nonneg n hR_pos.le,
        code, hr, hd⟩
  have hs_tend : Tendsto s atTop (nhds (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (s k)) atTop (nhds 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hs_tend
    rwa [ENNReal.ofReal_zero] at h
  have herr : Tendsto err atTop (nhds 0) := by
    have h3 : Tendsto (fun k : ℕ ↦ (3 : ℝ≥0∞) * ENNReal.ofReal (s k)) atTop (nhds 0) := by
      simpa using ENNReal.Tendsto.const_mul ht0 (Or.inr (by norm_num))
    have hd : Tendsto (fun k : ℕ ↦
        (distortionBound d : ℝ≥0∞) * (3 * ENNReal.ofReal (s k))) atTop (nhds 0) := by
      simpa using ENNReal.Tendsto.const_mul h3 (Or.inr ENNReal.coe_ne_top)
    simpa [err] using ht0.add hd
  exact ⟨seq, hrate, asymptoticDistortion_le_of_diagonal_error seq P d D err k_fn herr hk hle⟩

/-- Direct coding theorem for `R > R_I(D)`: whenever
`rateDistortionFunction P d D < ENNReal.ofReal R`, `(R, D)` is achievable under the pointwise rate
constraint. -/
theorem isAchievablePointwise_of_rateDistortionFunction_lt [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞) (R : ℝ)
    (hRD : rateDistortionFunction P d D < ENNReal.ofReal R) :
    isAchievablePointwise P d R D := by
  obtain ⟨W, hWd, hWI⟩ := exists_testChannel_of_rateDistortionFunction_lt_ofReal P d D R hRD
  rw [isAchievablePointwise_iff]
  rcases eq_or_ne D ⊤ with rfl | hDtop
  · obtain ⟨y₀⟩ := show Nonempty Y from ⟨(W P.support_nonempty.choose).support_nonempty.choose⟩
    have hR_pos : 0 < R := (mutualInformationEntropy_nonneg _).trans_lt hWI
    let seq : CodeSequence X Y :=
      { M := fun _ ↦ 1, hM := fun _ ↦ Nat.one_pos,
        code := fun _ ↦ ⟨fun _ ↦ 0, fun _ _ ↦ y₀⟩ }
    refine ⟨seq, hasPointwiseRateBound_iff.mpr fun n ↦ ?_, achievesDistortion_iff.mpr le_top⟩
    exact (codeRate_one (n + 1) (Nat.succ_pos n)).symm ▸ hR_pos.le
  · obtain ⟨seq, hr, hd⟩ := exists_codeSequence_testChannel_achieves P W d D R hDtop hWd hWI
    exact ⟨seq, hr, achievesDistortion_iff.mpr hd⟩

/-- Direct part of the rate-distortion theorem: if `R > R_I(D)`, then `(R, D)` is achievable
under the pointwise rate constraint. -/
theorem rate_distortion_achievability [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞) (R : ℝ)
    (hRD : rateDistortionFunction P d D < ENNReal.ofReal R) :
    isAchievablePointwise P d R D :=
  isAchievablePointwise_of_rateDistortionFunction_lt P d D R hRD

end DiagonalAndDirectTheorem

/-! ### Section 6.3: Equality-rate achievability at the boundary `R = R_I(D)` -/

section BoundaryRateAchievability

variable {X Y : Type*}

private lemma mutualInformationEntropy_const_channel (P : PMF X) (q : PMF Y) :
    mutualInformationEntropy (inducedJoint P (fun _ : X ↦ q)) = 0 := by
  have hind : inducedJoint P (fun _ : X ↦ q) = productPMF P q := by
    ext ⟨x, y⟩; rw [inducedJoint_apply, productPMF_apply]
  have hmi : mutualInformation (inducedJoint P (fun _ : X ↦ q)) = 0 := by
    rw [mutualInformation_def, hind, map_fst_productPMF, map_snd_productPMF, klDivergence_self]
  rw [mutualInformationEntropy_def, hmi, ENNReal.toReal_zero]

/-- Test-channel mixing: for `0 < R` and `R_I(D) ≤ R`, mixing an optimal test channel with its
output marginal produces a test channel with single-letter distortion at most
`D + ENNReal.ofReal η` and mutual information strictly below `R`. -/
theorem exists_testChannel_strict_rate_with_distortion_slack [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞) (R : ℝ)
    (hR : 0 < R) (hRD : rateDistortionFunction P d D ≤ ENNReal.ofReal R)
    (η : ℝ) (hη : 0 < η) :
    ∃ W : X → PMF Y,
      expectedDistortionSingle P W d ≤ D + ENNReal.ofReal η ∧
      mutualInformationEntropy (inducedJoint P W) < R := by
  have hfin : rateDistortionFunction P d D ≠ ⊤ :=
    (hRD.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨Wstar, hWstar_d, hWstar_mi⟩ := rateDistortionFunction_attained P d hfin
  have hWstar_mi_le : mutualInformationEntropy (inducedJoint P Wstar) ≤ R := by
    rw [mutualInformationEntropy_def]
    have h1 : (mutualInformation (inducedJoint P Wstar)).toReal ≤ (ENNReal.ofReal R).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hWstar_mi.trans_le hRD)
    rwa [ENNReal.toReal_ofReal hR.le] at h1
  let W₀ : X → PMF Y := fun _ ↦ P.bind Wstar
  have hW₀_mi : InformationTheory.channelMutualInfoNat P W₀ = 0 := by
    rw [← mutualInformationEntropy_inducedJoint_eq]
    exact mutualInformationEntropy_const_channel P (P.bind Wstar)
  let t_real : ℝ := min (1 / 2) (η / (2 * ((distortionBound d : ℝ) + 1)))
  have ht_pos : 0 < t_real := lt_min (by norm_num) (div_pos hη (by positivity))
  have ht_le_half : t_real ≤ 1 / 2 := min_le_left _ _
  have hs_pos : 0 < 1 - t_real := by linarith
  let s : ℝ≥0 := ⟨1 - t_real, hs_pos.le⟩
  let t : ℝ≥0 := ⟨t_real, ht_pos.le⟩
  have hst : s + t = 1 := NNReal.eq (by change (1 - t_real) + t_real = 1; ring)
  let W : X → PMF Y := InformationTheory.channelMix hst Wstar W₀
  refine ⟨W, ?_, ?_⟩
  · rcases eq_or_ne D ⊤ with rfl | hDtop
    · rw [top_add]; exact le_top
    · have hd_nn : ∀ x y, 0 ≤ distortionToReal d x y := fun x y ↦ by
        rw [distortionToReal_apply]; exact (d x y).2
      have hWstar_nn : 0 ≤ InformationTheory.expectedDistortion P Wstar (distortionToReal d) :=
        InformationTheory.expectedDistortion_nonneg P Wstar hd_nn
      have hWstar_real : InformationTheory.expectedDistortion P Wstar (distortionToReal d) ≤
          D.toReal := by
        have h1 := ENNReal.toReal_mono hDtop hWstar_d
        rwa [expectedDistortionSingle_eq_ofReal, ENNReal.toReal_ofReal hWstar_nn] at h1
      have hW₀_real : InformationTheory.expectedDistortion P W₀ (distortionToReal d) ≤
          (distortionBound d : ℝ) :=
        InformationTheory.expectedDistortion_le_const P W₀ fun x y ↦ by
          rw [distortionToReal_apply]
          exact_mod_cast le_distortionBound d x y
      have hmix := InformationTheory.expectedDistortion_channelMix hst P Wstar W₀
        (distortionToReal d)
      have hs_le : (s : ℝ) ≤ 1 := by change 1 - t_real ≤ 1; linarith
      have h1 : (s : ℝ) * InformationTheory.expectedDistortion P Wstar (distortionToReal d) ≤
          D.toReal :=
        (mul_le_mul_of_nonneg_right hs_le hWstar_nn).trans ((one_mul _).le.trans hWstar_real)
      have h2 : (t : ℝ) * InformationTheory.expectedDistortion P W₀ (distortionToReal d) ≤ η := by
        have ht_le_div : t_real ≤ η / (2 * ((distortionBound d : ℝ) + 1)) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_right ht_le_div (NNReal.coe_nonneg (distortionBound d))
        have hdiv : η / (2 * ((distortionBound d : ℝ) + 1)) * (distortionBound d : ℝ) ≤ η := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [NNReal.coe_nonneg (distortionBound d)]
        calc (t : ℝ) * InformationTheory.expectedDistortion P W₀ (distortionToReal d)
            ≤ t_real * (distortionBound d : ℝ) :=
              mul_le_mul_of_nonneg_left hW₀_real ht_pos.le
          _ ≤ η := hmul.trans hdiv
      rw [expectedDistortionSingle_eq_ofReal, hmix]
      calc ENNReal.ofReal ((s : ℝ) * _ + (t : ℝ) * _)
          ≤ ENNReal.ofReal (D.toReal + η) := ENNReal.ofReal_le_ofReal (add_le_add h1 h2)
        _ = D + ENNReal.ofReal η := by
            rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hη.le, ENNReal.ofReal_toReal hDtop]
  · rw [mutualInformationEntropy_inducedJoint_eq] at hWstar_mi_le ⊢
    have hmix := InformationTheory.channelMutualInfoNat_channelMix_le hst P Wstar W₀
    rw [hW₀_mi, mul_zero, add_zero] at hmix
    refine hmix.trans_lt ?_
    have hs_lt : (s : ℝ) < 1 := by change 1 - t_real < 1; linarith
    calc (s : ℝ) * InformationTheory.channelMutualInfoNat P Wstar
        ≤ (s : ℝ) * R := mul_le_mul_of_nonneg_left hWstar_mi_le hs_pos.le
      _ < 1 * R := mul_lt_mul_of_pos_right hs_lt hR
      _ = R := one_mul R

private lemma codeExpectedDistortion_const_code [Fintype X] [Fintype Y]
    (n : ℕ) (hn : 0 < n) (P : PMF X) (y₀ : Y) (d : Distortion (X := X) (Y := Y)) :
    codeExpectedDistortion n 1 hn ⟨fun _ ↦ 0, fun _ _ ↦ y₀⟩ P d =
      expectedDistortionSingle P (fun _ ↦ PMF.pure y₀) d := by
  classical
  rw [codeExpectedDistortion_eq_sum]
  change (∑ x : Xblock n X, iidBlockPMF n P x * blockDistortion n hn d x (fun _ ↦ y₀)) = _
  have hterm : ∀ x : Xblock n X,
      iidBlockPMF n P x * blockDistortion n hn d x (fun _ ↦ y₀) =
        (∑ i : Fin n, iidBlockPMF n P x * (d (x i) y₀ : ℝ≥0∞)) * (n : ℝ≥0∞)⁻¹ := fun x ↦ by
    rw [blockDistortion_def, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hterm, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  have hcoord : ∀ i : Fin n,
      (∑ x : Xblock n X, iidBlockPMF n P x * (d (x i) y₀ : ℝ≥0∞)) =
        ∑ a : X, P a * (d a y₀ : ℝ≥0∞) := fun i ↦ by
    have hmap : ∀ a : X, P a =
        ∑ x : Xblock n X, if a = x i then iidBlockPMF n P x else 0 := fun a ↦ by
      have h := congrArg (fun μ : PMF X ↦ μ a) (map_eval_iidBlockPMF n P i)
      rw [PMF.map_apply, tsum_fintype] at h
      exact h.symm
    calc (∑ x : Xblock n X, iidBlockPMF n P x * (d (x i) y₀ : ℝ≥0∞))
        = ∑ x : Xblock n X, ∑ a : X,
            (if a = x i then iidBlockPMF n P x * (d (x i) y₀ : ℝ≥0∞) else 0) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_ite_eq' Finset.univ (x i)
            (fun _ ↦ iidBlockPMF n P x * (d (x i) y₀ : ℝ≥0∞))]
          simp only [Finset.mem_univ, ↓reduceIte]
      _ = ∑ a : X, ∑ x : Xblock n X,
            (if a = x i then iidBlockPMF n P x * (d a y₀ : ℝ≥0∞) else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun x _ ↦ by
            by_cases hax : a = x i <;> simp [hax]
      _ = ∑ a : X, P a * (d a y₀ : ℝ≥0∞) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hmap a, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ ↦ by by_cases hax : a = x i <;> simp [hax]
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_assoc, mul_comm (∑ a : X, P a * (d a y₀ : ℝ≥0∞)) _, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n), one_mul]
  rw [expectedDistortionSingle_def]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg (P a * ·) ?_
  rw [Finset.sum_eq_single y₀]
  · simp [PMF.pure_apply]
  · intro y _ hy; simp [PMF.pure_apply, hy]
  · intro hy₀; exact False.elim (hy₀ (Finset.mem_univ y₀))

/-- Zero-rate achievability: when `R_I(D) = 0`, `(0, D)` is achievable under the pointwise rate
constraint via constant-reconstruction codes. -/
theorem rate_distortion_zero_rate_achievable_pointwise [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞)
    (hzero : rateDistortionFunction P d D = 0) :
    isAchievablePointwise P d 0 D := by
  obtain ⟨W, _, _⟩ := rateDistortionFunction_attained P d (hzero ▸ ENNReal.zero_ne_top)
  have hY : Nonempty Y := ⟨(W P.support_nonempty.choose).support_nonempty.choose⟩
  have hdMax : ENNReal.ofReal (dMax P d) ≤ D :=
    (rateDistortionFunction_eq_zero_iff P d D).mp hzero
  obtain ⟨y₀, hy₀_dist, _⟩ := exists_const_expectedDistortionSingle_eq_dMax P d
  let seq : CodeSequence X Y :=
    { M := fun _ ↦ 1, hM := fun _ ↦ Nat.one_pos, code := fun _ ↦ ⟨fun _ ↦ 0, fun _ _ ↦ y₀⟩ }
  rw [isAchievablePointwise_iff]
  refine ⟨seq, hasPointwiseRateBound_iff.mpr fun n ↦ (codeRate_one (n + 1) (Nat.succ_pos n)).le,
    ?_⟩
  rw [achievesDistortion_iff, asymptoticDistortion_def]
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards with n
  rw [codeExpectedDistortion_const_code (n + 1) (Nat.succ_pos n) P y₀ d, hy₀_dist]
  exact hdMax

/-- Equality-rate achievability at `R = R_I(D)`: whenever `R_I(D)` is finite,
`((R_I(D)).toReal, D)` is achievable under the pointwise rate constraint. -/
theorem rate_distortion_achievability_at_boundary_pointwise [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞)
    (hfinite : rateDistortionFunction P d D ≠ ⊤) :
    isAchievablePointwise P d (rateDistortionFunction P d D).toReal D := by
  rcases eq_or_ne (rateDistortionFunction P d D) 0 with hzero | hpos
  · simpa [hzero] using rate_distortion_zero_rate_achievable_pointwise P d D hzero
  · obtain ⟨W₀, _, _⟩ := rateDistortionFunction_attained P d hfinite
    have hY : Nonempty Y := ⟨(W₀ P.support_nonempty.choose).support_nonempty.choose⟩
    let R : ℝ := (rateDistortionFunction P d D).toReal
    have hR_pos : 0 < R := ENNReal.toReal_pos hpos hfinite
    rcases eq_or_ne D ⊤ with rfl | hDtop
    · rw [rateDistortionFunction_top] at hpos; exact absurd rfl hpos
    · have hRD_le : rateDistortionFunction P d D ≤ ENNReal.ofReal R :=
        (ENNReal.ofReal_toReal hfinite).symm.le
      let s : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
      let err : ℕ → ℝ≥0∞ := fun k ↦
        2 * ENNReal.ofReal (s k) + (distortionBound d : ℝ≥0∞) * (3 * ENNReal.ofReal (s k))
      have hex : ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ hn : 0 < n,
          ∃ code : RateDistortionCode X Y n (exponentialCodebookSize n R),
            codeRate n (exponentialCodebookSize n R) hn ≤ R ∧
            codeExpectedDistortion n (exponentialCodebookSize n R) hn code P d ≤ D + err k := by
        intro k
        obtain ⟨W_k, hWd_k, hWI_k⟩ := exists_testChannel_strict_rate_with_distortion_slack
          P d D R hR_pos hRD_le (s k) (by positivity)
        have hDt_top : D + ENNReal.ofReal (s k) ≠ ⊤ :=
          ENNReal.add_ne_top.mpr ⟨hDtop, ENNReal.ofReal_ne_top⟩
        obtain ⟨N_k, hN_k⟩ := exists_nat_forall_exists_testChannelCode_bound
          P W_k d (D + ENNReal.ofReal (s k)) R hDt_top hWd_k hWI_k (s k) (s k)
          (by positivity) (by positivity)
        refine ⟨N_k, fun n hn_ge ↦ ?_⟩
        obtain ⟨hn, code, hr, hd⟩ := hN_k n hn_ge
        refine ⟨hn, code, hr, hd.trans_eq ?_⟩
        dsimp [err]; rw [add_assoc, add_assoc, ← add_assoc (ENNReal.ofReal (s k)), ← two_mul]
      let N : ℕ → ℕ := fun k ↦ (hex k).choose
      obtain ⟨seq, hrate, k_fn, hk, hle⟩ := exists_diagonalCodeSequence_of_eventually_codes
        P d D R hR_pos.le err N fun k n hn_ge _ ↦ by
          obtain ⟨_, code, hr, hd⟩ := (hex k).choose_spec n hn_ge
          exact ⟨exponentialCodebookSize n R, exponentialCodebookSize_pos_of_nonneg n hR_pos.le,
            code, hr, hd⟩
      have hs_tend : Tendsto s atTop (nhds (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
      have ht0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (s k)) atTop (nhds 0) := by
        have h := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hs_tend
        rwa [ENNReal.ofReal_zero] at h
      have herr : Tendsto err atTop (nhds 0) := by
        have h2 : Tendsto (fun k : ℕ ↦ (2 : ℝ≥0∞) * ENNReal.ofReal (s k)) atTop (nhds 0) := by
          simpa using ENNReal.Tendsto.const_mul ht0 (Or.inr (by norm_num))
        have h3 : Tendsto (fun k : ℕ ↦ (3 : ℝ≥0∞) * ENNReal.ofReal (s k)) atTop (nhds 0) := by
          simpa using ENNReal.Tendsto.const_mul ht0 (Or.inr (by norm_num))
        have hd : Tendsto (fun k : ℕ ↦
            (distortionBound d : ℝ≥0∞) * (3 * ENNReal.ofReal (s k))) atTop (nhds 0) := by
          simpa using ENNReal.Tendsto.const_mul h3 (Or.inr ENNReal.coe_ne_top)
        simpa [err] using h2.add hd
      rw [isAchievablePointwise_iff]
      exact ⟨seq, hrate, achievesDistortion_iff.mpr
        (asymptoticDistortion_le_of_diagonal_error seq P d D err k_fn herr hk hle)⟩

/-- Equality-rate achievability theorem: whenever `R_I(D)` is finite,
`((R_I(D)).toReal, D)` is achievable under the pointwise rate constraint. -/
theorem rate_distortion_achievability_at_boundary [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞)
    (hfinite : rateDistortionFunction P d D ≠ ⊤) :
    isAchievablePointwise P d (rateDistortionFunction P d D).toReal D :=
  rate_distortion_achievability_at_boundary_pointwise P d D hfinite

end BoundaryRateAchievability

/-! ### Section 2: Base-2 coding-rate achievability and non-vacuity checks -/

section BaseTwoAndNonVacuity

variable {X Y : Type*}

/-- Pointwise base-2 rate bound: every code in `seq` has base-2 rate `codeRateBits` at most
`Rbits`. -/
def hasPointwiseBitsRateBound (seq : CodeSequence X Y) (Rbits : ℝ) : Prop :=
  ∀ n, codeRateBits (n + 1) (seq.M n) (Nat.succ_pos n) ≤ Rbits

/-- Characterization of `hasPointwiseBitsRateBound`. -/
@[simp, grind =]
theorem hasPointwiseBitsRateBound_iff {seq : CodeSequence X Y} {Rbits : ℝ} :
    hasPointwiseBitsRateBound seq Rbits ↔
      ∀ n, codeRateBits (n + 1) (seq.M n) (Nat.succ_pos n) ≤ Rbits := by
  exact Iff.rfl

/-- Base-2 pointwise rate bound `Rbits` is equivalent to natural-log pointwise rate bound
`Real.log 2 * Rbits`. -/
theorem hasPointwiseBitsRateBound_iff_hasPointwiseRateBound
    {seq : CodeSequence X Y} {Rbits : ℝ} :
    hasPointwiseBitsRateBound seq Rbits ↔
      hasPointwiseRateBound seq (Real.log 2 * Rbits) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  simp only [hasPointwiseBitsRateBound_iff, hasPointwiseRateBound_iff,
    codeRateBits_eq_codeRate_div_log_two, div_le_iff₀ hlog2, mul_comm Rbits (Real.log 2)]

/-- Pointwise achievability of `(Rbits, D)` in base-2 bits per source symbol. -/
def isAchievableBitsPointwise (P : PMF X) (d : Distortion (X := X) (Y := Y))
    (Rbits : ℝ) (D : ℝ≥0∞) : Prop :=
  ∃ seq : CodeSequence X Y, hasPointwiseBitsRateBound seq Rbits ∧ achievesDistortion seq P d D

/-- Characterization of `isAchievableBitsPointwise`. -/
@[simp, grind =]
theorem isAchievableBitsPointwise_iff {P : PMF X} {d : Distortion (X := X) (Y := Y)}
    {Rbits : ℝ} {D : ℝ≥0∞} :
    isAchievableBitsPointwise P d Rbits D ↔
      ∃ seq : CodeSequence X Y,
        hasPointwiseBitsRateBound seq Rbits ∧ achievesDistortion seq P d D := by
  exact Iff.rfl

/-- Base-2 pointwise achievability of `(Rbits, D)` is equivalent to natural-log pointwise
achievability of `(Real.log 2 * Rbits, D)`. -/
theorem isAchievableBitsPointwise_iff_isAchievablePointwise
    {P : PMF X} {d : Distortion (X := X) (Y := Y)} {Rbits : ℝ} {D : ℝ≥0∞} :
    isAchievableBitsPointwise P d Rbits D ↔
      isAchievablePointwise P d (Real.log 2 * Rbits) D := by
  simp only [isAchievableBitsPointwise_iff, isAchievablePointwise_iff,
    hasPointwiseBitsRateBound_iff_hasPointwiseRateBound]

/-- Direct coding theorem in base-2 bits per symbol: whenever
`R_I(D) < ENNReal.ofReal (Real.log 2 * Rbits)`, `(Rbits, D)` is achievable in bits. -/
theorem rate_distortion_achievability_bits [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞) (Rbits : ℝ)
    (hRD : rateDistortionFunction P d D < ENNReal.ofReal (Real.log 2 * Rbits)) :
    isAchievableBitsPointwise P d Rbits D :=
  isAchievableBitsPointwise_iff_isAchievablePointwise.mpr
    (rate_distortion_achievability P d D (Real.log 2 * Rbits) hRD)

/-- Equality-rate achievability in base-2 bits per symbol: whenever `R_I(D)` is finite,
`((R_I(D)).toReal / Real.log 2, D)` is achievable in bits. -/
theorem rate_distortion_achievability_bits_at_boundary [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞)
    (hfinite : rateDistortionFunction P d D ≠ ⊤) :
    isAchievableBitsPointwise P d ((rateDistortionFunction P d D).toReal / Real.log 2) D := by
  rw [isAchievableBitsPointwise_iff_isAchievablePointwise,
    mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']
  exact rate_distortion_achievability_at_boundary P d D hfinite

/-- Non-vacuity check on `exampleBinarySource`: `R_I(0.3) > 0` since `0.3 < 0.6 = D_max`. -/
theorem exampleBinarySource_rd_pos :
    0 < rateDistortionFunction exampleBinarySource exampleBinaryDistortion
      (ENNReal.ofReal (3 / 10)) :=
  rateDistortionFunction_pos_of_lt_dMax exampleBinarySource exampleBinaryDistortion <| by
    rw [exampleBinarySource_dMax_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

/-- Non-vacuity check on `exampleBinarySource`: `(0, 0.6)` is pointwise achievable at
`D_max = 0.6`. -/
theorem exampleBinarySource_zero_rate_achievable_at_dMax :
    isAchievablePointwise exampleBinarySource exampleBinaryDistortion 0 (ENNReal.ofReal (6 / 10)) :=
  rate_distortion_zero_rate_achievable_pointwise exampleBinarySource exampleBinaryDistortion
    (ENNReal.ofReal (6 / 10))
    (rateDistortionFunction_eq_zero_of_dMax_le exampleBinarySource exampleBinaryDistortion
      (by rw [exampleBinarySource_dMax_eq]))

/-- Non-vacuity check on `exampleBinarySource`: `(H(P) + 0.1, 0.6)` is pointwise achievable. -/
theorem exampleBinarySource_achievable_at_dMax :
    isAchievablePointwise exampleBinarySource exampleBinaryDistortion
      (shannonEntropy exampleBinarySource + 1 / 10) (ENNReal.ofReal (6 / 10)) := by
  refine rate_distortion_achievability exampleBinarySource exampleBinaryDistortion
    (ENNReal.ofReal (6 / 10)) (shannonEntropy exampleBinarySource + 1 / 10) ?_
  rw [rateDistortionFunction_eq_zero_of_dMax_le exampleBinarySource exampleBinaryDistortion
    (by rw [exampleBinarySource_dMax_eq])]
  exact ENNReal.ofReal_pos.mpr
    (add_pos_of_nonneg_of_pos (shannonEntropy_nonneg exampleBinarySource) (by norm_num))

/-- Boolean Hamming single-letter distortion `d(x, y) = 1_{x ≠ y}` in `Distortion`. -/
def binaryHammingDistortion : Distortion (X := Bool) (Y := Bool) :=
  fun x y ↦ if x = y then 0 else 1

/-- Evaluation of `binaryHammingDistortion`. -/
@[simp, grind =]
lemma binaryHammingDistortion_apply (x y : Bool) :
    binaryHammingDistortion x y = if x = y then 0 else 1 := by rfl

/-- Joint non-vacuity witness on the uniform binary source with Hamming distortion at `D = 1 / 4`:
`dMin = 0`, `dMax = 1 / 2`, `0 < R_I(1 / 4) < ⊤`, and both strict-rate, boundary-rate, and
base-2 achievability hold simultaneously. -/
theorem uniformBool_hamming_nonvacuous_achievability :
    let P := PMF.uniformFintype Bool
    let D : ℝ≥0∞ := ENNReal.ofReal (1 / 4)
    dMin P binaryHammingDistortion = 0 ∧
      dMax P binaryHammingDistortion = 1 / 2 ∧
      0 < rateDistortionFunction P binaryHammingDistortion D ∧
      rateDistortionFunction P binaryHammingDistortion D ≠ ⊤ ∧
      isAchievablePointwise P binaryHammingDistortion (shannonEntropy P + 1 / 10) D ∧
      isAchievablePointwise P binaryHammingDistortion
        (rateDistortionFunction P binaryHammingDistortion D).toReal D ∧
      isAchievableBitsPointwise P binaryHammingDistortion (3 / 2) D := by
  intro P D
  have hdMin : dMin P binaryHammingDistortion = 0 := by
    rw [dMin_def, Fintype.sum_bool]
    have hs : ∀ x : Bool, sInf (Set.range fun y : Bool ↦ (binaryHammingDistortion x y : ℝ)) = 0 :=
      fun x ↦ le_antisymm
        (csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact (binaryHammingDistortion x y).2⟩
          ⟨x, by simp⟩)
        (Real.sInf_nonneg fun _ ⟨y, hy⟩ ↦ hy ▸ (binaryHammingDistortion x y).2)
    rw [hs true, hs false]
    ring
  have hdMax : dMax P binaryHammingDistortion = 1 / 2 := by
    rw [dMax_def]
    have hval : ∀ y : Bool,
        (∑ x : Bool, (P x).toReal * (binaryHammingDistortion x y : ℝ)) = 1 / 2 := fun y ↦ by
      cases y <;> simp [P]
    have hset : Set.range (fun y : Bool ↦ ∑ x : Bool,
        (P x).toReal * (binaryHammingDistortion x y : ℝ)) = {1 / 2} := by
      ext r
      simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ hval y, fun hr ↦ ⟨true, (hval true).trans hr.symm⟩⟩
    rw [hset, csInf_singleton]
  have hpos : 0 < rateDistortionFunction P binaryHammingDistortion D := by
    refine rateDistortionFunction_pos_of_lt_dMax P binaryHammingDistortion ?_
    rw [hdMax]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hfin : rateDistortionFunction P binaryHammingDistortion D ≠ ⊤ :=
    (rateDistortionFunction_ne_top_iff P binaryHammingDistortion D).mpr
      (by rw [hdMin, ENNReal.ofReal_zero]; exact bot_le)
  have hle_H :
      rateDistortionFunction P binaryHammingDistortion D ≤ ENNReal.ofReal (shannonEntropy P) :=
    rateDistortionFunction_le_shannonEntropy P binaryHammingDistortion
      (by rw [hdMin, ENNReal.ofReal_zero]; exact bot_le)
  have hach_strict :
      isAchievablePointwise P binaryHammingDistortion (shannonEntropy P + 1 / 10) D := by
    refine rate_distortion_achievability P binaryHammingDistortion D (shannonEntropy P + 1 / 10) ?_
    refine hle_H.trans_lt ((ENNReal.ofReal_lt_ofReal_iff ?_).mpr (by linarith))
    exact add_pos_of_nonneg_of_pos (shannonEntropy_nonneg P) (by norm_num)
  have hach_bnd : isAchievablePointwise P binaryHammingDistortion
      (rateDistortionFunction P binaryHammingDistortion D).toReal D :=
    rate_distortion_achievability_at_boundary P binaryHammingDistortion D hfin
  have hach_bits : isAchievableBitsPointwise P binaryHammingDistortion (3 / 2) D := by
    refine rate_distortion_achievability_bits P binaryHammingDistortion D (3 / 2) ?_
    have hcard : shannonEntropy P ≤ Real.log 2 := by
      simpa [Fintype.card_bool] using shannonEntropy_le_log_card P
    have hlt : shannonEntropy P < Real.log 2 * (3 / 2) :=
      hcard.trans_lt (by nlinarith [Real.log_pos one_lt_two])
    refine hle_H.trans_lt ((ENNReal.ofReal_lt_ofReal_iff ?_).mpr hlt)
    exact mul_pos (Real.log_pos one_lt_two) (by norm_num)
  exact ⟨hdMin, hdMax, hpos, hfin, hach_strict, hach_bnd, hach_bits⟩

end BaseTwoAndNonVacuity

end

end

end Papers.arxiv_2610_22404
