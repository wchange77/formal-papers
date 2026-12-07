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

public import Papers.arxiv_2610_22404.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Rate-Distortion Random Coding, Concentration, and Covering Bounds

Formalization of the random-coding probability estimates in Section 6.2 of `CIEIT2026.tex`:
mutual information entropy, test-channel selection below `R`, random codebook distributions,
natural-base information density, good block pairs, first-match encoder, conditional and joint
good-pair probabilities, i.i.d. Chebyshev concentration, exponential codebook size bounds,
Markov source-hit bound, change-of-measure covering bound, and average miss probability bound.

## Main declarations

- Test-channel selection: `mutualInformationEntropy`, `ENNReal.ofReal_mutualInformationEntropy`,
  `mutualInformationEntropy_inducedJoint_eq`,
  `exists_testChannel_of_rateDistortionFunction_lt_ofReal`.
- Random codebooks & encoder: `randomCodebookPMF`, `memorylessCodebookPMF`,
  `channelInfoDensityNat`, `memorylessInformationDensity`, `goodBlockPair`, `codebookEncoder`,
  `codebookCode`, `good_codebookCode_of_exists`, `blockDistortion_codebookCode_le_of_exists`.
- Good-pair concentration: `conditionalGoodBlockPairProbability`, `goodBlockPairProbability`,
  `sum_inducedJoint_mul_distortionToReal_eq`, `sum_inducedJoint_mul_channelInfoDensityNat_eq`,
  `exists_nat_one_sub_le_goodBlockPairProbability`.
- Covering & miss bounds: `exponentialCodebookSize`, `exponentialCodebookSize_pos_of_nonneg`,
  `codeRate_exponentialCodebookSize_le`, `half_exp_le_exponentialCodebookSize`,
  `codewordHitProbability`, `codebookMissProbability`, `codebookMissProbability_eq_pow`,
  `averageCodebookMissProbability`, `averageCodebookMissProbability_eq_sum_codebookMissProbability`,
  `one_sub_two_mul_le_codewordHitProbability_conditionalGood`,
  `codebookMissProbability_le_exp_neg_quarter_exp_rateGap_of_conditionalGood`,
  `averageCodebookMissProbability_le_two_mul_add_exp_neg_quarter_exp_rateGap`.

## Source correspondence

From `CIEIT2026.tex` (`arXiv:2610.22404v1`), Section 6.2: test-channel selection
(`exists_testChannel_of_rateDistortionFunction_lt_ofReal`), random codebook and encoder
(`randomCodebookPMF`, `memorylessCodebookPMF`, `goodBlockPair`, `codebookEncoder`, `codebookCode`),
Chebyshev estimate (`exists_nat_one_sub_le_goodBlockPairProbability`), Markov source bound
(`one_sub_two_mul_le_codewordHitProbability_conditionalGood`), covering bound
(`codebookMissProbability_le_exp_neg_quarter_exp_rateGap_of_conditionalGood`), and average miss
bound (`averageCodebookMissProbability_le_two_mul_add_exp_neg_quarter_exp_rateGap`).

## Formalization Notes

None.
-/

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2610_22404

public section

noncomputable section

/-! ### Real-valued mutual information and test-channel selection -/

section MutualInformationAndTestChannel

variable {X Y : Type*}

/-- Real-valued mutual information `(mutualInformation P_XY).toReal` of a joint distribution. -/
def mutualInformationEntropy (P_XY : PMF (X × Y)) : ℝ := (mutualInformation P_XY).toReal

/-- Definitional unfolding of `mutualInformationEntropy`. -/
lemma mutualInformationEntropy_def (P_XY : PMF (X × Y)) :
    mutualInformationEntropy P_XY = (mutualInformation P_XY).toReal := by rfl

/-- Nonnegativity of `mutualInformationEntropy P_XY`. -/
theorem mutualInformationEntropy_nonneg (P_XY : PMF (X × Y)) : 0 ≤ mutualInformationEntropy P_XY :=
  mutualInformationEntropy_def P_XY ▸ ENNReal.toReal_nonneg

/-- On finite alphabets `X` and `Y`, `ENNReal.ofReal (mutualInformationEntropy P_XY)` recovers
`mutualInformation P_XY`. -/
theorem ENNReal.ofReal_mutualInformationEntropy [Finite X] [Finite Y] (P_XY : PMF (X × Y)) :
    ENNReal.ofReal (mutualInformationEntropy P_XY) = mutualInformation P_XY :=
  mutualInformationEntropy_def P_XY ▸ ENNReal.ofReal_toReal (mutualInformation_ne_top P_XY)

/-- On finite alphabets, `mutualInformationEntropy (inducedJoint P W)` equals
`InformationTheory.channelMutualInfoNat P W`. -/
theorem mutualInformationEntropy_inducedJoint_eq [Fintype X] [Fintype Y]
    (P : PMF X) (W : X → PMF Y) :
    mutualInformationEntropy (inducedJoint P W) = InformationTheory.channelMutualInfoNat P W := by
  rw [mutualInformationEntropy_def, mutualInformation_inducedJoint_eq_ofReal,
    ENNReal.toReal_ofReal (InformationTheory.channelMutualInfoNat_nonneg P W)]

/-- Whenever `rateDistortionFunction P d D < ENNReal.ofReal R` on finite alphabets, there exists a
feasible test channel `W` with `expectedDistortionSingle P W d ≤ D` and
`mutualInformationEntropy (inducedJoint P W) < R`. -/
theorem exists_testChannel_of_rateDistortionFunction_lt_ofReal [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞) (R : ℝ)
    (hR : rateDistortionFunction P d D < ENNReal.ofReal R) :
    ∃ W : X → PMF Y,
      expectedDistortionSingle P W d ≤ D ∧ mutualInformationEntropy (inducedJoint P W) < R := by
  obtain ⟨W, hWd, hWmi⟩ := rateDistortionFunction_attained P d (hR.trans_le le_top).ne
  have hmi_lt : mutualInformation (inducedJoint P W) < ENNReal.ofReal R := hWmi.symm ▸ hR
  have hR_pos : 0 < R := ENNReal.ofReal_pos.mp (bot_le.trans_lt hmi_lt)
  refine ⟨W, hWd, ?_⟩
  rw [mutualInformationEntropy_def, ← ENNReal.toReal_ofReal hR_pos.le]
  exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hmi_lt

end MutualInformationAndTestChannel

/-! ### Random codebook distributions, information density, and encoder -/

section RandomCodebookAndEncoder

variable {X Y : Type*}

/-- Random codebook distribution sampling `M` independent codewords from `Q : PMF (Yblock n Y)`.
-/
def randomCodebookPMF (M n : ℕ) (Q : PMF (Yblock n Y)) : PMF (Index M → Yblock n Y) :=
  iidBlockPMF M Q

/-- Definitional unfolding of `randomCodebookPMF`. -/
lemma randomCodebookPMF_def (M n : ℕ) (Q : PMF (Yblock n Y)) :
    randomCodebookPMF M n Q = iidBlockPMF M Q := by rfl

/-- Pointwise evaluation of `randomCodebookPMF`. -/
@[simp, grind =]
theorem randomCodebookPMF_apply (M n : ℕ) (Q : PMF (Yblock n Y)) (c : Index M → Yblock n Y) :
    randomCodebookPMF M n Q c = probBlock M Q c :=
  randomCodebookPMF_def M n Q ▸ iidBlockPMF_apply M Q c

/-- Memoryless random codebook distribution drawing `M` i.i.d. length-`n` codewords from the
induced output marginal `P.bind W`. -/
def memorylessCodebookPMF (M n : ℕ) (P : PMF X) (W : X → PMF Y) :
    PMF (Index M → Yblock n Y) :=
  randomCodebookPMF M n (iidBlockPMF n (P.bind W))

/-- Definitional unfolding of `memorylessCodebookPMF`. -/
lemma memorylessCodebookPMF_def (M n : ℕ) (P : PMF X) (W : X → PMF Y) :
    memorylessCodebookPMF M n P W = randomCodebookPMF M n (iidBlockPMF n (P.bind W)) := by rfl

/-- Pointwise evaluation of `memorylessCodebookPMF`. -/
@[simp, grind =]
theorem memorylessCodebookPMF_apply (M n : ℕ) (P : PMF X) (W : X → PMF Y)
    (c : Index M → Yblock n Y) :
    memorylessCodebookPMF M n P W c = ∏ j : Index M, ∏ i : Fin n, (P.bind W) (c j i) := by
  rw [memorylessCodebookPMF_def, randomCodebookPMF_apply, probBlock_def]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [iidBlockPMF_apply, probBlock_def]

/-- Single-letter natural-base information density $\log(W(y \mid x) / (P W)(y))$ on `X × Y`. -/
def channelInfoDensityNat (P : PMF X) (W : X → PMF Y) (z : X × Y) : ℝ :=
  Real.log ((W z.1 z.2).toReal / (P.bind W z.2).toReal)

/-- Definitional unfolding of `channelInfoDensityNat`. -/
lemma channelInfoDensityNat_def (P : PMF X) (W : X → PMF Y) (z : X × Y) :
    channelInfoDensityNat P W z = Real.log ((W z.1 z.2).toReal / (P.bind W z.2).toReal) := by rfl

/-- Block natural-base information density $\sum_{i=0}^{n-1} \imath_{P,W}(x_i, y_i)$. -/
def memorylessInformationDensity (n : ℕ) (P : PMF X) (W : X → PMF Y)
    (z : Xblock n X × Yblock n Y) : ℝ :=
  ∑ i : Fin n, channelInfoDensityNat P W (z.1 i, z.2 i)

/-- Definitional unfolding of `memorylessInformationDensity`. -/
lemma memorylessInformationDensity_def (n : ℕ) (P : PMF X) (W : X → PMF Y)
    (z : Xblock n X × Yblock n Y) :
    memorylessInformationDensity n P W z =
      ∑ i : Fin n, channelInfoDensityNat P W (z.1 i, z.2 i) := by rfl

/-- Joint typicality/goodness predicate for a block pair `(x, y)` requiring average distortion at
most `distortionThreshold` and block information density at most `informationThreshold`. -/
def goodBlockPair (n : ℕ) (hn : 0 < n) (P : PMF X) (W : X → PMF Y)
    (d : Distortion (X := X) (Y := Y)) (distortionThreshold : ℝ≥0∞)
    (informationThreshold : ℝ) (x : Xblock n X) (y : Yblock n Y) : Prop :=
  blockDistortion n hn d x y ≤ distortionThreshold ∧
    memorylessInformationDensity n P W (x, y) ≤ informationThreshold

/-- Characterization of `goodBlockPair`. -/
@[simp, grind =]
theorem goodBlockPair_iff (n : ℕ) (hn : 0 < n) (P : PMF X) (W : X → PMF Y)
    (d : Distortion (X := X) (Y := Y)) (distortionThreshold : ℝ≥0∞)
    (informationThreshold : ℝ) (x : Xblock n X) (y : Yblock n Y) :
    goodBlockPair n hn P W d distortionThreshold informationThreshold x y ↔
      blockDistortion n hn d x y ≤ distortionThreshold ∧
        memorylessInformationDensity n P W (x, y) ≤ informationThreshold := by
  exact Iff.rfl

/-- First-match encoder returning the smallest index `j` with `good x (codebook j)`, or `0` if
none exists. -/
def codebookEncoder (n M : ℕ) (hM : 0 < M) (codebook : Index M → Yblock n Y)
    (good : Xblock n X → Yblock n Y → Prop) : Xblock n X → Index M := by
  classical
  exact fun x ↦ if h : ∃ j : Index M, good x (codebook j) then
    Fin.find (fun j ↦ good x (codebook j)) h else ⟨0, hM⟩

/-- Deterministic `(n, M)` rate-distortion code formed by `codebookEncoder` and `codebook`. -/
def codebookCode (n M : ℕ) (hM : 0 < M) (codebook : Index M → Yblock n Y)
    (good : Xblock n X → Yblock n Y → Prop) : RateDistortionCode X Y n M where
  encoder := codebookEncoder n M hM codebook good
  decoder := codebook

/-- Encoder field of `codebookCode`. -/
@[simp]
theorem codebookCode_encoder (n M : ℕ) (hM : 0 < M) (codebook : Index M → Yblock n Y)
    (good : Xblock n X → Yblock n Y → Prop) :
    (codebookCode n M hM codebook good).encoder = codebookEncoder n M hM codebook good := by rfl

/-- Decoder field of `codebookCode`. -/
@[simp]
theorem codebookCode_decoder (n M : ℕ) (hM : 0 < M) (codebook : Index M → Yblock n Y)
    (good : Xblock n X → Yblock n Y → Prop) :
    (codebookCode n M hM codebook good).decoder = codebook := by rfl

/-- Whenever `codebook` contains a good codeword for `x`, `codebookEncoder` selects an index
whose codeword satisfies `good x`. -/
theorem good_codebookEncoder_of_exists (n M : ℕ) (hM : 0 < M)
    (codebook : Index M → Yblock n Y) (good : Xblock n X → Yblock n Y → Prop)
    (x : Xblock n X) (h : ∃ j : Index M, good x (codebook j)) :
    good x (codebook (codebookEncoder n M hM codebook good x)) := by
  classical
  unfold codebookEncoder; split_ifs; exact Fin.find_spec h

/-- Whenever no codeword in `codebook` satisfies `good x`, `codebookEncoder` returns index `0`. -/
theorem codebookEncoder_eq_zero_of_not_exists (n M : ℕ) (hM : 0 < M)
    (codebook : Index M → Yblock n Y) (good : Xblock n X → Yblock n Y → Prop)
    (x : Xblock n X) (h : ¬ ∃ j : Index M, good x (codebook j)) :
    codebookEncoder n M hM codebook good x = ⟨0, hM⟩ := by
  classical
  unfold codebookEncoder; simp [h]

/-- Whenever `codebook` contains a good codeword for `x`, the decoded codeword of `codebookCode`
satisfies `good x`. -/
theorem good_codebookCode_of_exists (n M : ℕ) (hM : 0 < M)
    (codebook : Index M → Yblock n Y) (good : Xblock n X → Yblock n Y → Prop)
    (x : Xblock n X) (h : ∃ j : Index M, good x (codebook j)) :
    good x ((codebookCode n M hM codebook good).decoder
      ((codebookCode n M hM codebook good).encoder x)) :=
  good_codebookEncoder_of_exists n M hM codebook good x h

/-- Whenever `codebook` contains a codeword forming a `goodBlockPair` with `x`, `codebookCode`
achieves block distortion at most `distortionThreshold`. -/
theorem blockDistortion_codebookCode_le_of_exists (n M : ℕ) (hn : 0 < n) (hM : 0 < M)
    (P : PMF X) (W : X → PMF Y) (d : Distortion (X := X) (Y := Y))
    (distortionThreshold : ℝ≥0∞) (informationThreshold : ℝ)
    (codebook : Index M → Yblock n Y) (x : Xblock n X)
    (h : ∃ j : Index M,
      goodBlockPair n hn P W d distortionThreshold informationThreshold x (codebook j)) :
    blockDistortion n hn d x ((codebookCode n M hM codebook
      (goodBlockPair n hn P W d distortionThreshold informationThreshold)).decoder
      ((codebookCode n M hM codebook
        (goodBlockPair n hn P W d distortionThreshold informationThreshold)).encoder x)) ≤
      distortionThreshold :=
  (good_codebookCode_of_exists n M hM codebook
    (goodBlockPair n hn P W d distortionThreshold informationThreshold) x h).1

end RandomCodebookAndEncoder

/-! ### Good-pair probabilities and Chebyshev concentration -/

section GoodPairConcentration

variable {X Y : Type*}

/-- Conditional probability under `W^⊗n(· ∣ x)` that `(x, Y^n)` is a `goodBlockPair`. -/
def conditionalGoodBlockPairProbability (n : ℕ) (hn : 0 < n) (P : PMF X) (W : X → PMF Y)
    (d : Distortion (X := X) (Y := Y)) (distortionThreshold : ℝ≥0∞)
    (informationThreshold : ℝ) (x : Xblock n X) : ℝ≥0∞ :=
  ∑' y : Yblock n Y,
    {y | goodBlockPair n hn P W d distortionThreshold informationThreshold x y}.indicator
      (PMF.pi (fun i ↦ W (x i))) y

/-- Definitional unfolding of `conditionalGoodBlockPairProbability`. -/
lemma conditionalGoodBlockPairProbability_def (n : ℕ) (hn : 0 < n) (P : PMF X)
    (W : X → PMF Y) (d : Distortion (X := X) (Y := Y)) (distortionThreshold : ℝ≥0∞)
    (informationThreshold : ℝ) (x : Xblock n X) :
    conditionalGoodBlockPairProbability n hn P W d distortionThreshold informationThreshold x =
      ∑' y : Yblock n Y,
        {y | goodBlockPair n hn P W d distortionThreshold informationThreshold x y}.indicator
          (PMF.pi (fun i ↦ W (x i))) y := by rfl

/-- Upper bound `conditionalGoodBlockPairProbability ≤ 1`. -/
theorem conditionalGoodBlockPairProbability_le_one (n : ℕ) (hn : 0 < n) (P : PMF X)
    (W : X → PMF Y) (d : Distortion (X := X) (Y := Y)) (distortionThreshold : ℝ≥0∞)
    (informationThreshold : ℝ) (x : Xblock n X) :
    conditionalGoodBlockPairProbability n hn P W d distortionThreshold informationThreshold x ≤
      1 := by
  rw [conditionalGoodBlockPairProbability_def]
  exact (tsum_le_tsum fun y ↦ Set.indicator_le_self _ _ y).trans_eq (PMF.pi _).tsum_coe

/-- Joint probability under `P^⊗n × W^⊗n` that `(X^n, Y^n)` is a `goodBlockPair`. -/
def goodBlockPairProbability (n : ℕ) (hn : 0 < n) (P : PMF X) (W : X → PMF Y)
    (d : Distortion (X := X) (Y := Y)) (distortionThreshold : ℝ≥0∞)
    (informationThreshold : ℝ) : ℝ≥0∞ :=
  ∑' x : Xblock n X, iidBlockPMF n P x *
    conditionalGoodBlockPairProbability n hn P W d distortionThreshold informationThreshold x

/-- Definitional unfolding of `goodBlockPairProbability`. -/
lemma goodBlockPairProbability_def (n : ℕ) (hn : 0 < n) (P : PMF X) (W : X → PMF Y)
    (d : Distortion (X := X) (Y := Y)) (distortionThreshold : ℝ≥0∞)
    (informationThreshold : ℝ) :
    goodBlockPairProbability n hn P W d distortionThreshold informationThreshold =
      ∑' x : Xblock n X, iidBlockPMF n P x *
        conditionalGoodBlockPairProbability n hn P W d distortionThreshold informationThreshold x :=
  by rfl

private def prodPiEquiv (n : ℕ) (A B : Type*) : ((Fin n → A) × (Fin n → B)) ≃ (Fin n → A × B) :=
  { toFun := fun z i ↦ (z.1 i, z.2 i), invFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2),
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private lemma piSplit_toReal {ι α : Type*} [Fintype ι] [DecidableEq ι] (μ : PMF α) (i : ι)
    (a : α) (rest : {k // k ≠ i} → α) :
    (PMF.pi (fun _ : ι ↦ μ) ((Equiv.piSplitAt i (fun _ ↦ α)).symm (a, rest))).toReal =
      (μ a).toReal * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    show eqv (a, rest) i = a by simp [eqv]]
  congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
      invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]
  exact Finset.prod_congr rfl fun k _ ↦ by
    change (μ (eqv (a, rest) k.1)).toReal = (μ (rest k)).toReal
    rw [show eqv (a, rest) k.1 = rest k by simp [eqv, k.2]]

private lemma sum_pi_eval_mul {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : PMF α) (g : α → ℝ) (i : ι) :
    (∑ w : ι → α, (PMF.pi (fun _ : ι ↦ μ) w).toReal * g (w i)) =
      ∑ a : α, (μ a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i (fun _ : ι ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (rest : {k : ι // k ≠ i} → α),
      (PMF.pi (fun _ : ι ↦ μ) (eqv (a, rest))).toReal * g (eqv (a, rest) i) =
        ((μ a).toReal * g a) * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal :=
    fun a rest ↦ by
      rw [show eqv (a, rest) i = a by simp [eqv], piSplit_toReal μ i a rest]; ring
  simp_rw [hterm, ← Finset.mul_sum,
    (PMF.pi (fun _ : {k : ι // k ≠ i} ↦ μ)).sum_toReal_eq_one, mul_one]

private lemma sum_pi_pair_mul {α : Type*} [Fintype α] {n : ℕ} (μ : PMF α) {m m' : Fin n}
    (hne : m' ≠ m) (G : α → α → ℝ) :
    (∑ c : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) c).toReal * G (c m) (c m')) =
      ∑ a : α, ∑ b : α, (μ a).toReal * (μ b).toReal * G a b := by
  let eqv1 := (Equiv.piSplitAt m (fun _ : Fin n ↦ α)).symm
  let j₀ : {j : Fin n // j ≠ m} := ⟨m', hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ (a : α) (rest : {j : Fin n // j ≠ m} → α),
      (PMF.pi (fun _ : Fin n ↦ μ) (eqv1 (a, rest))).toReal *
          G (eqv1 (a, rest) m) (eqv1 (a, rest) m') =
        (μ a).toReal *
          ((PMF.pi (fun _ : {j // j ≠ m} ↦ μ) rest).toReal * G a (rest j₀)) :=
    fun a rest ↦ by
      rw [show eqv1 (a, rest) m = a by simp [eqv1],
        show eqv1 (a, rest) m' = rest j₀ by simp [eqv1, j₀, hne], piSplit_toReal μ m a rest]
      ring
  simp_rw [hs1, ← Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sum_pi_eval_mul μ (G a) j₀, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma sum_pi_centered_sq {α : Type*} [Fintype α] (n : ℕ) (μ : PMF α) {g : α → ℝ}
    (hmean : ∑ a : α, (μ a).toReal * g a = 0) :
    (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (∑ i : Fin n, g (w i)) ^ 2) =
      (n : ℝ) * ∑ a : α, (μ a).toReal * (g a) ^ 2 := by
  have hexp : ∀ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal *
      (∑ i : Fin n, g (w i)) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j)) :=
    fun w ↦ by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]; rw [Finset.sum_comm]
  have houter : ∀ i : Fin n, (∑ w : Fin n → α, ∑ j : Fin n,
      (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j))) =
      ∑ a : α, (μ a).toReal * (g a) ^ 2 := fun i ↦ by
    rw [Finset.sum_comm]
    have hpair : ∀ j : Fin n,
        (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j))) =
          if j = i then ∑ a : α, (μ a).toReal * (g a) ^ 2 else 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte, ← sq]; exact sum_pi_eval_mul μ (fun a ↦ (g a) ^ 2) j
      · simp only [hji, ↓reduceIte]; rw [sum_pi_pair_mul μ hji (fun a b ↦ g a * g b)]
        have hfac : ∀ a : α, (∑ b : α, (μ a).toReal * (μ b).toReal * (g a * g b)) =
            ((μ a).toReal * g a) * ∑ b : α, (μ b).toReal * g b := fun a ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
        simp_rw [hfac, ← Finset.sum_mul, hmean, zero_mul]
    simp_rw [hpair]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [houter]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma sum_pi_upper_tail_chebyshev {α : Type*} [Fintype α] {n : ℕ} (hn : 0 < n)
    (μ : PMF α) (f : α → ℝ) {ε : ℝ} (hε : 0 < ε) :
    let m : ℝ := ∑ a : α, (μ a).toReal * f a
    let v : ℝ := ∑ a : α, (μ a).toReal * (f a - m) ^ 2
    (∑ w : Fin n → α, if (n : ℝ) * (m + ε) < ∑ i : Fin n, f (w i) then
      (PMF.pi (fun _ : Fin n ↦ μ) w).toReal else 0) ≤ v / ((n : ℝ) * ε ^ 2) := by
  intro m v; classical
  let g : α → ℝ := fun a ↦ f a - m
  have hg_mean : ∑ a : α, (μ a).toReal * g a = 0 := by
    dsimp [g, m]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      μ.sum_toReal_eq_one, one_mul, sub_self]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpoint : ∀ w : Fin n → α,
      (if (n : ℝ) * (m + ε) < ∑ i : Fin n, f (w i) then
        (PMF.pi (fun _ : Fin n ↦ μ) w).toReal else 0) * ((n : ℝ) * ε) ^ 2 ≤
        (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (∑ i : Fin n, g (w i)) ^ 2 := fun w ↦ by
    by_cases hlt : (n : ℝ) * (m + ε) < ∑ i : Fin n, f (w i)
    · have hdiff : (n : ℝ) * ε ≤ ∑ i : Fin n, g (w i) := by
        dsimp [g]; simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; linarith
      simp only [hlt, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left
        (by nlinarith [mul_self_le_mul_self (mul_pos hn_pos hε).le hdiff]) ENNReal.toReal_nonneg
    · simp only [hlt, ↓reduceIte, zero_mul]; exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hsum := (Finset.sum_le_sum fun w _ ↦ hpoint w).trans_eq (sum_pi_centered_sq n μ hg_mean)
  rw [← Finset.sum_mul] at hsum; rw [le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos hε))]; nlinarith

/-- Single-letter expectation of `distortionToReal d` under `inducedJoint P W` equals
`(expectedDistortionSingle P W d).toReal`. -/
theorem sum_inducedJoint_mul_distortionToReal_eq [Fintype X] [Fintype Y]
    (P : PMF X) (W : X → PMF Y) (d : Distortion (X := X) (Y := Y)) :
    (∑ z : X × Y, (inducedJoint P W z).toReal * distortionToReal d z.1 z.2) =
      (expectedDistortionSingle P W d).toReal := by
  have hd_nn : ∀ x y, 0 ≤ distortionToReal d x y := fun x y ↦ by
    rw [distortionToReal_apply]; exact (d x y).2
  rw [expectedDistortionSingle_eq_ofReal,
    ENNReal.toReal_ofReal (InformationTheory.expectedDistortion_nonneg P W hd_nn),
    InformationTheory.expectedDistortion_eq_sum_channelJointPMF, inducedJoint_def]

/-- Single-letter expectation of `channelInfoDensityNat P W` under `inducedJoint P W` equals
`mutualInformationEntropy (inducedJoint P W)`. -/
theorem sum_inducedJoint_mul_channelInfoDensityNat_eq [Fintype X] [Fintype Y]
    (P : PMF X) (W : X → PMF Y) :
    (∑ z : X × Y, (inducedJoint P W z).toReal * channelInfoDensityNat P W z) =
      mutualInformationEntropy (inducedJoint P W) := by
  rw [mutualInformationEntropy_inducedJoint_eq, InformationTheory.channelMutualInfoNat_def,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
    rw [inducedJoint_apply, ENNReal.toReal_mul, channelInfoDensityNat_def]; rfl

private lemma chebyshev_tail_le_half_delta {α : Type*} [Fintype α] {n : ℕ} (hn : 0 < n)
    (μ : PMF α) (f : α → ℝ) {ε v w δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hw : 0 ≤ w)
    (hv : v = ∑ a : α, (μ a).toReal * (f a - ∑ b : α, (μ b).toReal * f b) ^ 2)
    (hN : (v / ε ^ 2 + w) * (2 / δ) < (n : ℝ)) :
    (∑ u : Fin n → α, if (n : ℝ) * ((∑ a : α, (μ a).toReal * f a) + ε) < ∑ i : Fin n, f (u i)
      then (PMF.pi (fun _ : Fin n ↦ μ) u).toReal else 0) ≤ δ / 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  refine (sum_pi_upper_tail_chebyshev hn μ f hε).trans ?_
  rw [← hv, div_le_iff₀ (mul_pos hn_pos (sq_pos_of_pos hε))]
  have hv_bound : v / ε ^ 2 * (2 / δ) ≤ n := by nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hδ]
  have hmul := mul_le_mul_of_nonneg_right hv_bound (mul_nonneg (sq_pos_of_pos hε).le hδ.le)
  have heq1 : v / ε ^ 2 * (2 / δ) * (ε ^ 2 * δ) = 2 * v := by field_simp [hε.ne', hδ.ne']
  have heq2 : (n : ℝ) * (ε ^ 2 * δ) = 2 * ((n : ℝ) * (δ / 2) * ε ^ 2) := by ring
  linarith

/-- Asymptotic Chebyshev concentration: for any positive distortion slack `εd`, positive
information slack `εi`, and `δ > 0`, `goodBlockPairProbability` is at least `1 - ENNReal.ofReal δ`
for all sufficiently large blocklengths `n`. -/
theorem exists_nat_one_sub_le_goodBlockPairProbability [Fintype X] [Fintype Y]
    (P : PMF X) (W : X → PMF Y) (d : Distortion (X := X) (Y := Y))
    (distortionThreshold : ℝ≥0∞) (informationThreshold : ℕ → ℝ) (εd εi δ : ℝ)
    (hεd : 0 < εd) (hεi : 0 < εi) (hδ : 0 < δ) (hdistortionThreshold : distortionThreshold ≠ ⊤)
    (hdistortionSlack : (expectedDistortionSingle P W d).toReal + εd ≤ distortionThreshold.toReal)
    (hinformationSlack : ∀ n : ℕ,
      (n : ℝ) * (mutualInformationEntropy (inducedJoint P W) + εi) ≤ informationThreshold n) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ hn : 0 < n,
      1 - ENNReal.ofReal δ ≤
        goodBlockPairProbability n hn P W d distortionThreshold (informationThreshold n) := by
  classical
  let J := inducedJoint P W; let fd : X × Y → ℝ := fun z ↦ distortionToReal d z.1 z.2
  let fi := channelInfoDensityNat P W; let md : ℝ := ∑ z : X × Y, (J z).toReal * fd z
  let mi : ℝ := ∑ z : X × Y, (J z).toReal * fi z
  let vd : ℝ := ∑ z : X × Y, (J z).toReal * (fd z - md) ^ 2
  let vi : ℝ := ∑ z : X × Y, (J z).toReal * (fi z - mi) ^ 2
  have hmd : md = (expectedDistortionSingle P W d).toReal :=
    sum_inducedJoint_mul_distortionToReal_eq P W d
  have hmi : mi = mutualInformationEntropy (inducedJoint P W) :=
    sum_inducedJoint_mul_channelInfoDensityNat_eq P W
  have hvd_nn : 0 ≤ vd := Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hvi_nn : 0 ≤ vi := Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 ((vd / εd ^ 2 + vi / εi ^ 2) * (2 / δ)))
  have hN_pos : 0 < N := by
    by_contra hN0; rw [Nat.eq_zero_of_not_pos hN0, Nat.cast_zero] at hN
    exact absurd hN (not_lt_of_ge (le_max_left _ _))
  refine ⟨N, hN_pos, fun n hn_ge hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_gt : (vd / εd ^ 2 + vi / εi ^ 2) * (2 / δ) < n :=
    (le_max_right 0 _).trans_lt (hN.trans_le (by exact_mod_cast hn_ge))
  let Jₙ : PMF (Fin n → X × Y) := PMF.pi fun _ : Fin n ↦ J
  have htail_d := chebyshev_tail_le_half_delta hn J fd hεd hδ
    (div_nonneg hvi_nn (sq_pos_of_pos hεi).le) rfl hn_gt
  have htail_i := chebyshev_tail_le_half_delta hn J fi hεi hδ
    (div_nonneg hvd_nn (sq_pos_of_pos hεd).le) rfl (by linarith)
  let goodW : (Fin n → X × Y) → Prop := fun w ↦ goodBlockPair n hn P W d distortionThreshold
    (informationThreshold n) (fun i ↦ (w i).1) (fun i ↦ (w i).2)
  have hgood_of_bounds : ∀ w : Fin n → X × Y, ∑ i : Fin n, fd (w i) ≤ (n : ℝ) * (md + εd) →
      ∑ i : Fin n, fi (w i) ≤ (n : ℝ) * (mi + εi) → goodW w := fun w hwd hwi ↦ by
    refine ⟨?_, hwi.trans (hmi ▸ hinformationSlack n)⟩
    rw [← ENNReal.ofReal_toReal (blockDistortion_ne_top n hn d _ _),
      ← ENNReal.ofReal_toReal hdistortionThreshold]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [toReal_blockDistortion, div_le_iff₀ hn_pos]
    calc ∑ i : Fin n, (d (w i).1 (w i).2 : ℝ)
        = ∑ i : Fin n, fd (w i) :=
          Finset.sum_congr rfl fun i _ ↦ (distortionToReal_apply d _ _).symm
      _ ≤ (n : ℝ) * (md + εd) := hwd
      _ ≤ (n : ℝ) * distortionThreshold.toReal :=
          mul_le_mul_of_nonneg_left (hmd ▸ hdistortionSlack) hn_pos.le
      _ = distortionThreshold.toReal * (n : ℝ) := mul_comm _ _
  have hbad_le : ∀ w : Fin n → X × Y, (if ¬ goodW w then (Jₙ w).toReal else 0) ≤
      (if (n : ℝ) * (md + εd) < ∑ i : Fin n, fd (w i) then (Jₙ w).toReal else 0) +
        (if (n : ℝ) * (mi + εi) < ∑ i : Fin n, fi (w i) then (Jₙ w).toReal else 0) := fun w ↦ by
    by_cases hg : goodW w
    · simp only [hg, not_true_eq_false, ↓reduceIte]
      exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
    · simp only [hg, not_false_eq_true, ↓reduceIte]
      by_cases h1 : (n : ℝ) * (md + εd) < ∑ i : Fin n, fd (w i)
      · simp only [h1, ↓reduceIte]; exact le_add_of_nonneg_right (by split_ifs <;> positivity)
      · have h2 : (n : ℝ) * (mi + εi) < ∑ i : Fin n, fi (w i) :=
          by_contra fun h2' ↦ hg (hgood_of_bounds w (not_lt.mp h1) (not_lt.mp h2'))
        simp only [h1, h2, ↓reduceIte, zero_add, le_refl]
  have hprob_eq : goodBlockPairProbability n hn P W d distortionThreshold (informationThreshold n) =
      ENNReal.ofReal (∑ w : Fin n → X × Y, if goodW w then (Jₙ w).toReal else 0) := by
    rw [goodBlockPairProbability_def, tsum_fintype]
    have hrow : ∀ x : Xblock n X, iidBlockPMF n P x * conditionalGoodBlockPairProbability n hn P W d
        distortionThreshold (informationThreshold n) x = ∑ y : Yblock n Y,
        if goodBlockPair n hn P W d distortionThreshold (informationThreshold n) x y then
          iidBlockPMF n P x * PMF.pi (fun i ↦ W (x i)) y else 0 := fun x ↦ by
      rw [conditionalGoodBlockPairProbability_def, tsum_fintype, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by
        by_cases hy : goodBlockPair n hn P W d distortionThreshold (informationThreshold n) x y
        · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hy, ↓reduceIte]
        · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hy, ↓reduceIte, mul_zero]
    simp_rw [hrow, ← Fintype.sum_prod_type', ← (prodPiEquiv n X Y).symm.sum_comp]
    rw [ENNReal.ofReal_sum_of_nonneg fun w _ ↦ by split_ifs <;> positivity]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    dsimp only [prodPiEquiv, Equiv.coe_fn_symm_mk, goodW]
    have hprod : iidBlockPMF n P (fun i ↦ (w i).1) *
        PMF.pi (fun i ↦ W (w i).1) (fun i ↦ (w i).2) = Jₙ w := by
      rw [iidBlockPMF_apply, probBlock_def, PMF.pi_apply, PMF.pi_apply, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ (inducedJoint_apply P W (w i).1 (w i).2).symm
    by_cases hg : goodBlockPair n hn P W d distortionThreshold (informationThreshold n)
        (fun i ↦ (w i).1) (fun i ↦ (w i).2)
    · simp only [hg, ↓reduceIte, hprod, ENNReal.ofReal_toReal (Jₙ.apply_ne_top w)]
    · simp only [hg, ↓reduceIte, ENNReal.ofReal_zero]
  have hcomp : (∑ w : Fin n → X × Y, if goodW w then (Jₙ w).toReal else 0) +
      (∑ w : Fin n → X × Y, if ¬ goodW w then (Jₙ w).toReal else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun w _ ↦ by by_cases hg : goodW w <;> simp [hg]).trans
      Jₙ.sum_toReal_eq_one
  have hbad_sum : (∑ w : Fin n → X × Y, if ¬ goodW w then (Jₙ w).toReal else 0) ≤ δ :=
    (Finset.sum_le_sum fun w _ ↦ hbad_le w).trans <| by
      rw [Finset.sum_add_distrib]; exact (add_le_add htail_d htail_i).trans_eq (add_halves δ)
  rw [hprob_eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hδ.le]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end GoodPairConcentration

/-! ### Covering, change-of-measure, and average codebook miss bounds -/

section CoveringAndMissProbability

variable {X Y : Type*}

/-- Exponential codebook size $\lfloor e^{n R} \rfloor$ for blocklength `n` and rate `R`. -/
def exponentialCodebookSize (n : ℕ) (rate : ℝ) : ℕ := Nat.floor (Real.exp ((n : ℝ) * rate))

/-- Definitional unfolding of `exponentialCodebookSize`. -/
lemma exponentialCodebookSize_def (n : ℕ) (rate : ℝ) :
    exponentialCodebookSize n rate = Nat.floor (Real.exp ((n : ℝ) * rate)) := by rfl

/-- Positivity of `exponentialCodebookSize n rate` whenever `0 ≤ rate`. -/
theorem exponentialCodebookSize_pos_of_nonneg (n : ℕ) {rate : ℝ} (hrate : 0 ≤ rate) :
    0 < exponentialCodebookSize n rate := by
  rw [exponentialCodebookSize_def, Nat.floor_pos, Real.one_le_exp_iff]
  exact mul_nonneg (Nat.cast_nonneg n) hrate

/-- The code rate of `exponentialCodebookSize n rate` is at most `rate` when `0 < n` and
`0 ≤ rate`. -/
theorem codeRate_exponentialCodebookSize_le (n : ℕ) (hn : 0 < n) {rate : ℝ} (hrate : 0 ≤ rate) :
    codeRate n (exponentialCodebookSize n rate) hn ≤ rate := by
  have hpos : (0 : ℝ) < exponentialCodebookSize n rate := by
    exact_mod_cast exponentialCodebookSize_pos_of_nonneg n hrate
  have hle : (exponentialCodebookSize n rate : ℝ) ≤ Real.exp ((n : ℝ) * rate) :=
    exponentialCodebookSize_def n rate ▸ Nat.floor_le (Real.exp_pos _).le
  have hlog : Real.log (exponentialCodebookSize n rate : ℝ) ≤ (n : ℝ) * rate := by
    simpa [Real.log_exp] using Real.log_le_log hpos hle
  rw [codeRate_def, div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)]; linarith

/-- Whenever `2 ≤ Real.exp (n * rate)`, `Real.exp (n * rate) / 2 ≤ exponentialCodebookSize n rate`.
-/
theorem half_exp_le_exponentialCodebookSize (n : ℕ) (rate : ℝ)
    (hlarge : 2 ≤ Real.exp ((n : ℝ) * rate)) :
    Real.exp ((n : ℝ) * rate) / 2 ≤ (exponentialCodebookSize n rate : ℝ) := by
  rw [exponentialCodebookSize_def]
  have hlt := Nat.lt_floor_add_one (Real.exp ((n : ℝ) * rate)); linarith

/-- Single-draw probability `∑' y, if good y then Q y else 0` under `Q : PMF α`. -/
def codewordHitProbability {α : Type*} (Q : PMF α) (good : α → Prop) : ℝ≥0∞ :=
  ∑' y : α, {y | good y}.indicator Q y

/-- Definitional unfolding of `codewordHitProbability`. -/
lemma codewordHitProbability_def {α : Type*} (Q : PMF α) (good : α → Prop) :
    codewordHitProbability Q good = ∑' y : α, {y | good y}.indicator Q y := by rfl

/-- Upper bound `codewordHitProbability Q good ≤ 1`. -/
theorem codewordHitProbability_le_one {α : Type*} (Q : PMF α) (good : α → Prop) :
    codewordHitProbability Q good ≤ 1 :=
  codewordHitProbability_def Q good ▸
    (tsum_le_tsum fun y ↦ Set.indicator_le_self _ _ y).trans_eq Q.tsum_coe

/-- Probability that all `M` i.i.d. codewords drawn from `Q` fail to satisfy `good`. -/
def codebookMissProbability (M : ℕ) {α : Type*} (Q : PMF α) (good : α → Prop) : ℝ≥0∞ :=
  ∑' c : Index M → α, iidBlockPMF M Q c * {c | ∀ j : Index M, ¬ good (c j)}.indicator (fun _ ↦ 1) c

/-- Definitional unfolding of `codebookMissProbability`. -/
lemma codebookMissProbability_def (M : ℕ) {α : Type*} (Q : PMF α) (good : α → Prop) :
    codebookMissProbability M Q good =
      ∑' c : Index M → α, iidBlockPMF M Q c *
        {c | ∀ j : Index M, ¬ good (c j)}.indicator (fun _ ↦ 1) c := by rfl

private lemma tsum_compl_indicator_eq_one_sub {α : Type*} (Q : PMF α) (good : α → Prop) :
    (∑' y : α, {y | ¬ good y}.indicator Q y) = 1 - codewordHitProbability Q good := by
  have hadd : (∑' y : α, {y | ¬ good y}.indicator Q y) + codewordHitProbability Q good = 1 := by
    rw [codewordHitProbability_def, ← tsum_add]
    exact (tsum_congr fun y ↦ by classical by_cases hy : good y <;> simp [hy]).trans Q.tsum_coe
  exact ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top hadd

/-- Independence factorization:
`codebookMissProbability M Q good = (1 - codewordHitProbability Q good) ^ M`. -/
theorem codebookMissProbability_eq_pow (M : ℕ) {α : Type*} (Q : PMF α) (good : α → Prop) :
    codebookMissProbability M Q good = (1 - codewordHitProbability Q good) ^ M := by
  rw [codebookMissProbability_def, ← tsum_compl_indicator_eq_one_sub Q good]
  induction M with
  | zero =>
    have huniq : (Index 0 → α) ≃ Unit :=
      { toFun := fun _ ↦ (), invFun := fun _ ↦ Fin.elim0,
        left_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i, right_inv := fun _ ↦ rfl }
    rw [← huniq.symm.tsum_eq, tsum_fintype, Fintype.sum_unique, pow_zero,
      Set.indicator_of_mem (fun j ↦ Fin.elim0 j), mul_one, iidBlockPMF_apply, probBlock_def,
      Fin.prod_univ_zero]
  | succ M ih =>
    let eqv : (α × (Index M → α)) ≃ (Index (M + 1) → α) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun c ↦ (c 0, Fin.tail c),
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun j ↦ by simp [Fin.tail]),
        right_inv := fun c ↦ Fin.cons_self_tail c }
    rw [← eqv.tsum_eq, tsum_prod']
    have hterm : ∀ (a : α) (r : Index M → α),
        iidBlockPMF (M + 1) Q (eqv (a, r)) *
            {c | ∀ j : Index (M + 1), ¬ good (c j)}.indicator (fun _ ↦ 1) (eqv (a, r)) =
          {y | ¬ good y}.indicator Q a *
            (iidBlockPMF M Q r *
              {c | ∀ j : Index M, ¬ good (c j)}.indicator (fun _ ↦ 1) r) := fun a r ↦ by
      have hpmf : iidBlockPMF (M + 1) Q (eqv (a, r)) = Q a * iidBlockPMF M Q r := by
        rw [iidBlockPMF_apply, probBlock_def, Fin.prod_univ_succ, iidBlockPMF_apply, probBlock_def]
        rfl
      have hcond : (∀ j : Index (M + 1), ¬ good (eqv (a, r) j)) ↔
          (¬ good a ∧ ∀ j : Index M, ¬ good (r j)) :=
        ⟨fun h ↦ ⟨by simpa [eqv] using h 0, fun j ↦ by simpa [eqv] using h j.succ⟩,
         fun ⟨ha, hr⟩ j ↦ Fin.cases (by simpa [eqv] using ha) (fun k ↦ by simpa [eqv] using hr k) j⟩
      by_cases ha : ¬ good a
      · by_cases hr : ∀ j : Index M, ¬ good (r j)
        · rw [Set.indicator_of_mem (hcond.mpr ⟨ha, hr⟩), Set.indicator_of_mem ha,
            Set.indicator_of_mem hr, hpmf, mul_one, mul_one]
        · rw [Set.indicator_of_notMem (fun hc ↦ hr (hcond.mp hc).2),
            Set.indicator_of_notMem (show r ∉ {c : Index M → α | ∀ j, ¬ good (c j)} from hr),
            mul_zero, mul_zero, mul_zero]
      · rw [Set.indicator_of_notMem (fun hc ↦ ha (hcond.mp hc).1), Set.indicator_of_notMem ha,
          mul_zero, zero_mul]
    simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ih, pow_succ']

/-- Upper bound `codebookMissProbability M Q good ≤ 1`. -/
theorem codebookMissProbability_le_one (M : ℕ) {α : Type*} (Q : PMF α) (good : α → Prop) :
    codebookMissProbability M Q good ≤ 1 :=
  (codebookMissProbability_eq_pow M Q good).symm ▸
    pow_le_one' (tsub_le_self : 1 - codewordHitProbability Q good ≤ 1) M

/-- Expected source miss probability of a random codebook of `M` codewords drawn i.i.d. from
`Q` under source distribution `P_X`. -/
def averageCodebookMissProbability (M : ℕ) {α β : Type*} (P_X : PMF α) (Q : PMF β)
    (good : α → β → Prop) : ℝ≥0∞ :=
  ∑' c : Index M → β, iidBlockPMF M Q c *
    ∑' x : α, {x | ∀ j : Index M, ¬ good x (c j)}.indicator P_X x

/-- Definitional unfolding of `averageCodebookMissProbability`. -/
lemma averageCodebookMissProbability_def (M : ℕ) {α β : Type*} (P_X : PMF α) (Q : PMF β)
    (good : α → β → Prop) :
    averageCodebookMissProbability M P_X Q good =
      ∑' c : Index M → β, iidBlockPMF M Q c *
        ∑' x : α, {x | ∀ j : Index M, ¬ good x (c j)}.indicator P_X x := by rfl

/-- Fubini swap rewriting `averageCodebookMissProbability` as the `P_X`-average of the
conditional codebook miss probabilities. -/
theorem averageCodebookMissProbability_eq_sum_codebookMissProbability (M : ℕ) {α β : Type*}
    (P_X : PMF α) (Q : PMF β) (good : α → β → Prop) :
    averageCodebookMissProbability M P_X Q good =
      ∑' x : α, P_X x * codebookMissProbability M Q (good x) := by
  rw [averageCodebookMissProbability_def]; simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]; refine tsum_congr fun x ↦ ?_
  rw [codebookMissProbability_def, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun c ↦ by
    classical by_cases hc : ∀ j : Index M, ¬ good x (c j) <;> simp [hc, mul_comm]

/-- Markov inequality: if `1 - δ ≤ goodBlockPairProbability`, then the source blocks whose
conditional good-pair probability is at least `1 / 2` have probability at least `1 - 2 * δ`. -/
theorem one_sub_two_mul_le_codewordHitProbability_conditionalGood (n : ℕ) (hn : 0 < n)
    (P : PMF X) (W : X → PMF Y) (d : Distortion (X := X) (Y := Y))
    (distortionThreshold : ℝ≥0∞) (informationThreshold : ℝ) (δ : ℝ≥0∞)
    (hgood : 1 - δ ≤
      goodBlockPairProbability n hn P W d distortionThreshold informationThreshold) :
    1 - 2 * δ ≤
      codewordHitProbability (iidBlockPMF n P)
        (fun x ↦ 1 / 2 ≤ conditionalGoodBlockPairProbability n hn P W d
          distortionThreshold informationThreshold x) := by
  let p := iidBlockPMF n P
  let q := conditionalGoodBlockPairProbability n hn P W d distortionThreshold informationThreshold
  let A : Xblock n X → Prop := fun x ↦ 1 / 2 ≤ q x
  let hit := codewordHitProbability p A
  have hpoint : ∀ x : Xblock n X, p x * q x ≤
      {x | A x}.indicator p x + (1 / 2 : ℝ≥0∞) * {x | ¬ A x}.indicator p x := fun x ↦ by
    classical by_cases hx : A x
    · simpa [hx] using
        mul_le_of_le_one_right' (conditionalGoodBlockPairProbability_le_one _ _ _ _ _ _ _ x)
    · simpa [hx] using
        (mul_le_mul_of_nonneg_left (a := p x) (not_le.mp hx).le bot_le).trans_eq (mul_comm _ _)
  have hsum_le : goodBlockPairProbability n hn P W d distortionThreshold informationThreshold ≤
      hit + (1 / 2 : ℝ≥0∞) * (1 - hit) := by
    dsimp only [hit]
    rw [goodBlockPairProbability_def, ← tsum_compl_indicator_eq_one_sub p A,
      codewordHitProbability_def, ← ENNReal.tsum_mul_left, ← tsum_add]
    exact tsum_le_tsum hpoint
  have hmul2 : 2 - 2 * δ ≤ 1 + hit := by
    have h1 : 2 - 2 * δ ≤ 2 * (1 - δ) := by
      rw [tsub_le_iff_right]
      by_cases hδ1 : δ ≤ 1
      · exact (by rw [← mul_add, tsub_add_cancel_of_le hδ1, mul_one] : 2 * (1 - δ) + 2 * δ = 2).ge
      · exact ((mul_one 2).symm.le.trans
          (mul_le_mul_of_nonneg_left (not_le.mp hδ1).le bot_le)).trans le_add_self
    have h2 : 2 * (hit + (1 / 2 : ℝ≥0∞) * (1 - hit)) ≤ 1 + hit := by
      rw [mul_add, ← mul_assoc, show (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 by
        rw [one_div, ENNReal.mul_inv_cancel two_ne_zero (by norm_num)], one_mul]
      calc 2 * hit + (1 - hit) = hit + (hit + (1 - hit)) := by rw [two_mul, add_assoc]
        _ = hit + 1 := by rw [add_tsub_cancel_of_le (codewordHitProbability_le_one p A)]
        _ ≤ 1 + hit := (add_comm _ _).le
    exact h1.trans ((mul_le_mul_of_nonneg_left (hgood.trans hsum_le) bot_le).trans h2)
  by_cases h2δ : 2 * δ ≤ 1
  · have h1le : (1 : ℝ≥0∞) + 1 ≤ 1 + (hit + 2 * δ) := by
      rw [one_add_one_eq_two, ← add_assoc]
      exact (tsub_add_cancel_of_le (h2δ.trans one_le_two)).symm.le.trans (add_le_add hmul2 le_rfl)
    exact tsub_le_iff_right.mpr ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp h1le)
  · rw [tsub_eq_zero_of_le (not_le.mp h2δ).le]; exact bot_le

/-- Change-of-measure covering bound: for a positive-probability source block `x` with conditional
good-pair probability at least `1 / 2`, the codebook miss probability at codebook size
`⌊exp(n * rate)⌋` is at most `exp(-1/4 * exp(n * (rate - threshold)))`. -/
theorem codebookMissProbability_le_exp_neg_quarter_exp_rateGap_of_conditionalGood
    (n : ℕ) (rate threshold : ℝ) (hlarge : 2 ≤ Real.exp ((n : ℝ) * rate))
    (hn : 0 < n) (P : PMF X) (W : X → PMF Y) (d : Distortion (X := X) (Y := Y))
    (distortionThreshold : ℝ≥0∞) (x : Xblock n X) (hx : iidBlockPMF n P x ≠ 0)
    (hhalf : 1 / 2 ≤ conditionalGoodBlockPairProbability n hn P W d
      distortionThreshold ((n : ℝ) * threshold) x) :
    codebookMissProbability (exponentialCodebookSize n rate)
      (iidBlockPMF n (P.bind W))
      (goodBlockPair n hn P W d distortionThreshold ((n : ℝ) * threshold) x) ≤
      ENNReal.ofReal (Real.exp (-(1 / 4 * Real.exp ((n : ℝ) * (rate - threshold))))) := by
  let M := exponentialCodebookSize n rate; let Q := iidBlockPMF n (P.bind W)
  let good := goodBlockPair n hn P W d distortionThreshold ((n : ℝ) * threshold) x
  let p := codewordHitProbability Q good
  let q := conditionalGoodBlockPairProbability n hn P W d
    distortionThreshold ((n : ℝ) * threshold) x
  have hpx_pos : ∀ i : Fin n, P (x i) ≠ 0 := fun i hpi ↦ hx <| by
    rw [iidBlockPMF_apply, probBlock_def]; exact Finset.prod_eq_zero (Finset.mem_univ i) hpi
  have hpoint_y : ∀ y : Yblock n Y, ENNReal.ofReal (Real.exp (-((n : ℝ) * threshold))) *
      {y | good y}.indicator (PMF.pi fun i ↦ W (x i)) y ≤ {y | good y}.indicator Q y := fun y ↦ by
    classical
    by_cases hy : good y
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hy, ↓reduceIte]
      by_cases hwy : PMF.pi (fun i ↦ W (x i)) y = 0
      · simp [hwy]
      · have hwy_pos : ∀ i, W (x i) (y i) ≠ 0 := fun i hwi ↦ hwy <| by
          rw [PMF.pi_apply]; exact Finset.prod_eq_zero (Finset.mem_univ i) hwi
        have hqy_pos : ∀ i, (P.bind W) (y i) ≠ 0 := fun i ↦ by
          rw [← (P.bind W).mem_support_iff, PMF.mem_support_bind_iff]
          exact ⟨x i, (P.mem_support_iff _).mpr (hpx_pos i),
            ((W (x i)).mem_support_iff _).mpr (hwy_pos i)⟩
        have hwy_rpos : ∀ i, 0 < (W (x i) (y i)).toReal :=
          fun i ↦ ENNReal.toReal_pos (hwy_pos i) ((W (x i)).apply_ne_top (y i))
        have hqy_rpos : ∀ i, 0 < (P.bind W (y i)).toReal :=
          fun i ↦ ENNReal.toReal_pos (hqy_pos i) ((P.bind W).apply_ne_top (y i))
        have hQ_eq : Q y = ∏ i : Fin n, (P.bind W) (y i) :=
          iidBlockPMF_apply n (P.bind W) y ▸ probBlock_def n (P.bind W) y
        have hQ_rpos : 0 < (Q y).toReal := by
          rw [hQ_eq, ENNReal.toReal_prod]; exact Finset.prod_pos fun i _ ↦ hqy_rpos i
        have hexp_id : Real.exp (memorylessInformationDensity n P W (x, y)) =
            (PMF.pi (fun i ↦ W (x i)) y).toReal / (Q y).toReal := by
          rw [memorylessInformationDensity_def, Real.exp_sum]
          have hterm : ∀ i, Real.exp (channelInfoDensityNat P W (x i, y i)) =
              (W (x i) (y i)).toReal / (P.bind W (y i)).toReal := fun i ↦ by
            rw [channelInfoDensityNat_def, Real.exp_log (div_pos (hwy_rpos i) (hqy_rpos i))]
          simp_rw [hterm, Finset.prod_div_distrib]
          rw [hQ_eq, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod]
        have hreal_le : Real.exp (-((n : ℝ) * threshold)) *
            (PMF.pi (fun i ↦ W (x i)) y).toReal ≤ (Q y).toReal := by
          have h1 := (div_le_iff₀ hQ_rpos).mp (hexp_id ▸ Real.exp_le_exp.mpr hy.2)
          have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-((n : ℝ) * threshold))).le
          rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h2
        calc ENNReal.ofReal (Real.exp (-((n : ℝ) * threshold))) * PMF.pi (fun i ↦ W (x i)) y
            = ENNReal.ofReal (Real.exp (-((n : ℝ) * threshold)) *
                (PMF.pi (fun i ↦ W (x i)) y).toReal) := by
              rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
                ENNReal.ofReal_toReal ((PMF.pi _).apply_ne_top y)]
          _ ≤ ENNReal.ofReal (Q y).toReal := ENNReal.ofReal_le_ofReal hreal_le
          _ = Q y := ENNReal.ofReal_toReal (Q.apply_ne_top y)
    · simp [hy]
  have hchange : ENNReal.ofReal (Real.exp (-((n : ℝ) * threshold))) * q ≤ p := by
    rw [show p = codewordHitProbability Q good from rfl,
      show q = conditionalGoodBlockPairProbability n hn P W d distortionThreshold
        ((n : ℝ) * threshold) x from rfl,
      codewordHitProbability_def, conditionalGoodBlockPairProbability_def, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum hpoint_y
  let p₀ : ℝ := (1 / 2 : ℝ) * Real.exp (-((n : ℝ) * threshold))
  have hp₀_nn : 0 ≤ p₀ := by dsimp [p₀]; positivity
  have hp₀_enn_le : ENNReal.ofReal p₀ ≤ p := by
    have hhalf' : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
        ENNReal.ofReal_ofNat]
    calc ENNReal.ofReal p₀
        = ENNReal.ofReal (Real.exp (-((n : ℝ) * threshold))) * ENNReal.ofReal (1 / 2) := by
          dsimp [p₀]; rw [mul_comm, ENNReal.ofReal_mul (Real.exp_pos _).le]
      _ ≤ ENNReal.ofReal (Real.exp (-((n : ℝ) * threshold))) * q :=
          mul_le_mul_of_nonneg_left (hhalf' ▸ hhalf) bot_le
      _ ≤ p := hchange
  have hmiss_le : 1 - p ≤ ENNReal.ofReal (Real.exp (-p₀)) :=
    (tsub_le_tsub_left hp₀_enn_le 1).trans <| by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hp₀_nn]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-p₀)])
  have hexp_cmp : -(M : ℝ) * p₀ ≤ -(1 / 4 * Real.exp ((n : ℝ) * (rate - threshold))) := by
    have h1 : (1 / 4 : ℝ) * Real.exp ((n : ℝ) * (rate - threshold)) =
        (Real.exp ((n : ℝ) * rate) / 2) * p₀ := by
      dsimp [p₀]; rw [mul_sub, sub_eq_add_neg, Real.exp_add]; ring
    linarith [mul_le_mul_of_nonneg_right (half_exp_le_exponentialCodebookSize n rate hlarge) hp₀_nn]
  rw [codebookMissProbability_eq_pow]
  calc (1 - p) ^ M
      ≤ (ENNReal.ofReal (Real.exp (-p₀))) ^ M := pow_le_pow_left' hmiss_le M
    _ = ENNReal.ofReal (Real.exp (-(M : ℝ) * p₀)) := by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le M, ← Real.exp_nat_mul]; congr 2; ring
    _ ≤ ENNReal.ofReal (Real.exp (-(1 / 4 * Real.exp ((n : ℝ) * (rate - threshold))))) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp_cmp)

/-- Average random-codebook miss probability bound combining the source Markov bound and the
change-of-measure covering estimate. -/
theorem averageCodebookMissProbability_le_two_mul_add_exp_neg_quarter_exp_rateGap
    (n : ℕ) (rate threshold : ℝ) (hlarge : 2 ≤ Real.exp ((n : ℝ) * rate))
    (hn : 0 < n) (P : PMF X) (W : X → PMF Y) (d : Distortion (X := X) (Y := Y))
    (distortionThreshold δ : ℝ≥0∞)
    (hsource : 1 - 2 * δ ≤
      codewordHitProbability (iidBlockPMF n P)
        (fun x ↦ 1 / 2 ≤ conditionalGoodBlockPairProbability n hn P W d
          distortionThreshold ((n : ℝ) * threshold) x)) :
    averageCodebookMissProbability (exponentialCodebookSize n rate)
      (iidBlockPMF n P) (iidBlockPMF n (P.bind W))
      (goodBlockPair n hn P W d distortionThreshold ((n : ℝ) * threshold)) ≤
      2 * δ + ENNReal.ofReal (Real.exp (-(1 / 4 * Real.exp ((n : ℝ) * (rate - threshold))))) := by
  let M := exponentialCodebookSize n rate; let p_X := iidBlockPMF n P
  let Q := iidBlockPMF n (P.bind W)
  let good := goodBlockPair n hn P W d distortionThreshold ((n : ℝ) * threshold)
  let A : Xblock n X → Prop := fun x ↦ 1 / 2 ≤
    conditionalGoodBlockPairProbability n hn P W d distortionThreshold ((n : ℝ) * threshold) x
  let ε := ENNReal.ofReal (Real.exp (-(1 / 4 * Real.exp ((n : ℝ) * (rate - threshold)))))
  have hpoint : ∀ x : Xblock n X, p_X x * codebookMissProbability M Q (good x) ≤
      {x | ¬ A x}.indicator p_X x + p_X x * ε := fun x ↦ by
    classical
    by_cases hx0 : p_X x = 0
    · simp [hx0]
    · by_cases hAx : A x
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hAx, not_true_eq_false, ↓reduceIte,
          zero_add]
        exact mul_le_mul_of_nonneg_left (a := p_X x)
          (codebookMissProbability_le_exp_neg_quarter_exp_rateGap_of_conditionalGood
            n rate threshold hlarge hn P W d distortionThreshold x hx0 hAx) bot_le
      · simpa [hAx] using
          (mul_le_of_le_one_right' (codebookMissProbability_le_one M Q (good x))).trans le_self_add
  have hsum_miss : (∑' x : Xblock n X, {x | ¬ A x}.indicator p_X x) ≤ 2 * δ :=
    tsum_compl_indicator_eq_one_sub p_X A ▸
      (tsub_le_tsub_left hsource 1).trans (tsub_le_iff_right.mpr le_add_tsub)
  rw [averageCodebookMissProbability_eq_sum_codebookMissProbability]
  calc ∑' x : Xblock n X, p_X x * codebookMissProbability M Q (good x)
      ≤ ∑' x : Xblock n X, ({x | ¬ A x}.indicator p_X x + p_X x * ε) := tsum_le_tsum hpoint
    _ = (∑' x : Xblock n X, {x | ¬ A x}.indicator p_X x) +
          (∑' x : Xblock n X, p_X x) * ε := by rw [tsum_add, ENNReal.tsum_mul_right]
    _ ≤ 2 * δ + ε := by rw [p_X.tsum_coe, one_mul]; exact add_le_add hsum_miss le_rfl

end CoveringAndMissProbability

end

end

end Papers.arxiv_2610_22404
