module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidong Guo, Tyler Kann, Teodora Baluta,
   Matthieu R. Bloch, "Covert Multi-bit LLM Watermarking: An Information Theory and Coding
   Approach", arXiv:2605.16709 (v1), https://arxiv.org/abs/2605.16709. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16709.Achievability
public import Papers.arxiv_2605_16709.Converse
public import Papers.arxiv_2605_16709.BinaryCorollary
public import Papers.arxiv_2605_16709.CMDP
public import Papers.arxiv_2605_16709.PolarCode

/-!
# Main Theorems and Operational Corollaries for Covert Multi-bit LLM Watermarking

Top-level assembly of the formalization of `arXiv:2605.16709v1` (`Twocolumn.tex` and
`appendix.tex`), combining `Achievability` and `Converse` into the coding capacity theorem
(`covert_watermark_capacity_theorem`), the exact operational `(R, R_K)` rate-key-rate region
(`isAchievableRatePair_iff_exists_singleLetter`), the operational binary-token result
(`corollary_5_2_binary_token_operational`), and the explicit `V ≥ 3` operational errata witnesses.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2605_16709

section MainResults

/-- Operational covert multi-bit watermarking capacity equals the single-letter capacity
`sup_{p(u|s), W(x|u,s)} (I(U; X) - I(U; S))` (`Twocolumn.tex:210-231`). -/
theorem covertWatermarkCapacity_eq_singleLetterCapacity {X S : Type*} [Fintype X] [Fintype S]
    (pS : PMF S) (pXGivenS : DiscreteChannel S X) :
    covertWatermarkCapacity pS pXGivenS = singleLetterCapacity pS pXGivenS :=
  le_antisymm
    (covertWatermarkCapacity_le_singleLetterCapacity pS pXGivenS)
    (singleLetterCapacity_le_covertWatermarkCapacity pS pXGivenS)

/-- Any rate-key pair `(R, R_K)` dominated by a covert single-letter distribution's GP rate and
key rate is operationally achievable (`appendix.tex:2-84`). -/
theorem isAchievableRatePair_of_singleLetter_le {X S U : Type*} [Fintype X] [Fintype S]
    [Fintype U] (pS : PMF S) (pXGivenS : DiscreteChannel S X)
    (pUGivenS : DiscreteChannel S U) (W : DiscreteChannel (U × S) X)
    (hcov : IsCovertSingleLetter pS pXGivenS pUGivenS W) {R R_K : ℝ} (hR : 0 ≤ R)
    (hRK : 0 ≤ R_K)
    (hR_le : R ≤ miUX (singleLetterJointPMF pS pUGivenS W) -
      miUS (singleLetterJointPMF pS pUGivenS W))
    (hRK_le : miUXGivenS (singleLetterJointPMF pS pUGivenS W) ≤ R_K) :
    IsAchievableRatePair pS pXGivenS R R_K := by
  have hpos : 0 ≤ miUX (singleLetterJointPMF pS pUGivenS W) -
      miUS (singleLetterJointPMF pS pUGivenS W) := hR.trans hR_le
  rcases isAchievableRatePair_iff.mp
      (isAchievableRatePair_of_isCovertSingleLetter pS pXGivenS pUGivenS W hcov hpos) with
    ⟨_, _, U₀, ℓ, r, C, ⟨L, L_K, hL, hRL, hLK, hLKR⟩, herr, htv⟩
  exact isAchievableRatePair_iff.mpr
    ⟨hR, hRK, U₀, ℓ, r, C, ⟨L, L_K, hL, hR_le.trans hRL, hLK, hLKR.trans hRK_le⟩, herr, htv⟩

/-- Exact single-letter characterization of the operational achievable `(R, R_K)` region for
covert multi-bit watermarking (`Twocolumn.tex:210-231`, `appendix.tex:2-149`). -/
theorem isAchievableRatePair_iff_exists_singleLetter {X S : Type*} [Fintype X] [Fintype S]
    (pS : PMF S) (pXGivenS : DiscreteChannel S X) (R R_K : ℝ) :
    IsAchievableRatePair pS pXGivenS R R_K ↔
      0 ≤ R ∧ 0 ≤ R_K ∧
        ∃ (U : Type) (_ : Fintype U) (pUGivenS : DiscreteChannel S U)
          (W : DiscreteChannel (U × S) X),
          IsCovertSingleLetter pS pXGivenS pUGivenS W ∧
            R ≤ miUX (singleLetterJointPMF pS pUGivenS W) -
              miUS (singleLetterJointPMF pS pUGivenS W) ∧
            miUXGivenS (singleLetterJointPMF pS pUGivenS W) ≤ R_K := by
  constructor
  · intro hach
    rcases isAchievableRatePair_iff.mp hach with ⟨hR, hRK, _⟩
    obtain ⟨pUGivenS, W, hcov, hR_le, hRK_le⟩ :=
      exists_covertSingleLetter_of_isAchievableRatePair pS pXGivenS hach
    exact ⟨hR, hRK, Fin (Fintype.card X * Fintype.card S + 3), inferInstance, pUGivenS, W, hcov,
      hR_le, hRK_le⟩
  · rintro ⟨hR, hRK, U, _, pUGivenS, W, hcov, hR_le, hRK_le⟩
    exact isAchievableRatePair_of_singleLetter_le pS pXGivenS pUGivenS W hcov hR hRK hR_le hRK_le

/-- **Main Capacity Theorem (`Twocolumn.tex:210-231`, Theorem `MainTheorem`)**:
1. The operational covert watermarking capacity equals `singleLetterCapacity pS pXGivenS`.
2. There exists a bounded-alphabet (`|X| |S| + 2`) single-letter covert pair `(pUGivenS, W)`
   attaining the capacity and operationally achieving `(covertWatermarkCapacity, I(U; X | S))`.
3. Conversely, every operationally achievable rate-key pair `(R, R_K)` is bounded by some
   bounded-alphabet (`|X| |S| + 3`) single-letter covert pair `(pUGivenS, W)` with
   `R ≤ I(U; X) - I(U; S)` and `I(U; X | S) ≤ R_K`. -/
theorem covert_watermark_capacity_theorem {X S : Type*} [Fintype X] [Fintype S]
    (pS : PMF S) (pXGivenS : DiscreteChannel S X) :
    covertWatermarkCapacity pS pXGivenS = singleLetterCapacity pS pXGivenS ∧
      (∃ (pUGivenS : DiscreteChannel S (Fin (Fintype.card X * Fintype.card S + 2)))
          (W : DiscreteChannel (Fin (Fintype.card X * Fintype.card S + 2) × S) X),
        IsCovertSingleLetter pS pXGivenS pUGivenS W ∧
          miUX (singleLetterJointPMF pS pUGivenS W) -
            miUS (singleLetterJointPMF pS pUGivenS W) = covertWatermarkCapacity pS pXGivenS ∧
          IsAchievableRatePair pS pXGivenS (covertWatermarkCapacity pS pXGivenS)
            (miUXGivenS (singleLetterJointPMF pS pUGivenS W))) ∧
      (∀ {R R_K : ℝ}, IsAchievableRatePair pS pXGivenS R R_K →
        ∃ (pUGivenS : DiscreteChannel S (Fin (Fintype.card X * Fintype.card S + 3)))
          (W : DiscreteChannel (Fin (Fintype.card X * Fintype.card S + 3) × S) X),
          IsCovertSingleLetter pS pXGivenS pUGivenS W ∧
            R ≤ miUX (singleLetterJointPMF pS pUGivenS W) -
              miUS (singleLetterJointPMF pS pUGivenS W) ∧
            miUXGivenS (singleLetterJointPMF pS pUGivenS W) ≤ R_K) := by
  have hcap := covertWatermarkCapacity_eq_singleLetterCapacity pS pXGivenS
  obtain ⟨pUGivenS, W, hcov, hmax⟩ := exists_maximizer_singleLetterCapacity pS pXGivenS
  have hpos : 0 ≤ miUX (singleLetterJointPMF pS pUGivenS W) -
      miUS (singleLetterJointPMF pS pUGivenS W) :=
    hmax ▸ singleLetterCapacity_nonneg pS pXGivenS
  have hach := isAchievableRatePair_of_isCovertSingleLetter pS pXGivenS pUGivenS W hcov hpos
  rw [hmax, ← hcap] at hach
  exact ⟨hcap, ⟨pUGivenS, W, hcov, hmax.trans hcap.symm, hach⟩,
    fun h ↦ exists_covertSingleLetter_of_isAchievableRatePair pS pXGivenS h⟩

end MainResults

section BinaryCorollaryOperational

/-- Exact operational Theorem 1 capacity of the binary-pair token model equals `1` bit/token for
every vocabulary size `2 ≤ V`. -/
theorem covertWatermarkCapacity_pairToken (V : ℕ) (hV : 2 ≤ V) :
    covertWatermarkCapacity (pairStatePMF V hV) (pairTokenChannel V) = 1 :=
  (covertWatermarkCapacity_eq_singleLetterCapacity _ _).trans
    (singleLetterCapacity_pairToken V hV)

/-- **Operational Binary Token Distribution Corollary (`Twocolumn.tex:248-268`, Corollary 5.2)**:
1. The balanced-partition rate and key rate `⌊V^2 / 4⌋ / C(V, 2)` are operationally achievable.
2. Any covert binary (`|U| ≤ 2`) single-letter scheme satisfying the Markov chain `S — X — U` has
   rate at most `⌊V^2 / 4⌋ / C(V, 2)` and key rate `I(U; X | S) = I(U; X) - I(U; S)`.
3. As `V → ∞`, `⌊V^2 / 4⌋ / C(V, 2) → 1 / 2`.
4. Without restricting `|U|` and `S — X — U`, the unconstrained operational Theorem 1 capacity of
   this channel is `1` bit/token for all `2 ≤ V`. -/
theorem corollary_5_2_binary_token_operational (V : ℕ) (hV : 2 ≤ V) :
    IsAchievableRatePair (pairStatePMF V hV) (pairTokenChannel V)
      (((V ^ 2 / 4 : ℕ) : ℝ) / ((V.choose 2 : ℕ) : ℝ))
      (((V ^ 2 / 4 : ℕ) : ℝ) / ((V.choose 2 : ℕ) : ℝ)) ∧
    (∀ {U : Type*} [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
        (_ : Fintype.card U ≤ 2) (pUGivenS : DiscreteChannel (TokenPair V) U)
        (W : DiscreteChannel (U × TokenPair V) (Fin V)),
      IsCovertSingleLetter (pairStatePMF V hV) (pairTokenChannel V) pUGivenS W →
        condMutualInfoRVReal (fun z : U × Fin V × TokenPair V ↦ z.1) (fun z ↦ z.2.2)
          (fun z ↦ z.2.1) (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W).toMeasure = 0 →
        miUX (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W) -
            miUS (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W) ≤
            ((V ^ 2 / 4 : ℕ) : ℝ) / ((V.choose 2 : ℕ) : ℝ) ∧
          miUXGivenS (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W) =
            miUX (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W) -
              miUS (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W)) ∧
    Tendsto (fun n : ℕ ↦ ((n ^ 2 / 4 : ℕ) : ℝ) / ((n.choose 2 : ℕ) : ℝ))
      atTop (nhds (1 / 2 : ℝ)) ∧
    covertWatermarkCapacity (pairStatePMF V hV) (pairTokenChannel V) = 1 := by
  obtain ⟨⟨pUGivenS, W, hcov, hrate, hkey⟩, _, hlim⟩ :=
    corollary_5_2_binary_token_singleLetter V hV
  have hpos : 0 ≤ miUX (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W) -
      miUS (singleLetterJointPMF (pairStatePMF V hV) pUGivenS W) := by
    rw [hrate]; positivity
  have hach := isAchievableRatePair_of_isCovertSingleLetter (pairStatePMF V hV)
    (pairTokenChannel V) pUGivenS W hcov hpos
  rw [hrate, hkey] at hach
  exact ⟨hach, fun hU pU' W' hc hm ↦ binary_markov_converse_of_card_le_two V hV hU pU' W' hc hm,
    hlim, covertWatermarkCapacity_pairToken V hV⟩

/-- For every vocabulary size `V ≥ 3`, the binary-Markov rate `⌊V^2 / 4⌋ / C(V, 2)` is strictly
below the unconstrained operational Theorem 1 capacity `covertWatermarkCapacity = 1`. -/
theorem binary_pair_rate_lt_covertWatermarkCapacity {V : ℕ} (hV : 3 ≤ V) :
    ((V ^ 2 / 4 : ℕ) : ℝ) / ((V.choose 2 : ℕ) : ℝ) <
      covertWatermarkCapacity (pairStatePMF V (by omega)) (pairTokenChannel V) := by
  rw [covertWatermarkCapacity_pairToken V (by omega)]
  exact binary_pair_rate_lt_one hV

/-- Combined `V = 3` errata counterexample witness linking `appendix.tex:182` (`H_2(U|S) = 1 > 2/3`)
and the unconstrained capacity `covertWatermarkCapacity = 1 > 2/3` (`Twocolumn.tex:245`,
`appendix.tex:170-183`) with `covert_watermark_capacity_theorem`. -/
theorem exists_binary_pair_operational_errata_witnesses :
    ((3 ^ 2 / 4 : ℕ) : ℝ) / ((Nat.choose 3 2 : ℕ) : ℝ) = (2 / 3 : ℝ) ∧
    (∃ (pUGivenS : DiscreteChannel (TokenPair 3) Bool)
        (W : DiscreteChannel (Bool × TokenPair 3) (Fin 3)),
      IsCovertSingleLetter (pairStatePMF 3 (by decide)) (pairTokenChannel 3) pUGivenS W ∧
        condMutualInfoRVReal (fun z : Bool × Fin 3 × TokenPair 3 ↦ z.1) (fun z ↦ z.2.2)
          (fun z ↦ z.2.1)
          (singleLetterJointPMF (pairStatePMF 3 (by decide)) pUGivenS W).toMeasure = 0 ∧
        ((3 ^ 2 / 4 : ℕ) : ℝ) / ((Nat.choose 3 2 : ℕ) : ℝ) <
          condEntropyRVReal (fun z : Bool × Fin 3 × TokenPair 3 ↦ z.1) (fun z ↦ z.2.2)
            (singleLetterJointPMF (pairStatePMF 3 (by decide)) pUGivenS W).toMeasure /
            Real.log 2) ∧
    ((3 ^ 2 / 4 : ℕ) : ℝ) / ((Nat.choose 3 2 : ℕ) : ℝ) <
      covertWatermarkCapacity (pairStatePMF 3 (by decide)) (pairTokenChannel 3) ∧
    covertWatermarkCapacity (pairStatePMF 3 (by decide)) (pairTokenChannel 3) = 1 := by
  obtain ⟨h23, ⟨pU, W, hcov, hm, _, hlt⟩, _, _⟩ :=
    exists_binary_pair_counterexample_unconstrained_and_condEntropy
  exact ⟨h23, ⟨pU, W, hcov, hm, hlt⟩,
    binary_pair_rate_lt_covertWatermarkCapacity (V := 3) (by omega),
    covertWatermarkCapacity_pairToken 3 (by omega)⟩

end BinaryCorollaryOperational

end Papers.arxiv_2605_16709

end

end
