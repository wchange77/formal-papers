module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Østergaard, Sangeeth Geetha
   Jayaprakash, Rodrigo Ordoñez, "Rate-Distortion under Neural Tracking of Speech: A Directed
   Redundancy Approach", arXiv:2501.16762 (v1), https://arxiv.org/abs/2501.16762. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16762.TransferEntropy

/-!
# Causal Sufficient Statistics, Directed Redundancy, and Lemma 1 Analysis

Formalizes Definition 1 and Lemma 1 of Østergaard, Jayaprakash, and Ordoñez
(`arXiv:2501.16762v1`) in `[0, ∞]`
over arbitrary standard Borel spaces `[StandardBorelSpace] [Nonempty]` (including `ℝ`):

1. **Causal sufficient statistics** (`IsCausalSufficientStat`, `IsCausalSufficientStatProcess`):
   projections, literal Def. 1 variational minimization (`isMinOn_sufficiencyConstraint`),
   self-sufficiency (`isCausalSufficientStat_self`), deterministic past-function characterization,
   and finite-alphabet conditional-entropy lower bound.
2. **Directed redundancy and Lemma 1**: `directedRedundancyExt_le_directedRedundancy`, symmetry,
   unconditional Lemma 1 under process replacement $T_{XZ} = X, T_{YZ} = Y$
   (`directedRedundancy_self_le_upperBound`), unconditional 3-term upper bound
   (`directedRedundancy_le_three_term_min`), repaired 5-term upper bound
   (`directedRedundancy_le_upperBound`), and process-wide `prefixSlice` (`∀ k`) versions.

See `Papers/arxiv_2501_16762/DirectedRedundancyCounterexample.lean` for the `ℝ`-valued
non-vacuity witness and process-wide counterexample to Lemma 1.

## Source correspondence & errata

`main.tex` (`arXiv:2501.16762v1`), Section 3 (lines 142–177) and Figure 1(b) (`system.pdf`).
See `README.md#formalization-notes` for Lemma 1 analysis.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2501_16762

/-! ### 1. Causal sufficient statistics API (Definition 1) -/

section CausalSufficientStats

variable {n : ℕ} {Ω φType α β γ τX τY : Type*} [MeasurableSpace Ω]
  [MeasurableSpace φType] [StandardBorelSpace φType] [Nonempty φType]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
  [MeasurableSpace τX] [StandardBorelSpace τX] [Nonempty τX]
  [MeasurableSpace τY] [StandardBorelSpace τY] [Nonempty τY]

/-- Conditional Markov-chain projection of `IsCausalSufficientStat`. -/
theorem IsCausalSufficientStat.condMutualInfo_eq_zero
    {X : Fin (n + 1) → Ω → α} {Z : Fin (n + 1) → Ω → γ} {T : Fin (n + 1) → Ω → τX}
    {P : Measure Ω} [IsFiniteMeasure P] (h : IsCausalSufficientStat X Z T P) :
    condMutualInfoRV (processPast X) (processCurr Z)
      (fun ω ↦ (processPast T ω, processPast Z ω)) P = 0 :=
  ((isCausalSufficientStat_iff _ _ _ _).mp h).1

/-- Transfer-entropy preservation projection of `IsCausalSufficientStat`. -/
theorem IsCausalSufficientStat.transferEntropy_eq
    {X : Fin (n + 1) → Ω → α} {Z : Fin (n + 1) → Ω → γ} {T : Fin (n + 1) → Ω → τX}
    {P : Measure Ω} [IsFiniteMeasure P] (h : IsCausalSufficientStat X Z T P) :
    transferEntropy T Z P = transferEntropy X Z P :=
  ((isCausalSufficientStat_iff _ _ _ _).mp h).2

/-- **Variational minimization property on the fixed-horizon sufficiency constraint set**
(Definition 1): every causal sufficient statistic $T$ minimizes
$S \mapsto I(S^{n-1}; Z_n \mid Z^{n-1})$ over
$\{S \mid I(S^{n-1}; Z_n \mid Z^{n-1}) = I(X^{n-1}; Z_n \mid Z^{n-1})\}$. -/
theorem IsCausalSufficientStat.isMinOn_sufficiencyConstraint
    {X : Fin (n + 1) → Ω → α} {Z : Fin (n + 1) → Ω → γ} {T : Fin (n + 1) → Ω → τX}
    {P : Measure Ω} [IsFiniteMeasure P] (h : IsCausalSufficientStat X Z T P) :
    IsMinOn (fun S : Fin (n + 1) → Ω → τX ↦ transferEntropy S Z P)
      {S | transferEntropy S Z P = transferEntropy X Z P} T := by
  intro S hS
  change transferEntropy T Z P ≤ transferEntropy S Z P
  have hS' : transferEntropy S Z P = transferEntropy X Z P := hS
  rw [h.transferEntropy_eq, hS']

/-- Pointwise horizon projection of `IsCausalSufficientStatProcess`. -/
theorem IsCausalSufficientStatProcess.apply
    {X : ℕ → Ω → α} {Z : ℕ → Ω → γ} {T : ℕ → Ω → τX} {P : Measure Ω} [IsFiniteMeasure P]
    (h : IsCausalSufficientStatProcess X Z T P) (k : ℕ) :
    IsCausalSufficientStat (prefixSlice X k) (prefixSlice Z k) (prefixSlice T k) P :=
  (isCausalSufficientStatProcess_iff _ _ _ _).mp h k

/-- Process-wide transfer-entropy preservation projection of `IsCausalSufficientStatProcess`. -/
theorem IsCausalSufficientStatProcess.transferEntropy_eq
    {X : ℕ → Ω → α} {Z : ℕ → Ω → γ} {T : ℕ → Ω → τX} {P : Measure Ω} [IsFiniteMeasure P]
    (h : IsCausalSufficientStatProcess X Z T P) (k : ℕ) :
    transferEntropy (prefixSlice T k) (prefixSlice Z k) P =
      transferEntropy (prefixSlice X k) (prefixSlice Z k) P := (h.apply k).transferEntropy_eq

/-- **Process-wide variational minimization property** (Definition 1):
at every step `k : ℕ`, a process-wide causal sufficient statistic `T` minimizes
$S \mapsto I(S^{k}; Z_k \mid Z^{k})$ over the all-`m` sufficiency constraint set. -/
theorem IsCausalSufficientStatProcess.isMinOn_sufficiencyConstraint
    {X : ℕ → Ω → α} {Z : ℕ → Ω → γ} {T : ℕ → Ω → τX} {P : Measure Ω} [IsFiniteMeasure P]
    (h : IsCausalSufficientStatProcess X Z T P) (k : ℕ) :
    IsMinOn (fun S : ℕ → Ω → τX ↦ transferEntropy (prefixSlice S k) (prefixSlice Z k) P)
      {S | ∀ m, transferEntropy (prefixSlice S m) (prefixSlice Z m) P =
        transferEntropy (prefixSlice X m) (prefixSlice Z m) P} T := by
  intro S hS
  change transferEntropy (prefixSlice T k) (prefixSlice Z k) P ≤
    transferEntropy (prefixSlice S k) (prefixSlice Z k) P
  rw [h.transferEntropy_eq k, hS k]

/-- Every process `X` is a canonical fixed-horizon causal sufficient statistic for itself. -/
theorem isCausalSufficientStat_self {X : Fin (n + 1) → Ω → α} {Z : Fin (n + 1) → Ω → γ}
    {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ k, AEMeasurable (X k) P) (hZ : ∀ k, AEMeasurable (Z k) P) :
    IsCausalSufficientStat X Z X P := by
  rw [isCausalSufficientStat_iff]
  refine ⟨?_, rfl⟩
  have hcomp : processPast X =
      Prod.fst ∘ fun ω ↦ (processPast X ω, processPast Z ω) := rfl
  rw [hcomp]
  exact condMutualInfoRV_comp_cond_left_eq_zero (aemeasurable_processCurr hZ)
    ((aemeasurable_processPast hX).prodMk (aemeasurable_processPast hZ)) measurable_fst

/-- Every process `X` is a canonical process-wide causal sufficient statistic for itself. -/
theorem isCausalSufficientStatProcess_self {X : ℕ → Ω → α} {Z : ℕ → Ω → γ}
    {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ k, AEMeasurable (X k) P) (hZ : ∀ k, AEMeasurable (Z k) P) :
    IsCausalSufficientStatProcess X Z X P :=
  (isCausalSufficientStatProcess_iff _ _ _ _).mpr fun k ↦
    isCausalSufficientStat_self (fun i ↦ by rw [prefixSlice_def]; exact hX i.1)
      (fun i ↦ by rw [prefixSlice_def]; exact hZ i.1)

/-- When $T^{n-1} = f(X^{n-1})$ is a measurable function of the source past $X^{n-1}$, `T` is a
causal sufficient statistic for `X` with respect to `Z` iff the conditional Markov chain
$I(X^{n-1}; Z_n \mid T^{n-1}, Z^{n-1}) = 0$ holds. -/
theorem isCausalSufficientStat_of_past_comp {X : Fin (n + 1) → Ω → α}
    {Z : Fin (n + 1) → Ω → γ} {T : Fin (n + 1) → Ω → τX} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ k, AEMeasurable (X k) P) (hZ : ∀ k, AEMeasurable (Z k) P)
    {f : (Fin n → α) → (Fin n → τX)} (hf : Measurable f)
    (hpast : processPast T = f ∘ processPast X) :
    IsCausalSufficientStat X Z T P ↔
      condMutualInfoRV (processPast X) (processCurr Z)
        (fun ω ↦ (processPast T ω, processPast Z ω)) P = 0 := by
  have hchain := transferEntropy_eq_add_condMutualInfo_of_past_comp hX hZ hf hpast
  rw [isCausalSufficientStat_iff]
  refine ⟨fun h ↦ h.1, fun h0 ↦ ⟨h0, ?_⟩⟩
  rw [hchain, h0, add_zero]

/-- For a past statistic $T^{n-1} = f(X^{n-1})$ with finite transfer entropy
$\mathbb{TE}(T \to Z) \ne \infty$, equality $\mathbb{TE}(T \to Z) = \mathbb{TE}(X \to Z)$ forces
the conditional Markov chain $I(X^{n-1}; Z_n \mid T^{n-1}, Z^{n-1}) = 0$. -/
theorem condMutualInfoRV_eq_zero_of_transferEntropy_eq_of_past_comp
    {X : Fin (n + 1) → Ω → α} {Z : Fin (n + 1) → Ω → γ} {T : Fin (n + 1) → Ω → τX}
    {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ k, AEMeasurable (X k) P) (hZ : ∀ k, AEMeasurable (Z k) P)
    {f : (Fin n → α) → (Fin n → τX)} (hf : Measurable f)
    (hpast : processPast T = f ∘ processPast X)
    (hfin : transferEntropy T Z P ≠ ∞) (heq : transferEntropy T Z P = transferEntropy X Z P) :
    condMutualInfoRV (processPast X) (processCurr Z)
      (fun ω ↦ (processPast T ω, processPast Z ω)) P = 0 := by
  have hchain := transferEntropy_eq_add_condMutualInfo_of_past_comp hX hZ hf hpast
  rw [← heq] at hchain
  exact WithTop.add_left_cancel hfin (hchain.symm.trans (add_zero _).symm)

/-- **Finite-alphabet entropy lower bound for causal sufficient statistics**: if `T` is a causal
sufficient statistic for `X` with respect to `Z` on finite standard Borel alphabets `τX` and `γ`,
then $(\mathbb{TE}(X \to Z))_{\mathbb{R}} \le H(T^{n-1} \mid Z^{n-1}) \le H(T^{n-1})$. -/
theorem IsCausalSufficientStat.toReal_transferEntropy_le_condEntropy_past
    [Fintype τX] [Fintype γ] {X : Fin (n + 1) → Ω → α} {Z : Fin (n + 1) → Ω → γ}
    {T : Fin (n + 1) → Ω → τX} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : ∀ k, AEMeasurable (Z k) P) (hT : ∀ k, AEMeasurable (T k) P)
    (h : IsCausalSufficientStat X Z T P) :
    (transferEntropy X Z P).toReal ≤ condEntropyRVReal (processPast T) (processPast Z) P ∧
      condEntropyRVReal (processPast T) (processPast Z) P ≤
        shannonEntropyRVReal (processPast T) P := by
  refine ⟨?_, condEntropyRVReal_le_shannonEntropyRVReal (aemeasurable_processPast hT)
    (aemeasurable_processPast hZ)⟩
  rw [← h.transferEntropy_eq, toReal_transferEntropy_eq_condMutualInfoRVReal hT hZ,
    condMutualInfoRVReal_eq_cond_sub (aemeasurable_processPast hT) (aemeasurable_processCurr hZ)
      (aemeasurable_processPast hZ)]
  linarith [condEntropyRVReal_nonneg (processPast T)
    (fun ω ↦ (processCurr Z ω, processPast Z ω)) P]

end CausalSufficientStats

/-! ### 2. Directed redundancy and Lemma 1 (fixed horizon and process-wide) -/

section DirectedRedundancyCalculus

variable {n : ℕ} {Ω φType α β γ τX τY : Type*} [MeasurableSpace Ω]
  [MeasurableSpace φType] [StandardBorelSpace φType] [Nonempty φType]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
  [MeasurableSpace τX] [StandardBorelSpace τX] [Nonempty τX]
  [MeasurableSpace τY] [StandardBorelSpace τY] [Nonempty τY]

/-- Including feedback/external-input terms $I(\phi; T_{XZ})$ and $I(\phi; T_{YZ})$ cannot
increase the directed redundancy. -/
theorem directedRedundancyExt_le_directedRedundancy (φ : Fin (n + 1) → Ω → φType)
    (Z : Fin (n + 1) → Ω → γ) (T_XZ : Fin (n + 1) → Ω → τX) (T_YZ : Fin (n + 1) → Ω → τY)
    (P : Measure Ω) [IsFiniteMeasure P] :
    directedRedundancyExt φ Z T_XZ T_YZ P ≤ directedRedundancy φ Z T_XZ T_YZ P := by
  rw [directedRedundancyExt_def]; exact min_le_left _ _

/-- Symmetry of `directedRedundancyUpperBound` under swapping $X$ and $Y$. -/
theorem directedRedundancyUpperBound_symm (φ : Fin (n + 1) → Ω → φType)
    (X : Fin (n + 1) → Ω → α) (Y : Fin (n + 1) → Ω → β) (Z : Fin (n + 1) → Ω → γ)
    (P : Measure Ω) [IsFiniteMeasure P] :
    directedRedundancyUpperBound φ X Y Z P = directedRedundancyUpperBound φ Y X Z P := by
  simp only [directedRedundancyUpperBound_def]; ac_rfl

/-- Symmetry of `directedRedundancy` under swapping $T_{XZ}$ and $T_{YZ}$. -/
theorem directedRedundancy_symm {φ : Fin (n + 1) → Ω → φType}
    {Z : Fin (n + 1) → Ω → γ} {T_XZ : Fin (n + 1) → Ω → τX} {T_YZ : Fin (n + 1) → Ω → τY}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hTX : ∀ k, AEMeasurable (T_XZ k) P) (hTY : ∀ k, AEMeasurable (T_YZ k) P) :
    directedRedundancy φ Z T_XZ T_YZ P = directedRedundancy φ Z T_YZ T_XZ P := by
  simp only [directedRedundancy_def,
    mutualInfoRV_comm (aemeasurable_processTuple hTX) (aemeasurable_processTuple hTY)]
  ac_rfl

/-- **Lemma 1 under process replacement ($T_{XZ} = X$, $T_{YZ} = Y$)**: when $T_{XZ}$ and $T_{YZ}$
are replaced by their corresponding processes $X$ and $Y$ (which are canonical causal sufficient
statistics by `isCausalSufficientStat_self`), `directedRedundancy φ Z X Y P` is unconditionally
bounded above by `directedRedundancyUpperBound φ X Y Z P`. -/
theorem directedRedundancy_self_le_upperBound (φ : Fin (n + 1) → Ω → φType)
    (X : Fin (n + 1) → Ω → α) (Y : Fin (n + 1) → Ω → β) (Z : Fin (n + 1) → Ω → γ)
    (P : Measure Ω) [IsFiniteMeasure P] :
    directedRedundancy φ Z X Y P ≤ directedRedundancyUpperBound φ X Y Z P := by
  simp only [directedRedundancy_def, directedRedundancyUpperBound_def]
  exact min_le_min_left _
    (min_le_min_left _ (min_le_min_left _ (min_le_min_left _ (min_le_left _ _))))

/-- **Unconditional three-term upper bound for arbitrary causal sufficient statistics**: for any
causal sufficient statistics $T_{XZ}$ of $X$ and $T_{YZ}$ of $Y$ with respect to $Z$,
$I^{\mathrm{red}}(X; Y; Z) \le \min\bigl(\mathbb{TE}(\phi \to Z), \mathbb{TE}(X \to Z),
\mathbb{TE}(Y \to Z)\bigr)$. -/
theorem directedRedundancy_le_three_term_min {φ : Fin (n + 1) → Ω → φType}
    {X : Fin (n + 1) → Ω → α} {Y : Fin (n + 1) → Ω → β} {Z : Fin (n + 1) → Ω → γ}
    {T_XZ : Fin (n + 1) → Ω → τX} {T_YZ : Fin (n + 1) → Ω → τY}
    {P : Measure Ω} [IsFiniteMeasure P]
    (hTX : IsCausalSufficientStat X Z T_XZ P) (hTY : IsCausalSufficientStat Y Z T_YZ P) :
    directedRedundancy φ Z T_XZ T_YZ P ≤
      min (transferEntropy φ Z P) (min (transferEntropy X Z P) (transferEntropy Y Z P)) := by
  rw [directedRedundancy_def, hTX.transferEntropy_eq, hTY.transferEntropy_eq]
  refine le_min (min_le_left _ _) (le_min ?_ ?_)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))

/-- **Repaired Lemma 1 for general causal sufficient statistics**: for any causal sufficient
statistics $T_{XZ}, T_{YZ}$ satisfying $\mathbb{TE}(\phi \to T_{XZ}) \le \mathbb{TE}(\phi \to X)$
and $\mathbb{TE}(\phi \to T_{YZ}) \le \mathbb{TE}(\phi \to Y)$,
$I^{\mathrm{red}}(X; Y; Z) \le \mathrm{directedRedundancyUpperBound}(\phi, X, Y, Z, P)$. -/
theorem directedRedundancy_le_upperBound {φ : Fin (n + 1) → Ω → φType}
    {X : Fin (n + 1) → Ω → α} {Y : Fin (n + 1) → Ω → β} {Z : Fin (n + 1) → Ω → γ}
    {T_XZ : Fin (n + 1) → Ω → τX} {T_YZ : Fin (n + 1) → Ω → τY}
    {P : Measure Ω} [IsFiniteMeasure P]
    (hTX : IsCausalSufficientStat X Z T_XZ P) (hTY : IsCausalSufficientStat Y Z T_YZ P)
    (hφX : transferEntropy φ T_XZ P ≤ transferEntropy φ X P)
    (hφY : transferEntropy φ T_YZ P ≤ transferEntropy φ Y P) :
    directedRedundancy φ Z T_XZ T_YZ P ≤ directedRedundancyUpperBound φ X Y Z P := by
  rw [directedRedundancy_def, directedRedundancyUpperBound_def,
    hTX.transferEntropy_eq, hTY.transferEntropy_eq]
  exact min_le_min_left _ (min_le_min hφX (min_le_min hφY (min_le_min_left _ (min_le_left _ _))))

/-- Process-wide (`∀ k`) version of `directedRedundancy_self_le_upperBound` on `prefixSlice`. -/
theorem directedRedundancyProcess_self_le_upperBound (φ : ℕ → Ω → φType)
    (X : ℕ → Ω → α) (Y : ℕ → Ω → β) (Z : ℕ → Ω → γ) (P : Measure Ω) [IsFiniteMeasure P]
    (k : ℕ) :
    directedRedundancy (prefixSlice φ k) (prefixSlice Z k) (prefixSlice X k)
        (prefixSlice Y k) P ≤
      directedRedundancyUpperBound (prefixSlice φ k) (prefixSlice X k) (prefixSlice Y k)
        (prefixSlice Z k) P :=
  directedRedundancy_self_le_upperBound _ _ _ _ P

/-- Process-wide (`∀ k`) unconditional 3-term upper bound under `IsCausalSufficientStatProcess`. -/
theorem directedRedundancyProcess_le_three_term_min {φ : ℕ → Ω → φType}
    {X : ℕ → Ω → α} {Y : ℕ → Ω → β} {Z : ℕ → Ω → γ}
    {T_XZ : ℕ → Ω → τX} {T_YZ : ℕ → Ω → τY} {P : Measure Ω} [IsFiniteMeasure P]
    (hTX : IsCausalSufficientStatProcess X Z T_XZ P)
    (hTY : IsCausalSufficientStatProcess Y Z T_YZ P) (k : ℕ) :
    directedRedundancy (prefixSlice φ k) (prefixSlice Z k) (prefixSlice T_XZ k)
        (prefixSlice T_YZ k) P ≤
      min (transferEntropy (prefixSlice φ k) (prefixSlice Z k) P)
        (min (transferEntropy (prefixSlice X k) (prefixSlice Z k) P)
          (transferEntropy (prefixSlice Y k) (prefixSlice Z k) P)) :=
  directedRedundancy_le_three_term_min (hTX.apply k) (hTY.apply k)

/-- Process-wide (`∀ k`) repaired Lemma 1 under `IsCausalSufficientStatProcess`. -/
theorem directedRedundancyProcess_le_upperBound {φ : ℕ → Ω → φType}
    {X : ℕ → Ω → α} {Y : ℕ → Ω → β} {Z : ℕ → Ω → γ}
    {T_XZ : ℕ → Ω → τX} {T_YZ : ℕ → Ω → τY} {P : Measure Ω} [IsFiniteMeasure P]
    (hTX : IsCausalSufficientStatProcess X Z T_XZ P)
    (hTY : IsCausalSufficientStatProcess Y Z T_YZ P) (k : ℕ)
    (hφX : transferEntropy (prefixSlice φ k) (prefixSlice T_XZ k) P ≤
      transferEntropy (prefixSlice φ k) (prefixSlice X k) P)
    (hφY : transferEntropy (prefixSlice φ k) (prefixSlice T_YZ k) P ≤
      transferEntropy (prefixSlice φ k) (prefixSlice Y k) P) :
    directedRedundancy (prefixSlice φ k) (prefixSlice Z k) (prefixSlice T_XZ k)
        (prefixSlice T_YZ k) P ≤
      directedRedundancyUpperBound (prefixSlice φ k) (prefixSlice X k) (prefixSlice Y k)
        (prefixSlice Z k) P :=
  directedRedundancy_le_upperBound (hTX.apply k) (hTY.apply k) hφX hφY

end DirectedRedundancyCalculus

end Papers.arxiv_2501_16762

end
