module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexuan Liu, Yuning Yang, Tiancheng Zhao,
   "Curating Always-Loaded Context for LLM Agents: A Capacitated Assortment Model with Censored
   Feedback", arXiv:2610.11007 (v1), https://arxiv.org/abs/2610.11007. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2610_11007.Structure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deletion-Stable Sharpened Size Bounds

Formalizes deletion stability, the single-deletion gross-value identity, the sharpened size bound,
and the two-item signed-gain counterexample from Appendix A.3 of Zexuan Liu, Yuning Yang, and
Tiancheng Zhao, *Curating Always-Loaded Context for LLM Agents: A Capacitated Assortment Model with
Censored Feedback* (`arXiv:2610.11007v1`), under standard Lean axioms.

## Main declarations

- `IsDeletionStableAt`, `AssortmentModel.IsOptimalFileAt`,
  `AssortmentModel.IsUncappedOptimalFileAt`, `AssortmentModel.IsDeletionStableAt`,
  `IsOptimalFile.isDeletionStableAt`: deletion stability at token price $\mu$ and satisfaction by
  nonempty optimal files.
- `SharedDilutionModel.weightedIntrinsicValue`, `SharedDilutionModel.maxFileLoad`,
  `SharedDilutionModel.singleDeletionDefect`, `SharedDilutionModel.totalDeletionDefect`,
  `SharedDilutionModel.sharpCapacityTerm`, `SharedDilutionModel.grossValue_sub_grossValue_erase`:
  single-deletion quantities $e_i(S)$, $E(S)$, $X_g(S)$, and single-deletion gross-value identity.
- `SharedDilutionModel.supSharpCapacityTerm`, `SharedDilutionModel.sharpCostBound`: sharpened
  capacity constant $\bar X_g$, cost bound $a_g = \bar w \bar X_g$, and sharpened size bounds.
- `signedGainCounterexample`: two-item shared-dilution instance with negative item values
  showing deletion stability alone does not force $R_0(S) > 0$ when $g(A) E(S) > 1$.

## Source correspondence

- Deletion stability, single-deletion identity, sharpened size bound, and signed-gain
  counterexample: Appendix A.3 (`\label{app:sharp}`, `\label{lem:single}`, `\label{prop:sharp}`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_11007

/-! ### Deletion Stability and Arbitrary-Price Optimality -/

/-- A file $S$ is deletion-stable at price $\mu$ if $S \ne \emptyset$ and
$R_\mu(S \setminus \{i\}) \le R_\mu(S)$ for all $i \in S$. -/
def IsDeletionStableAt (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (μ : ℝ) (S : Finset ℕ) : Prop :=
  S.Nonempty ∧ ∀ i ∈ S, netValue c w q μ (S.erase i) ≤ netValue c w q μ S

/-- Definitional unfolding lemma for `IsDeletionStableAt`. -/
theorem isDeletionStableAt_def (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (μ : ℝ) (S : Finset ℕ) :
    IsDeletionStableAt c w q μ S ↔
      S.Nonempty ∧ ∀ i ∈ S, netValue c w q μ (S.erase i) ≤ netValue c w q μ S := Iff.rfl

/-- Every nonempty optimal file at price $\mu$ under any budget $B$ is deletion-stable at $\mu$. -/
theorem IsOptimalFile.isDeletionStableAt {c w : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i)
    {q : Finset ℕ → ℕ → ℝ} {μ B : ℝ} {N : ℕ} {S : Finset ℕ}
    (hOpt : IsOptimalFile c w q μ B N S) (hS : S.Nonempty) : IsDeletionStableAt c w q μ S :=
  ⟨hS, fun i _ ↦ hOpt.erase_le hc i⟩

/-- Every nonempty uncapped optimal file at price $\mu$ is deletion-stable at $\mu$. -/
theorem IsUncappedOptimalFile.isDeletionStableAt {c w : ℕ → ℝ} {q : Finset ℕ → ℕ → ℝ} {μ : ℝ}
    {N : ℕ} {S : Finset ℕ} (hOpt : IsUncappedOptimalFile c w q μ N S) (hS : S.Nonempty) :
    IsDeletionStableAt c w q μ S :=
  ⟨hS, fun i _ ↦ hOpt.2 (S.erase i) (Finset.Subset.trans (Finset.erase_subset i S) hOpt.1)⟩

namespace AssortmentModel

/-- Optimality of a file $S$ under `M` for pool horizon $N$ and budget $B$ at price $\mu$. -/
def IsOptimalFileAt (M : AssortmentModel) (μ B : ℝ) (N : ℕ) (S : Finset ℕ) : Prop :=
  Papers.arxiv_2610_11007.IsOptimalFile M.tokenCost M.itemValue M.compliance μ B N S

/-- Definitional unfolding lemma for `AssortmentModel.IsOptimalFileAt`. -/
theorem isOptimalFileAt_def (M : AssortmentModel) (μ B : ℝ) (N : ℕ) (S : Finset ℕ) :
    M.IsOptimalFileAt μ B N S ↔ Papers.arxiv_2610_11007.IsOptimalFile
      M.tokenCost M.itemValue M.compliance μ B N S := Iff.rfl

/-- Evaluating `IsOptimalFileAt` at `M.tokenPrice` recovers `IsOptimalFile`. -/
@[simp] theorem isOptimalFileAt_tokenPrice (M : AssortmentModel) (B : ℝ) (N : ℕ) (S : Finset ℕ) :
    M.IsOptimalFileAt M.tokenPrice B N S ↔ M.IsOptimalFile B N S := Iff.rfl

/-- Uncapped optimality of a file $S$ under `M` for pool horizon $N$ at price $\mu$. -/
def IsUncappedOptimalFileAt (M : AssortmentModel) (μ : ℝ) (N : ℕ) (S : Finset ℕ) : Prop :=
  Papers.arxiv_2610_11007.IsUncappedOptimalFile M.tokenCost M.itemValue M.compliance μ N S

/-- Definitional unfolding lemma for `AssortmentModel.IsUncappedOptimalFileAt`. -/
theorem isUncappedOptimalFileAt_def (M : AssortmentModel) (μ : ℝ) (N : ℕ) (S : Finset ℕ) :
    M.IsUncappedOptimalFileAt μ N S ↔ Papers.arxiv_2610_11007.IsUncappedOptimalFile
      M.tokenCost M.itemValue M.compliance μ N S := Iff.rfl

/-- Evaluating `IsUncappedOptimalFileAt` at `M.tokenPrice` recovers `IsUncappedOptimalFile`. -/
@[simp] theorem isUncappedOptimalFileAt_tokenPrice (M : AssortmentModel) (N : ℕ) (S : Finset ℕ) :
    M.IsUncappedOptimalFileAt M.tokenPrice N S ↔ M.IsUncappedOptimalFile N S := Iff.rfl

/-- Deletion stability of a file $S$ under `M` at token price $\mu$. -/
def IsDeletionStableAt (M : AssortmentModel) (μ : ℝ) (S : Finset ℕ) : Prop :=
  Papers.arxiv_2610_11007.IsDeletionStableAt M.tokenCost M.itemValue M.compliance μ S

/-- Definitional unfolding lemma for `AssortmentModel.IsDeletionStableAt`. -/
theorem isDeletionStableAt_def (M : AssortmentModel) (μ : ℝ) (S : Finset ℕ) :
    M.IsDeletionStableAt μ S ↔ Papers.arxiv_2610_11007.IsDeletionStableAt
      M.tokenCost M.itemValue M.compliance μ S := Iff.rfl

/-- A deletion-stable file under `M` is nonempty. -/
theorem IsDeletionStableAt.nonempty {M : AssortmentModel} {μ : ℝ} {S : Finset ℕ}
    (h : M.IsDeletionStableAt μ S) : S.Nonempty := h.1

/-- Deleting any member from a deletion-stable file under `M` does not increase net value. -/
theorem IsDeletionStableAt.erase_le {M : AssortmentModel} {μ : ℝ} {S : Finset ℕ}
    (h : M.IsDeletionStableAt μ S) {i : ℕ} (hi : i ∈ S) :
    M.netValueAt μ (S.erase i) ≤ M.netValueAt μ S := h.2 i hi

/-- Every nonempty optimal file at price $\mu$ under `M` is deletion-stable at $\mu$. -/
theorem IsOptimalFileAt.isDeletionStableAt {M : AssortmentModel} {μ B : ℝ} {N : ℕ} {S : Finset ℕ}
    (hOpt : M.IsOptimalFileAt μ B N S) (hS : S.Nonempty) : M.IsDeletionStableAt μ S :=
  Papers.arxiv_2610_11007.IsOptimalFile.isDeletionStableAt M.tokenCost_nonneg hOpt hS

/-- Every nonempty optimal file under `M` is deletion-stable at `M.tokenPrice`. -/
theorem IsOptimalFile.isDeletionStableAt {M : AssortmentModel} {B : ℝ} {N : ℕ} {S : Finset ℕ}
    (hOpt : M.IsOptimalFile B N S) (hS : S.Nonempty) : M.IsDeletionStableAt M.tokenPrice S :=
  Papers.arxiv_2610_11007.IsOptimalFile.isDeletionStableAt M.tokenCost_nonneg hOpt hS

end AssortmentModel

/-! ### Single-Deletion Quantities and Single-Deletion Identity -/

namespace SharedDilutionModel

/-- Weighted intrinsic value $W(S) = \sum_{i \in S} w_i \theta_i$ of a file $S$. -/
def weightedIntrinsicValue (M : SharedDilutionModel) (S : Finset ℕ) : ℝ :=
  ∑ i ∈ S, M.toAssortmentModel.itemValue i * M.intrinsicCompliance i

/-- Definitional unfolding lemma for `SharedDilutionModel.weightedIntrinsicValue`. -/
theorem weightedIntrinsicValue_def (M : SharedDilutionModel) (S : Finset ℕ) :
    M.weightedIntrinsicValue S =
      ∑ i ∈ S, M.toAssortmentModel.itemValue i * M.intrinsicCompliance i := rfl

/-- The empty file has zero weighted intrinsic value. -/
@[simp] theorem weightedIntrinsicValue_empty (M : SharedDilutionModel) :
    M.weightedIntrinsicValue ∅ = 0 := by simp [weightedIntrinsicValue_def]

/-- Weighted intrinsic value of a singleton file. -/
@[simp] theorem weightedIntrinsicValue_singleton (M : SharedDilutionModel) (i : ℕ) :
    M.weightedIntrinsicValue {i} = M.toAssortmentModel.itemValue i * M.intrinsicCompliance i := by
  simp [weightedIntrinsicValue_def]

/-- Weighted intrinsic value after erasing an element from a file. -/
theorem weightedIntrinsicValue_erase (M : SharedDilutionModel) {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) :
    M.weightedIntrinsicValue (S.erase i) =
      M.weightedIntrinsicValue S - M.toAssortmentModel.itemValue i * M.intrinsicCompliance i := by
  rw [weightedIntrinsicValue_def, weightedIntrinsicValue_def, Finset.sum_erase_eq_sub hi]

/-- Under shared dilution, gross value equals $g(A(S)) W(S)$. -/
theorem grossValue_eq_mul_weightedIntrinsicValue (M : SharedDilutionModel) (S : Finset ℕ) :
    M.toAssortmentModel.grossValue S =
      M.dilutionCurve (M.fileLoad S) * M.weightedIntrinsicValue S := by
  rw [M.grossValue_eq S, weightedIntrinsicValue_def]

/-- Maximum instruction attention load $a^S_{\max} = \max_{i \in S} a_i$ of a nonempty file. -/
def maxFileLoad (M : SharedDilutionModel) (S : Finset ℕ) (hS : S.Nonempty) : ℝ :=
  S.sup' hS M.attentionLoad

/-- Definitional unfolding lemma for `SharedDilutionModel.maxFileLoad`. -/
theorem maxFileLoad_def (M : SharedDilutionModel) (S : Finset ℕ) (hS : S.Nonempty) :
    M.maxFileLoad S hS = S.sup' hS M.attentionLoad := rfl

/-- Maximum instruction attention load of a singleton file. -/
@[simp] theorem maxFileLoad_singleton (M : SharedDilutionModel) (i : ℕ) :
    M.maxFileLoad {i} (Finset.singleton_nonempty i) = M.attentionLoad i := by simp [maxFileLoad_def]

/-- Every instruction in a nonempty file has load at most $a^S_{\max}$. -/
theorem attentionLoad_le_maxFileLoad (M : SharedDilutionModel) {S : Finset ℕ} (hS : S.Nonempty)
    {i : ℕ} (hi : i ∈ S) : M.attentionLoad i ≤ M.maxFileLoad S hS := Finset.le_sup' _ hi

/-- A nonempty file attains its maximum instruction attention load at some member. -/
theorem exists_mem_eq_maxFileLoad (M : SharedDilutionModel) (S : Finset ℕ) (hS : S.Nonempty) :
    ∃ i ∈ S, M.attentionLoad i = M.maxFileLoad S hS := by
  obtain ⟨i, hi, hiEq⟩ := Finset.exists_mem_eq_sup' hS M.attentionLoad; exact ⟨i, hi, hiEq.symm⟩

/-- File attention load after erasing an instruction from a file. -/
theorem fileLoad_erase (M : SharedDilutionModel) {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) :
    M.fileLoad (S.erase i) = M.fileLoad S - M.attentionLoad i := by
  rw [fileLoad_def, fileLoad_def, Finset.sum_erase_eq_sub hi]

/-- The residual file load $A(S) - a^S_{\max}$ of a nonempty file is nonnegative. -/
theorem fileLoad_sub_maxFileLoad_nonneg (M : SharedDilutionModel) (S : Finset ℕ)
    (hS : S.Nonempty) : 0 ≤ M.fileLoad S - M.maxFileLoad S hS := by
  obtain ⟨i, hi, hiEq⟩ := M.exists_mem_eq_maxFileLoad S hS
  rw [← hiEq, ← M.fileLoad_erase hi]; exact M.fileLoad_nonneg (S.erase i)

/-- Single-deletion dilution defect
$e_i(S) = \frac{1}{\theta_i}\big(\frac{1}{g(A(S))} - \frac{1}{g(A(S \setminus \{i\}))}\big)$. -/
noncomputable def singleDeletionDefect (M : SharedDilutionModel) (S : Finset ℕ) (i : ℕ) : ℝ :=
  (1 / M.intrinsicCompliance i) *
    (1 / M.dilutionCurve (M.fileLoad S) - 1 / M.dilutionCurve (M.fileLoad (S.erase i)))

/-- Definitional unfolding lemma for `SharedDilutionModel.singleDeletionDefect`. -/
theorem singleDeletionDefect_def (M : SharedDilutionModel) (S : Finset ℕ) (i : ℕ) :
    M.singleDeletionDefect S i = (1 / M.intrinsicCompliance i) *
      (1 / M.dilutionCurve (M.fileLoad S) - 1 / M.dilutionCurve (M.fileLoad (S.erase i))) := rfl

/-- Single-deletion dilution defect $e_i(S)$ is always nonnegative. -/
theorem nonneg_singleDeletionDefect (M : SharedDilutionModel) (S : Finset ℕ) (i : ℕ) :
    0 ≤ M.singleDeletionDefect S i := by
  rw [singleDeletionDefect_def]
  exact mul_nonneg (le_of_lt (one_div_pos.mpr (M.intrinsicCompliance_pos i))) (sub_nonneg.mpr
    (one_div_le_one_div_of_le (M.dilutionCurve_pos _ (M.fileLoad_nonneg S))
      (M.dilutionCurve_antitone (M.fileLoad_nonneg (S.erase i)) (M.fileLoad_nonneg S)
        (M.fileLoad_mono (Finset.erase_subset i S)))))

/-- Total deletion dilution defect $E(S) = \sum_{i \in S} \theta_i e_i(S)$. -/
noncomputable def totalDeletionDefect (M : SharedDilutionModel) (S : Finset ℕ) : ℝ :=
  ∑ i ∈ S, M.intrinsicCompliance i * M.singleDeletionDefect S i

/-- Definitional unfolding lemma for `SharedDilutionModel.totalDeletionDefect`. -/
theorem totalDeletionDefect_def (M : SharedDilutionModel) (S : Finset ℕ) :
    M.totalDeletionDefect S = ∑ i ∈ S, M.intrinsicCompliance i * M.singleDeletionDefect S i := rfl

/-- Total deletion dilution defect $E(S)$ is always nonnegative. -/
theorem nonneg_totalDeletionDefect (M : SharedDilutionModel) (S : Finset ℕ) :
    0 ≤ M.totalDeletionDefect S := Finset.sum_nonneg fun i _ ↦
  mul_nonneg (le_of_lt (M.intrinsicCompliance_pos i)) (M.nonneg_singleDeletionDefect S i)

/-- Simplified sum representation of $E(S)$ after canceling intrinsic compliances. -/
theorem totalDeletionDefect_eq_sum (M : SharedDilutionModel) (S : Finset ℕ) :
    M.totalDeletionDefect S = ∑ i ∈ S,
      (1 / M.dilutionCurve (M.fileLoad S) - 1 / M.dilutionCurve (M.fileLoad (S.erase i))) := by
  rw [totalDeletionDefect_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [singleDeletionDefect_def]
  have hNe : M.intrinsicCompliance i ≠ 0 := ne_of_gt (M.intrinsicCompliance_pos i); field_simp

/-- Total deletion defect of a singleton file $\{i\}$ is $1 / g(a_i) - 1$. -/
@[simp] theorem totalDeletionDefect_singleton (M : SharedDilutionModel) (i : ℕ) :
    M.totalDeletionDefect {i} = 1 / M.dilutionCurve (M.attentionLoad i) - 1 := by
  rw [totalDeletionDefect_eq_sum]; simp [M.dilutionCurve_zero]

/-- Sharpened capacity term
$X_g(S) = \Theta(S)\, g(A(S) - a^S_{\max})\, [1 - g(A(S)) E(S)]$. -/
noncomputable def sharpCapacityTerm (M : SharedDilutionModel) (S : Finset ℕ) (hS : S.Nonempty) :
    ℝ :=
  M.totalIntrinsic S * M.dilutionCurve (M.fileLoad S - M.maxFileLoad S hS) *
    (1 - M.dilutionCurve (M.fileLoad S) * M.totalDeletionDefect S)

/-- Definitional unfolding lemma for `SharedDilutionModel.sharpCapacityTerm`. -/
theorem sharpCapacityTerm_def (M : SharedDilutionModel) (S : Finset ℕ) (hS : S.Nonempty) :
    M.sharpCapacityTerm S hS = M.totalIntrinsic S *
      M.dilutionCurve (M.fileLoad S - M.maxFileLoad S hS) *
        (1 - M.dilutionCurve (M.fileLoad S) * M.totalDeletionDefect S) := rfl

/-- Sharpened capacity term of a singleton file $\{i\}$ equals $\theta_i g(a_i)$. -/
@[simp] theorem sharpCapacityTerm_singleton (M : SharedDilutionModel) (i : ℕ) :
    M.sharpCapacityTerm {i} (Finset.singleton_nonempty i) =
      M.intrinsicCompliance i * M.dilutionCurve (M.attentionLoad i) := by
  rw [sharpCapacityTerm_def]
  simp only [totalIntrinsic_singleton, fileLoad_singleton, maxFileLoad_singleton, sub_self,
    M.dilutionCurve_zero, mul_one, totalDeletionDefect_singleton]
  have hgNe : M.dilutionCurve (M.attentionLoad i) ≠ 0 :=
    ne_of_gt (M.dilutionCurve_pos _ (le_of_lt (M.attentionLoad_pos i)))
  field_simp; ring

/-- Sharpened capacity term of a singleton file is strictly positive. -/
theorem sharpCapacityTerm_pos_singleton (M : SharedDilutionModel) (i : ℕ) :
    0 < M.sharpCapacityTerm {i} (Finset.singleton_nonempty i) :=
  (sharpCapacityTerm_singleton M i) ▸ mul_pos (M.intrinsicCompliance_pos i)
    (M.dilutionCurve_pos _ (le_of_lt (M.attentionLoad_pos i)))

/-- Single-deletion gross-value identity: for any $i \in S$,
$R_0(S) - R_0(S \setminus \{i\}) = \theta_i g(A(S \setminus \{i\})) [w_i - R_0(S) e_i(S)]$. -/
theorem grossValue_sub_grossValue_erase (M : SharedDilutionModel) {S : Finset ℕ} {i : ℕ}
    (hi : i ∈ S) :
    M.toAssortmentModel.grossValue S - M.toAssortmentModel.grossValue (S.erase i) =
      M.intrinsicCompliance i * M.dilutionCurve (M.fileLoad (S.erase i)) *
        (M.toAssortmentModel.itemValue i -
          M.toAssortmentModel.grossValue S * M.singleDeletionDefect S i) := by
  rw [M.grossValue_eq_mul_weightedIntrinsicValue S,
    M.grossValue_eq_mul_weightedIntrinsicValue (S.erase i),
    M.weightedIntrinsicValue_erase hi, singleDeletionDefect_def]
  have hThetaNe : M.intrinsicCompliance i ≠ 0 := ne_of_gt (M.intrinsicCompliance_pos i)
  have hgANe : M.dilutionCurve (M.fileLoad S) ≠ 0 :=
    ne_of_gt (M.dilutionCurve_pos _ (M.fileLoad_nonneg S))
  have hgEraseNe : M.dilutionCurve (M.fileLoad (S.erase i)) ≠ 0 :=
    ne_of_gt (M.dilutionCurve_pos _ (M.fileLoad_nonneg (S.erase i)))
  field_simp; ring

/-- Single-deletion net-value identity at token price $\mu$. -/
theorem netValueAt_sub_netValueAt_erase (M : SharedDilutionModel) (μ : ℝ) {S : Finset ℕ}
    {i : ℕ} (hi : i ∈ S) :
    M.toAssortmentModel.netValueAt μ S - M.toAssortmentModel.netValueAt μ (S.erase i) =
      M.intrinsicCompliance i * M.dilutionCurve (M.fileLoad (S.erase i)) *
        (M.toAssortmentModel.itemValue i -
          M.toAssortmentModel.grossValue S * M.singleDeletionDefect S i) -
        μ * M.tokenCost i := by
  have hGross := M.grossValue_sub_grossValue_erase hi
  have hCost : M.fileCost (S.erase i) = M.fileCost S - M.tokenCost i := by
    rw [fileCost_def, fileCost_def]
    exact fileCost_erase M.tokenCost hi
  rw [AssortmentModel.netValueAt_def, AssortmentModel.netValueAt_def,
    Papers.arxiv_2610_11007.netValue_def, Papers.arxiv_2610_11007.netValue_def,
    ← AssortmentModel.grossValue_def, ← AssortmentModel.grossValue_def,
    ← AssortmentModel.fileCost_def, ← AssortmentModel.fileCost_def,
    toAssortmentModel_fileCost, toAssortmentModel_fileCost, hCost]
  linarith

/-! ### Sharpened Size Bound -/

/-- Set of sharpened capacity terms $X_g(S)$ over nonempty files with $w_i > 0$ on $S$. -/
def sharpCapacityTermSet (M : SharedDilutionModel) : Set ℝ :=
  {x : ℝ | ∃ (S : Finset ℕ) (hS : S.Nonempty),
    (∀ i ∈ S, 0 < M.toAssortmentModel.itemValue i) ∧ M.sharpCapacityTerm S hS = x}

/-- Definitional unfolding lemma for `SharedDilutionModel.sharpCapacityTermSet`. -/
theorem sharpCapacityTermSet_def (M : SharedDilutionModel) : M.sharpCapacityTermSet =
    {x : ℝ | ∃ (S : Finset ℕ) (hS : S.Nonempty),
      (∀ i ∈ S, 0 < M.toAssortmentModel.itemValue i) ∧ M.sharpCapacityTerm S hS = x} := rfl

/-- Supremum $\bar X_g = \sup\{X_g(S) : S \ne \emptyset,\ \forall i \in S,\ w_i > 0\}$. -/
noncomputable def supSharpCapacityTerm (M : SharedDilutionModel) : ℝ :=
  sSup {x : ℝ | ∃ (S : Finset ℕ) (hS : S.Nonempty),
    (∀ i ∈ S, 0 < M.toAssortmentModel.itemValue i) ∧ M.sharpCapacityTerm S hS = x}

/-- Definitional unfolding lemma for `SharedDilutionModel.supSharpCapacityTerm`. -/
theorem supSharpCapacityTerm_def (M : SharedDilutionModel) :
    M.supSharpCapacityTerm = sSup M.sharpCapacityTermSet := rfl

/-- Sharpened setup-cost bound $a_g = \bar w \bar X_g$. -/
noncomputable def sharpCostBound (M : SharedDilutionModel) : ℝ :=
  M.toAssortmentModel.maxItemValue * M.supSharpCapacityTerm

/-- Definitional unfolding lemma for `SharedDilutionModel.sharpCostBound`. -/
theorem sharpCostBound_def (M : SharedDilutionModel) :
    M.sharpCostBound = M.toAssortmentModel.maxItemValue * M.supSharpCapacityTerm := rfl

/-- The sharpened capacity constant $\bar X_g$ is always nonnegative. -/
theorem nonneg_supSharpCapacityTerm (M : SharedDilutionModel) : 0 ≤ M.supSharpCapacityTerm := by
  rw [supSharpCapacityTerm_def]
  by_cases hBdd : BddAbove M.sharpCapacityTermSet
  · by_cases hEmpty : M.sharpCapacityTermSet = ∅
    · rw [hEmpty, Real.sSup_empty]
    · obtain ⟨_, ⟨S, ⟨i₀, hi₀⟩, hwS, _⟩⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
      exact le_trans (le_of_lt (M.sharpCapacityTerm_pos_singleton i₀)) (le_csSup hBdd
        ⟨{i₀}, Finset.singleton_nonempty i₀,
          fun j hj ↦ (Finset.mem_singleton.mp hj) ▸ hwS i₀ hi₀, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hBdd]

/-- The sharpened setup-cost bound $a_g = \bar w \bar X_g$ is always nonnegative. -/
theorem nonneg_sharpCostBound (M : SharedDilutionModel) : 0 ≤ M.sharpCostBound :=
  mul_nonneg M.toAssortmentModel.nonneg_maxItemValue M.nonneg_supSharpCapacityTerm

private theorem dilutionCurve_sub_maxFileLoad_mul_le (M : SharedDilutionModel) (S : Finset ℕ)
    (hS : S.Nonempty) :
    M.dilutionCurve (M.fileLoad S - M.maxFileLoad S hS) *
        (1 - M.dilutionCurve (M.fileLoad S) * M.totalDeletionDefect S) ≤
      M.dilutionCurve (M.fileLoad S) := by
  obtain ⟨iMax, hiMax, hiMaxEq⟩ := M.exists_mem_eq_maxFileLoad S hS
  have hTermLe : M.intrinsicCompliance iMax * M.singleDeletionDefect S iMax ≤
      M.totalDeletionDefect S := Finset.single_le_sum (fun i _ ↦
    mul_nonneg (M.intrinsicCompliance_pos i).le (M.nonneg_singleDeletionDefect S i)) hiMax
  have hgPos := M.dilutionCurve_pos _ (M.fileLoad_nonneg S)
  have hgSubPos := M.dilutionCurve_pos _ (M.fileLoad_sub_maxFileLoad_nonneg S hS)
  have hThetaNe := (M.intrinsicCompliance_pos iMax).ne'
  have hgNe := hgPos.ne'; have hgSubNe := hgSubPos.ne'
  have h1 := mul_le_mul_of_nonneg_left hTermLe hgPos.le
  rw [singleDeletionDefect_def, M.fileLoad_erase hiMax, hiMaxEq] at h1
  rw [show M.dilutionCurve (M.fileLoad S) * (M.intrinsicCompliance iMax *
      ((1 / M.intrinsicCompliance iMax) * (1 / M.dilutionCurve (M.fileLoad S) -
        1 / M.dilutionCurve (M.fileLoad S - M.maxFileLoad S hS)))) =
      1 - M.dilutionCurve (M.fileLoad S) / M.dilutionCurve (M.fileLoad S - M.maxFileLoad S hS) by
    field_simp] at h1
  have h2 := mul_le_mul_of_nonneg_left (show 1 - M.dilutionCurve (M.fileLoad S) *
      M.totalDeletionDefect S ≤ M.dilutionCurve (M.fileLoad S) /
      M.dilutionCurve (M.fileLoad S - M.maxFileLoad S hS) by linarith) hgSubPos.le
  rwa [show M.dilutionCurve (M.fileLoad S - M.maxFileLoad S hS) * (M.dilutionCurve (M.fileLoad S) /
      M.dilutionCurve (M.fileLoad S - M.maxFileLoad S hS)) =
      M.dilutionCurve (M.fileLoad S) by field_simp] at h2

/-- For every nonempty file $S$, the sharpened capacity term satisfies $X_g(S) \le Q(S)$. -/
theorem sharpCapacityTerm_le_totalCompliance (M : SharedDilutionModel) (S : Finset ℕ)
    (hS : S.Nonempty) : M.sharpCapacityTerm S hS ≤ M.toAssortmentModel.totalCompliance S := by
  rw [sharpCapacityTerm_def, M.totalCompliance_eq S, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (M.dilutionCurve_sub_maxFileLoad_mul_le S hS) (M.totalIntrinsic_nonneg S)

/-- Under finite $\chi$ and $\bar G$, `M.sharpCapacityTermSet` is bounded above by $\chi \bar G$. -/
theorem bddAbove_sharpCapacityTermSet (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0)) :
    BddAbove M.sharpCapacityTermSet :=
  ⟨M.chi * M.GBar, fun _ ⟨S, hS, _, hEq⟩ ↦ hEq ▸ le_trans
    (M.sharpCapacityTerm_le_totalCompliance S hS) ((M.hasAttentionCapacity hChi hG).2 S)⟩

/-- Under finite $\chi$ and $\bar G$, $\bar X_g \le \chi \bar G$. -/
theorem supSharpCapacityTerm_le_chi_mul_GBar (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0)) :
    M.supSharpCapacityTerm ≤ M.chi * M.GBar := by
  rw [supSharpCapacityTerm_def]
  by_cases hEmpty : M.sharpCapacityTermSet = ∅
  · rw [hEmpty, Real.sSup_empty]; exact mul_nonneg M.nonneg_chi M.nonneg_GBar
  · exact csSup_le (Set.nonempty_iff_ne_empty.mpr hEmpty) fun _ ⟨S, hS, _, hEq⟩ ↦
      hEq ▸ le_trans (M.sharpCapacityTerm_le_totalCompliance S hS)
        ((M.hasAttentionCapacity hChi hG).2 S)

/-- Under finite $\chi$ and $\bar G$, $a_g \le \bar w \chi \bar G$. -/
theorem sharpCostBound_le (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0)) :
    M.sharpCostBound ≤ M.toAssortmentModel.maxItemValue * M.chi * M.GBar := by
  rw [sharpCostBound_def, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (M.supSharpCapacityTerm_le_chi_mul_GBar hChi hG) M.toAssortmentModel.nonneg_maxItemValue

/-- Sharpened size bound, part (i): on a file deletion-stable at $\mu > 0$,
$R_0(S) e_i(S) < w_i$. -/
theorem grossValue_mul_singleDeletionDefect_lt_itemValue (M : SharedDilutionModel) {μ : ℝ}
    (hMu : 0 < μ) {S : Finset ℕ} (hStab : M.toAssortmentModel.IsDeletionStableAt μ S)
    {i : ℕ} (hi : i ∈ S) :
    M.toAssortmentModel.grossValue S * M.singleDeletionDefect S i <
      M.toAssortmentModel.itemValue i := by
  have hDiff := sub_nonneg.mpr (hStab.erase_le hi)
  rw [M.netValueAt_sub_netValueAt_erase μ hi] at hDiff
  have hCostPos : 0 < μ * M.tokenCost i := mul_pos hMu (M.toAssortmentModel.tokenCost_pos i)
  have hFactor := mul_pos (M.intrinsicCompliance_pos i)
    (M.dilutionCurve_pos _ (M.fileLoad_nonneg (S.erase i)))
  have hProd : 0 < M.intrinsicCompliance i * M.dilutionCurve (M.fileLoad (S.erase i)) *
      (M.toAssortmentModel.itemValue i -
        M.toAssortmentModel.grossValue S * M.singleDeletionDefect S i) := by linarith
  linarith [pos_of_mul_pos_right hProd hFactor.le]

/-- Sharpened size bound, part (i): on a file deletion-stable at $\mu > 0$,
$W(S)\, [1 - g(A(S)) E(S)] > 0$. -/
theorem weightedIntrinsicValue_mul_one_sub_pos (M : SharedDilutionModel) {μ : ℝ} (hMu : 0 < μ)
    {S : Finset ℕ} (hStab : M.toAssortmentModel.IsDeletionStableAt μ S) :
    0 < M.weightedIntrinsicValue S *
      (1 - M.dilutionCurve (M.fileLoad S) * M.totalDeletionDefect S) := by
  have hSumLt := Finset.sum_lt_sum_of_nonempty hStab.nonempty fun i hi ↦ mul_lt_mul_of_pos_left
    (M.grossValue_mul_singleDeletionDefect_lt_itemValue hMu hStab hi) (M.intrinsicCompliance_pos i)
  have hLhsEq : ∑ i ∈ S, M.intrinsicCompliance i *
      (M.toAssortmentModel.grossValue S * M.singleDeletionDefect S i) =
      M.weightedIntrinsicValue S *
        (M.dilutionCurve (M.fileLoad S) * M.totalDeletionDefect S) := by
    rw [totalDeletionDefect_def, Finset.mul_sum, M.grossValue_eq_mul_weightedIntrinsicValue S,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hRhsEq : ∑ i ∈ S, M.intrinsicCompliance i * M.toAssortmentModel.itemValue i =
      M.weightedIntrinsicValue S := by
    rw [weightedIntrinsicValue_def]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hLhsEq, hRhsEq] at hSumLt; rw [mul_sub, mul_one]; linarith

/-- Sharpened size bound, part (i): if $S$ is deletion-stable at $\mu > 0$ and $g(A(S)) E(S) < 1$,
then $R_0(S) > 0$. -/
theorem grossValue_pos_of_isDeletionStableAt (M : SharedDilutionModel) {μ : ℝ} (hMu : 0 < μ)
    {S : Finset ℕ} (hStab : M.toAssortmentModel.IsDeletionStableAt μ S)
    (hDefect : M.dilutionCurve (M.fileLoad S) * M.totalDeletionDefect S < 1) :
    0 < M.toAssortmentModel.grossValue S := by
  have hWPos := pos_of_mul_pos_left (M.weightedIntrinsicValue_mul_one_sub_pos hMu hStab)
    (sub_pos.mpr hDefect).le
  rw [M.grossValue_eq_mul_weightedIntrinsicValue S]
  exact mul_pos (M.dilutionCurve_pos _ (M.fileLoad_nonneg S)) hWPos

/-- Sharpened size bound, part (i): if $S$ is deletion-stable at $\mu > 0$ and $g(A(S)) E(S) < 1$,
then $w_i > 0$ for all $i \in S$. -/
theorem itemValue_pos_of_isDeletionStableAt (M : SharedDilutionModel) {μ : ℝ} (hMu : 0 < μ)
    {S : Finset ℕ} (hStab : M.toAssortmentModel.IsDeletionStableAt μ S)
    (hDefect : M.dilutionCurve (M.fileLoad S) * M.totalDeletionDefect S < 1) :
    ∀ i ∈ S, 0 < M.toAssortmentModel.itemValue i := fun i hi ↦
  lt_of_le_of_lt (mul_nonneg (M.grossValue_pos_of_isDeletionStableAt hMu hStab hDefect).le
    (M.nonneg_singleDeletionDefect S i))
    (M.grossValue_mul_singleDeletionDefect_lt_itemValue hMu hStab hi)

/-- On any singleton file $\{i\}$, $g(A(\{i\})) E(\{i\}) = 1 - g(a_i) < 1$. -/
theorem dilutionCurve_mul_totalDeletionDefect_singleton_lt_one (M : SharedDilutionModel) (i : ℕ) :
    M.dilutionCurve (M.fileLoad {i}) * M.totalDeletionDefect {i} < 1 := by
  rw [fileLoad_singleton, totalDeletionDefect_singleton]
  have hgPos := M.dilutionCurve_pos _ (M.attentionLoad_pos i).le; have hgNe := hgPos.ne'
  rw [show M.dilutionCurve (M.attentionLoad i) * (1 / M.dilutionCurve (M.attentionLoad i) - 1) =
      1 - M.dilutionCurve (M.attentionLoad i) by field_simp]
  linarith

/-- Sharpened size bound, part (i) for singletons: if $|S| = 1$ and $S$ is deletion-stable at
$\mu > 0$, then $R_0(S) > 0$. -/
theorem grossValue_pos_of_card_eq_one (M : SharedDilutionModel) {μ : ℝ} (hMu : 0 < μ)
    {S : Finset ℕ} (hStab : M.toAssortmentModel.IsDeletionStableAt μ S) (hCard : S.card = 1) :
    0 < M.toAssortmentModel.grossValue S := by
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hCard
  exact M.grossValue_pos_of_isDeletionStableAt hMu hStab
    (M.dilutionCurve_mul_totalDeletionDefect_singleton_lt_one i)

/-- Sharpened size bound, part (i) for singletons: if $|S| = 1$ and $S$ is deletion-stable at
$\mu > 0$, then $w_i > 0$ on $S$. -/
theorem itemValue_pos_of_card_eq_one (M : SharedDilutionModel) {μ : ℝ} (hMu : 0 < μ)
    {S : Finset ℕ} (hStab : M.toAssortmentModel.IsDeletionStableAt μ S) (hCard : S.card = 1) :
    ∀ i ∈ S, 0 < M.toAssortmentModel.itemValue i := by
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hCard
  exact M.itemValue_pos_of_isDeletionStableAt hMu hStab
    (M.dilutionCurve_mul_totalDeletionDefect_singleton_lt_one i)

private theorem one_sub_dilutionCurve_mul_totalDeletionDefect_pos (M : SharedDilutionModel)
    {μ : ℝ} (hMu : 0 < μ) {S : Finset ℕ} (hStab : M.toAssortmentModel.IsDeletionStableAt μ S)
    (hGross : 0 < M.toAssortmentModel.grossValue S) :
    0 < 1 - M.dilutionCurve (M.fileLoad S) * M.totalDeletionDefect S := by
  rw [M.grossValue_eq_mul_weightedIntrinsicValue S] at hGross
  exact pos_of_mul_pos_right (M.weightedIntrinsicValue_mul_one_sub_pos hMu hStab)
    (pos_of_mul_pos_right hGross (M.dilutionCurve_pos _ (M.fileLoad_nonneg S)).le).le

/-- Sharpened size bound, part (ii): if $S$ is deletion-stable at $\mu > 0$ and $R_0(S) > 0$,
then $w_i > 0$ for every $i \in S$. -/
theorem itemValue_pos_of_grossValue_pos (M : SharedDilutionModel) {μ : ℝ} (hMu : 0 < μ)
    {S : Finset ℕ} (hStab : M.toAssortmentModel.IsDeletionStableAt μ S)
    (hGross : 0 < M.toAssortmentModel.grossValue S) :
    ∀ i ∈ S, 0 < M.toAssortmentModel.itemValue i :=
  M.itemValue_pos_of_isDeletionStableAt hMu hStab
    (sub_pos.mp (M.one_sub_dilutionCurve_mul_totalDeletionDefect_pos hMu hStab hGross))

/-- Sharpened size bound, part (ii): if $S$ is deletion-stable at $\mu > 0$ and $R_0(S) > 0$,
then $\mu C(S) \le R_0(S)\, \frac{g(A(S) - a^S_{\max})}{g(A(S))}\, [1 - g(A(S)) E(S)]$. -/
theorem mul_fileCost_le_sharp_ratio (M : SharedDilutionModel) {μ : ℝ} (hMu : 0 < μ)
    {S : Finset ℕ} (hStab : M.toAssortmentModel.IsDeletionStableAt μ S)
    (_hGross : 0 < M.toAssortmentModel.grossValue S) :
    μ * M.fileCost S ≤
      M.toAssortmentModel.grossValue S *
        (M.dilutionCurve (M.fileLoad S - M.maxFileLoad S hStab.nonempty) /
          M.dilutionCurve (M.fileLoad S)) *
        (1 - M.dilutionCurve (M.fileLoad S) * M.totalDeletionDefect S) := by
  have hTermLe : ∀ i ∈ S, μ * M.tokenCost i ≤
      M.dilutionCurve (M.fileLoad S - M.maxFileLoad S hStab.nonempty) *
        (M.intrinsicCompliance i * M.toAssortmentModel.itemValue i -
          M.toAssortmentModel.grossValue S *
            (M.intrinsicCompliance i * M.singleDeletionDefect S i)) := by
    intro i hi
    have hDiff := sub_nonneg.mpr (hStab.erase_le hi)
    rw [M.netValueAt_sub_netValueAt_erase μ hi] at hDiff
    have hBr := sub_pos.mpr (M.grossValue_mul_singleDeletionDefect_lt_itemValue hMu hStab hi)
    have hLoad : M.fileLoad S - M.maxFileLoad S hStab.nonempty ≤ M.fileLoad (S.erase i) := by
      rw [M.fileLoad_erase hi]
      exact sub_le_sub_left (M.attentionLoad_le_maxFileLoad hStab.nonempty hi) (M.fileLoad S)
    have hBound := mul_le_mul_of_nonneg_right
      (M.dilutionCurve_antitone (M.fileLoad_sub_maxFileLoad_nonneg S hStab.nonempty)
        (M.fileLoad_nonneg (S.erase i)) hLoad)
      (mul_nonneg (M.intrinsicCompliance_pos i).le hBr.le)
    ring_nf at hDiff hBound ⊢; linarith
  have hSumLe := Finset.sum_le_sum hTermLe
  have hLhs : ∑ i ∈ S, μ * M.tokenCost i = μ * M.fileCost S := by
    rw [fileCost_def, Papers.arxiv_2610_11007.fileCost_def, Finset.mul_sum]
  have hWEq : ∑ i ∈ S, M.intrinsicCompliance i * M.toAssortmentModel.itemValue i =
      M.weightedIntrinsicValue S := by
    rw [weightedIntrinsicValue_def]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hgNe := (M.dilutionCurve_pos _ (M.fileLoad_nonneg S)).ne'
  rw [hLhs, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← totalDeletionDefect_def,
    hWEq] at hSumLe
  rw [M.grossValue_eq_mul_weightedIntrinsicValue S] at hSumLe ⊢
  exact le_trans hSumLe (le_of_eq (by field_simp))

/-- Sharpened size bound, part (ii): for any nonempty file $S$ with $R_0(S) \ge 0$,
$R_0(S)\, \frac{g(A(S) - a^S_{\max})}{g(A(S))}\, [1 - g(A(S)) E(S)] \le R_0(S)$. -/
theorem sharp_ratio_le_grossValue (M : SharedDilutionModel) (S : Finset ℕ) (hS : S.Nonempty)
    (hGross : 0 ≤ M.toAssortmentModel.grossValue S) :
    M.toAssortmentModel.grossValue S *
        (M.dilutionCurve (M.fileLoad S - M.maxFileLoad S hS) / M.dilutionCurve (M.fileLoad S)) *
        (1 - M.dilutionCurve (M.fileLoad S) * M.totalDeletionDefect S) ≤
      M.toAssortmentModel.grossValue S := by
  have hgPos := M.dilutionCurve_pos _ (M.fileLoad_nonneg S)
  rw [mul_assoc, div_mul_eq_mul_div]
  simpa using mul_le_mul_of_nonneg_left
    ((div_le_one hgPos).mpr (M.dilutionCurve_sub_maxFileLoad_mul_le S hS)) hGross

/-- Sharpened size bound, part (ii): if $S$ is deletion-stable at $\mu > 0$ and $R_0(S) > 0$,
then $R_\mu(S) \ge 0$. -/
theorem netValueAt_nonneg_of_isDeletionStableAt (M : SharedDilutionModel) {μ : ℝ} (hMu : 0 < μ)
    {S : Finset ℕ} (hStab : M.toAssortmentModel.IsDeletionStableAt μ S)
    (hGross : 0 < M.toAssortmentModel.grossValue S) : 0 ≤ M.toAssortmentModel.netValueAt μ S := by
  have hCostLe := le_trans (M.mul_fileCost_le_sharp_ratio hMu hStab hGross)
    (M.sharp_ratio_le_grossValue S hStab.nonempty hGross.le)
  rw [AssortmentModel.netValueAt_def, Papers.arxiv_2610_11007.netValue_def,
    ← AssortmentModel.grossValue_def, ← AssortmentModel.fileCost_def, toAssortmentModel_fileCost]
  exact sub_nonneg.mpr hCostLe

/-- Sharpened size bound, part (iii): if $S$ is deletion-stable at $\mu > 0$ and $R_0(S) > 0$,
then $\mu C(S) \le \bar w X_g(S)$. -/
theorem mul_fileCost_le_maxItemValue_mul_sharpCapacityTerm (M : SharedDilutionModel) {μ : ℝ}
    (hMu : 0 < μ) {S : Finset ℕ} (hStab : M.toAssortmentModel.IsDeletionStableAt μ S)
    (hGross : 0 < M.toAssortmentModel.grossValue S) :
    μ * M.fileCost S ≤ M.toAssortmentModel.maxItemValue * M.sharpCapacityTerm S hStab.nonempty := by
  have hBase := M.mul_fileCost_le_sharp_ratio hMu hStab hGross
  have hgNe := (M.dilutionCurve_pos _ (M.fileLoad_nonneg S)).ne'
  rw [M.grossValue_eq_mul_weightedIntrinsicValue S] at hBase
  have hWLe :
      M.weightedIntrinsicValue S ≤ M.toAssortmentModel.maxItemValue * M.totalIntrinsic S := by
    rw [weightedIntrinsicValue_def, totalIntrinsic_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (M.toAssortmentModel.itemValue_le_maxItemValue i) (M.intrinsicCompliance_pos i).le
  have hRhsLe := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWLe
    (M.dilutionCurve_pos _ (M.fileLoad_sub_maxFileLoad_nonneg S hStab.nonempty)).le)
    (M.one_sub_dilutionCurve_mul_totalDeletionDefect_pos hMu hStab hGross).le
  have hBaseEq :
      M.dilutionCurve (M.fileLoad S) * M.weightedIntrinsicValue S *
          (M.dilutionCurve (M.fileLoad S - M.maxFileLoad S hStab.nonempty) /
            M.dilutionCurve (M.fileLoad S)) *
          (1 - M.dilutionCurve (M.fileLoad S) * M.totalDeletionDefect S) =
        M.weightedIntrinsicValue S *
          M.dilutionCurve (M.fileLoad S - M.maxFileLoad S hStab.nonempty) *
          (1 - M.dilutionCurve (M.fileLoad S) * M.totalDeletionDefect S) := by field_simp
  rw [sharpCapacityTerm_def]
  exact (hBase.trans_eq hBaseEq).trans (hRhsLe.trans_eq (by ring))

/-- Sharpened size bound, part (iii): if $S$ is deletion-stable at $\mu > 0$, $R_0(S) > 0$,
and `M.sharpCapacityTermSet` is bounded above, then $\bar w X_g(S) \le a_g$. -/
theorem maxItemValue_mul_sharpCapacityTerm_le_sharpCostBound (M : SharedDilutionModel) {μ : ℝ}
    (hMu : 0 < μ) {S : Finset ℕ} (hStab : M.toAssortmentModel.IsDeletionStableAt μ S)
    (hGross : 0 < M.toAssortmentModel.grossValue S) (hBdd : BddAbove M.sharpCapacityTermSet) :
    M.toAssortmentModel.maxItemValue * M.sharpCapacityTerm S hStab.nonempty ≤ M.sharpCostBound := by
  have hMem : M.sharpCapacityTerm S hStab.nonempty ∈ M.sharpCapacityTermSet :=
    ⟨S, hStab.nonempty, M.itemValue_pos_of_grossValue_pos hMu hStab hGross, rfl⟩
  rw [sharpCostBound_def]
  exact mul_le_mul_of_nonneg_left
    (by rw [supSharpCapacityTerm_def]; exact le_csSup hBdd hMem)
    M.toAssortmentModel.nonneg_maxItemValue

/-- Sharpened size bound, part (iii): if $S$ is deletion-stable at $\mu > 0$, $R_0(S) > 0$,
and `M.sharpCapacityTermSet` is bounded above, then $\mu C(S) \le a_g$. -/
theorem mul_fileCost_le_sharpCostBound_of_isDeletionStableAt (M : SharedDilutionModel) {μ : ℝ}
    (hMu : 0 < μ) {S : Finset ℕ} (hStab : M.toAssortmentModel.IsDeletionStableAt μ S)
    (hGross : 0 < M.toAssortmentModel.grossValue S) (hBdd : BddAbove M.sharpCapacityTermSet) :
    μ * M.fileCost S ≤ M.sharpCostBound :=
  le_trans (M.mul_fileCost_le_maxItemValue_mul_sharpCapacityTerm hMu hStab hGross)
    (M.maxItemValue_mul_sharpCapacityTerm_le_sharpCostBound hMu hStab hGross hBdd)

/-- Every optimal file $S^\star$ at price $\mu > 0$ under any budget $B$ satisfies
$\mu C(S^\star) \le a_g$ whenever `M.sharpCapacityTermSet` is bounded above. -/
theorem mul_fileCost_le_sharpCostBound_of_bddAbove (M : SharedDilutionModel)
    (hBdd : BddAbove M.sharpCapacityTermSet) {μ B : ℝ} (hMu : 0 < μ) {N : ℕ}
    {SStar : Finset ℕ} (hOpt : M.toAssortmentModel.IsOptimalFileAt μ B N SStar) :
    μ * M.fileCost SStar ≤ M.sharpCostBound := by
  by_cases hEmpty : SStar = ∅
  · subst hEmpty; rw [fileCost_def, Papers.arxiv_2610_11007.fileCost_empty, mul_zero]
    exact M.nonneg_sharpCostBound
  · have hS : SStar.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
    have hPosW := Papers.arxiv_2610_11007.itemValue_pos_of_isOptimalFile
      M.tokenCost M.toAssortmentModel.itemValue M.compliance M.toAssortmentModel.tokenCost_pos
      M.toAssortmentModel.compliance_nonneg M.hasMonotoneDilution hMu hOpt
    have hGrossPos : 0 < M.toAssortmentModel.grossValue SStar := by
      rw [M.grossValue_eq_mul_weightedIntrinsicValue SStar, weightedIntrinsicValue_def]
      exact mul_pos (M.dilutionCurve_pos _ (M.fileLoad_nonneg SStar))
        (Finset.sum_pos (fun i hi ↦ mul_pos (hPosW i hi) (M.intrinsicCompliance_pos i)) hS)
    exact M.mul_fileCost_le_sharpCostBound_of_isDeletionStableAt
      hMu (hOpt.isDeletionStableAt hS) hGrossPos hBdd

/-- Every optimal file $S^\star$ at price $\mu > 0$ under any budget $B$ satisfies
$\mu C(S^\star) \le a_g$ when $\chi < \infty$ and $\bar G < \infty$. -/
theorem mul_fileCost_le_sharpCostBound (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0)) {μ B : ℝ} (hMu : 0 < μ)
    {N : ℕ} {SStar : Finset ℕ} (hOpt : M.toAssortmentModel.IsOptimalFileAt μ B N SStar) :
    μ * M.fileCost SStar ≤ M.sharpCostBound :=
  M.mul_fileCost_le_sharpCostBound_of_bddAbove (M.bddAbove_sharpCapacityTermSet hChi hG) hMu hOpt

/-- Every uncapped optimal file $S^\star$ at price $\mu > 0$ satisfies
$\mu C(S^\star) \le a_g$ whenever `M.sharpCapacityTermSet` is bounded above. -/
theorem mul_fileCost_le_sharpCostBound_uncapped_of_bddAbove (M : SharedDilutionModel)
    (hBdd : BddAbove M.sharpCapacityTermSet) {μ : ℝ} (hMu : 0 < μ) {N : ℕ}
    {SStar : Finset ℕ} (hOpt : M.toAssortmentModel.IsUncappedOptimalFileAt μ N SStar) :
    μ * M.fileCost SStar ≤ M.sharpCostBound :=
  M.mul_fileCost_le_sharpCostBound_of_bddAbove hBdd hMu
    ⟨⟨hOpt.1, le_rfl⟩, fun S' hS' ↦ hOpt.2 S' hS'.1⟩

/-- Every uncapped optimal file $S^\star$ at price $\mu > 0$ satisfies
$\mu C(S^\star) \le a_g$ when $\chi < \infty$ and $\bar G < \infty$. -/
theorem mul_fileCost_le_sharpCostBound_uncapped (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0)) {μ : ℝ} (hMu : 0 < μ)
    {N : ℕ} {SStar : Finset ℕ} (hOpt : M.toAssortmentModel.IsUncappedOptimalFileAt μ N SStar) :
    μ * M.fileCost SStar ≤ M.sharpCostBound :=
  M.mul_fileCost_le_sharpCostBound_uncapped_of_bddAbove
    (M.bddAbove_sharpCapacityTermSet hChi hG) hMu hOpt

/-- When `M.sharpCapacityTermSet` is bounded above and $B \ge a_g / \mu$, budget-optimal files
coincide with uncapped optimal files. -/
theorem isOptimalFileAt_iff_isUncappedOptimalFileAt_of_bddAbove (M : SharedDilutionModel)
    (hBdd : BddAbove M.sharpCapacityTermSet) {μ B : ℝ} (hMu : 0 < μ)
    (hB : M.sharpCostBound / μ ≤ B) (N : ℕ) (S : Finset ℕ) :
    M.toAssortmentModel.IsOptimalFileAt μ B N S ↔
      M.toAssortmentModel.IsUncappedOptimalFileAt μ N S := by
  obtain ⟨SInf, hSInf, _⟩ :=
    exists_isUncappedOptimalFile M.tokenCost M.toAssortmentModel.itemValue M.compliance μ N
  have hSInfOpt : M.toAssortmentModel.IsUncappedOptimalFileAt μ N SInf := hSInf
  have hSInfCost : M.fileCost SInf ≤ B := le_trans ((le_div_iff₀ hMu).mpr (by
    simpa [mul_comm] using M.mul_fileCost_le_sharpCostBound_uncapped_of_bddAbove hBdd hMu hSInfOpt))
    hB
  constructor
  · intro hOpt
    exact ⟨hOpt.1.1, fun S' hS' ↦
      le_trans (hSInfOpt.2 S' hS') (hOpt.2 SInf ⟨hSInfOpt.1, hSInfCost⟩)⟩
  · intro hUncap
    have hSCost : M.fileCost S ≤ B := le_trans ((le_div_iff₀ hMu).mpr (by
      simpa [mul_comm] using M.mul_fileCost_le_sharpCostBound_uncapped_of_bddAbove hBdd hMu hUncap))
      hB
    exact ⟨⟨hUncap.1, hSCost⟩, fun S' hS' ↦ hUncap.2 S' hS'.1⟩

/-- When $\chi < \infty$, $\bar G < \infty$, and $B \ge a_g / \kappa$, optimal files coincide
with uncapped optimal files. -/
theorem isOptimalFile_iff_isUncappedOptimalFile_of_sharpCostBound (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0)) {B : ℝ}
    (hB : M.sharpCostBound / M.tokenPrice ≤ B) (N : ℕ) (S : Finset ℕ) :
    M.toAssortmentModel.IsOptimalFile B N S ↔ M.toAssortmentModel.IsUncappedOptimalFile N S :=
  M.isOptimalFileAt_iff_isUncappedOptimalFileAt_of_bddAbove
    (M.bddAbove_sharpCapacityTermSet hChi hG) M.tokenPrice_pos hB N S

end SharedDilutionModel

/-! ### Two-Item Signed-Gain Counterexample -/

/-- Two-item shared-dilution instance with exponential dilution $g(x) = e^{-x}$,
$\theta_i = a_i = 1$, $w_i = -1$, $c_i = 1$, and $\mu = 0.01$. -/
noncomputable def signedGainCounterexample : SharedDilutionModel :=
  { tokenCost := fun _ ↦ 1, cMin := 1, relevanceProb := fun _ ↦ 1
    conditionalGain := fun _ ↦ -1, tokenPrice := 1 / 100
    intrinsicCompliance := fun _ ↦ 1, attentionLoad := fun _ ↦ 1
    dilutionCurve := fun x ↦ Real.exp (-x), cMin_pos := by norm_num, cMin_le := fun _ ↦ le_rfl
    relevanceProb_nonneg := fun _ ↦ by norm_num, relevanceProb_le_one := fun _ ↦ by norm_num
    tokenPrice_pos := by norm_num, bddAbove_itemValue := ⟨-1, by rintro _ ⟨i, rfl⟩; norm_num⟩
    intrinsicCompliance_pos := fun _ ↦ by norm_num, attentionLoad_pos := fun _ ↦ by norm_num
    dilutionCurve_pos := fun x _ ↦ Real.exp_pos (-x)
    dilutionCurve_le_one := fun x hx ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
    dilutionCurve_antitone := fun _ _ _ _ hxy ↦ Real.exp_le_exp.mpr (neg_le_neg hxy)
    dilutionCurve_zero := by simp, singleton_compliance_lt_one := fun _ ↦ by simp }

private theorem exp_neg_one_bounds : (1 / 3 : ℝ) < Real.exp (-1) ∧ Real.exp (-1) < 2 / 5 := by
  have hGt := Real.exp_one_gt_d9; have hLt := Real.exp_one_lt_d9; rw [Real.exp_neg]
  exact ⟨by rw [one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)]; linarith,
    by rw [inv_eq_one_div, one_div_lt (Real.exp_pos 1) (by norm_num)]; linarith⟩

private theorem signedGainCounterexample_pair_eq :
    signedGainCounterexample.toAssortmentModel.grossValue {1, 2} = -2 * (Real.exp (-1)) ^ 2 ∧
      signedGainCounterexample.toAssortmentModel.netValueAt (1 / 100) {1, 2} =
        -2 * (Real.exp (-1)) ^ 2 - 2 / 100 := by
  have hGross : signedGainCounterexample.toAssortmentModel.grossValue {1, 2} =
      -2 * (Real.exp (-1)) ^ 2 := by
    rw [signedGainCounterexample.grossValue_eq_mul_weightedIntrinsicValue,
      SharedDilutionModel.weightedIntrinsicValue_def, SharedDilutionModel.fileLoad_def]
    simp only [signedGainCounterexample, AssortmentModel.itemValue_def,
      SharedDilutionModel.toAssortmentModel_relevanceProb,
      SharedDilutionModel.toAssortmentModel_conditionalGain]
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      show (-(1 + 1 : ℝ)) = (-1 : ℝ) + (-1 : ℝ) by ring, Real.exp_add, sq]; ring
  refine ⟨hGross, ?_⟩
  rw [AssortmentModel.netValueAt_def, Papers.arxiv_2610_11007.netValue_def,
    ← AssortmentModel.grossValue_def, ← AssortmentModel.fileCost_def, hGross,
    AssortmentModel.fileCost_def, Papers.arxiv_2610_11007.fileCost_def]
  simp only [signedGainCounterexample, SharedDilutionModel.toAssortmentModel_tokenCost]
  rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]; ring

/-- In `signedGainCounterexample`, `{1, 2}` is deletion-stable at $\mu = 0.01$. -/
theorem signedGainCounterexample_isDeletionStableAt :
    signedGainCounterexample.toAssortmentModel.IsDeletionStableAt (1 / 100) {1, 2} := by
  refine ⟨⟨1, by simp⟩, fun i hi ↦ ?_⟩
  change signedGainCounterexample.toAssortmentModel.netValueAt (1 / 100)
      (({1, 2} : Finset ℕ).erase i) ≤
    signedGainCounterexample.toAssortmentModel.netValueAt (1 / 100) {1, 2}
  have hSing : ∀ j : ℕ, signedGainCounterexample.toAssortmentModel.netValueAt (1 / 100) {j} =
      -Real.exp (-1) - 1 / 100 := fun j ↦ by
    rw [AssortmentModel.netValueAt_def, Papers.arxiv_2610_11007.netValue_def,
      ← AssortmentModel.grossValue_def, ← AssortmentModel.fileCost_def,
      signedGainCounterexample.grossValue_eq_mul_weightedIntrinsicValue,
      SharedDilutionModel.weightedIntrinsicValue_singleton, SharedDilutionModel.fileLoad_singleton,
      AssortmentModel.fileCost_def, Papers.arxiv_2610_11007.fileCost_singleton]
    simp [signedGainCounterexample, AssortmentModel.itemValue_def]
  obtain ⟨hLo, hHi⟩ := exp_neg_one_bounds
  have hDiff : 0 < (-2 * (Real.exp (-1)) ^ 2 - 2 / 100) - (-Real.exp (-1) - 1 / 100) := by
    nlinarith
  have hNet := signedGainCounterexample_pair_eq.2
  rcases Finset.mem_insert.mp hi with rfl | hi2
  · rw [show ({1, 2} : Finset ℕ).erase 1 = {2} by decide, hSing 2, hNet]; linarith
  · rw [Finset.mem_singleton.mp hi2, show ({1, 2} : Finset ℕ).erase 2 = {1} by decide, hSing 1,
      hNet]; linarith

/-- In `signedGainCounterexample`, `{1, 2}` has negative gross value, negative item values,
negative net value, and $g(A) E(\{1, 2\}) > 1$. -/
theorem signedGainCounterexample_properties :
    signedGainCounterexample.toAssortmentModel.grossValue {1, 2} < 0 ∧
      (∀ i ∈ ({1, 2} : Finset ℕ), signedGainCounterexample.toAssortmentModel.itemValue i < 0) ∧
      signedGainCounterexample.toAssortmentModel.netValueAt (1 / 100) {1, 2} < 0 ∧
      1 < signedGainCounterexample.dilutionCurve (signedGainCounterexample.fileLoad {1, 2}) *
        signedGainCounterexample.totalDeletionDefect {1, 2} := by
  have hDefect : signedGainCounterexample.dilutionCurve (signedGainCounterexample.fileLoad {1, 2}) *
      signedGainCounterexample.totalDeletionDefect {1, 2} = 2 * (1 - Real.exp (-1)) := by
    rw [SharedDilutionModel.totalDeletionDefect_eq_sum, SharedDilutionModel.fileLoad_def,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      show ({1, 2} : Finset ℕ).erase 1 = {2} by decide,
      show ({1, 2} : Finset ℕ).erase 2 = {1} by decide,
      SharedDilutionModel.fileLoad_singleton, SharedDilutionModel.fileLoad_singleton]
    simp only [signedGainCounterexample]
    rw [show (-(1 + 1 : ℝ)) = (-1 : ℝ) + (-1 : ℝ) by ring, Real.exp_add]
    have hExpNe : Real.exp (-1) ≠ 0 := Real.exp_ne_zero (-1); field_simp; ring
  obtain ⟨_, hHi⟩ := exp_neg_one_bounds
  have hSqPos : 0 < (Real.exp (-1)) ^ 2 := sq_pos_of_pos (Real.exp_pos (-1))
  refine ⟨by rw [signedGainCounterexample_pair_eq.1]; linarith,
    fun i hi ↦ by rcases Finset.mem_insert.mp hi with rfl | hi2 <;>
      simp [signedGainCounterexample, AssortmentModel.itemValue_def],
    by rw [signedGainCounterexample_pair_eq.2]; linarith, by rw [hDefect]; linarith⟩

end Papers.arxiv_2610_11007
