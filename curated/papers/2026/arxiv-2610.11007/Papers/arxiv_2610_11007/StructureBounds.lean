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


public import Papers.arxiv_2610_11007.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Capacity File Size Bounds and Accretion Analysis

This module formalizes Section 3 and Appendix A.1 of Zexuan Liu, Yuning Yang, and Tiancheng Zhao,
*Curating Always-Loaded Context for LLM Agents: A Capacitated Assortment Model with Censored
Feedback* (`arXiv:2610.11007v1`), under standard Lean axioms.

## Main declarations

- `AssortmentModel.cost_le_of_hasAttentionCapacity`,
  `AssortmentModel.card_le_of_hasAttentionCapacity`,
  `AssortmentModel.card_le_div_breakEven_of_hasAttentionCapacity`,
  `AssortmentModel.ennreal_card_le_of_hasAttentionCapacity`,
  `AssortmentModel.isOptimalFile_iff_isUncappedOptimalFile_of_hasAttentionCapacity`:
  general capacity file size bounds and non-binding budget threshold (Proposition 1).
- `SharedDilutionModel.netValue_le_totalIntrinsic`, `SharedDilutionModel.netValue_le_chi_GBar`,
  `SharedDilutionModel.cost_le_of_nonneg_netValue`,
  `SharedDilutionModel.card_le_of_nonneg_netValue`,
  `SharedDilutionModel.isOptimalFile_iff_isUncappedOptimalFile`,
  `SharedDilutionModel.singleChoice_cost_le`, `SharedDilutionModel.singleChoice_card_le`:
  shared-dilution file size bounds (Proposition A.1).
- `accretionFile`, `accretionClosure`, `AssortmentModel.accretionFile`,
  `AssortmentModel.accretionClosure`, `SharedDilutionModel.accretion_suboptimality_ge`,
  `SharedDilutionModel.tendsto_accretion_suboptimality`, `infiniteAccretionModel`:
  accretion file, accretion closure, unbounded suboptimality under shared dilution, and
  explicit infinite-accretion witness (Corollary 1).
- `netValue_eq_sum_soloValue`, `isOptimalFile_accretionFile_of_noDilution`,
  `isOptimalFile_iff_between_accretion_of_noDilution`, `noDilutionBudgetCounterexample`:
  optimality of accretion without dilution and budget-necessity counterexample (Proposition 2).

## Source correspondence

- General capacity size bound: Section 3, Proposition 1 (`prop:size`), and Appendix A.1.
- Shared-dilution full size bound: Appendix A.1, Proposition A.1 (`prop:sizefull`).
- Accretion file and unbounded accretion loss: Section 3, Corollary 1 (`cor:accretion`), and
  Appendix A.1.
- Optimality of accretion without dilution: Section 3, Proposition 2 (`prop:nodilution`), and
  Appendix A.1.

## Formalization notes

None.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2610_11007

/-! ### Helper Lemmas for Model Optimality and Shared Dilution -/

/-- Every budget-constrained optimal file under an `AssortmentModel` has nonnegative net value
when $B \ge 0$. -/
theorem AssortmentModel.IsOptimalFile.nonneg_netValue {M : AssortmentModel} {B : ℝ}
    (hB : 0 ≤ B) {N : ℕ} {S : Finset ℕ} (hS : M.IsOptimalFile B N S) :
    0 ≤ M.netValue S :=
  Papers.arxiv_2610_11007.IsOptimalFile.nonneg_netValue hB hS

/-- Every uncapped optimal file under an `AssortmentModel` has nonnegative net value. -/
theorem AssortmentModel.IsUncappedOptimalFile.nonneg_netValue {M : AssortmentModel} {N : ℕ}
    {S : Finset ℕ} (hS : M.IsUncappedOptimalFile N S) :
    0 ≤ M.netValue S :=
  Papers.arxiv_2610_11007.IsUncappedOptimalFile.nonneg_netValue hS

/-- Token cost $C(S)$ of a file $S$ under a `SharedDilutionModel`. -/
def SharedDilutionModel.fileCost (M : SharedDilutionModel) (S : Finset ℕ) : ℝ :=
  Papers.arxiv_2610_11007.fileCost M.tokenCost S

/-- Definitional unfolding lemma for `SharedDilutionModel.fileCost`. -/
theorem SharedDilutionModel.fileCost_def (M : SharedDilutionModel) (S : Finset ℕ) :
    M.fileCost S = Papers.arxiv_2610_11007.fileCost M.tokenCost S := rfl

/-- Projection simp lemma relating `toAssortmentModel.fileCost` and
`SharedDilutionModel.fileCost`. -/
@[simp]
theorem SharedDilutionModel.toAssortmentModel_fileCost (M : SharedDilutionModel) (S : Finset ℕ) :
    M.toAssortmentModel.fileCost S = M.fileCost S := rfl

/-! ### Proposition 1: General Capacity File Size Bound -/

namespace AssortmentModel

/-- Gross value of any file is bounded above by $\bar w\, Q(S)$. -/
theorem grossValue_le_maxItemValue_mul_totalCompliance (M : AssortmentModel) (S : Finset ℕ) :
    M.grossValue S ≤ M.maxItemValue * M.totalCompliance S := by
  rw [grossValue_def, Papers.arxiv_2610_11007.grossValue_def,
    totalCompliance_def, Papers.arxiv_2610_11007.totalCompliance_def]
  calc
    ∑ i ∈ S, M.itemValue i * M.compliance S i
        ≤ ∑ i ∈ S, M.maxItemValue * M.compliance S i := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (M.itemValue_le_maxItemValue i)
            (M.compliance_nonneg S i)
    _ = M.maxItemValue * ∑ i ∈ S, M.compliance S i := (Finset.mul_sum S _ _).symm

/-- Under uniform attention capacity $\bar Q$, gross value satisfies $R_0(S) \le \bar w \bar Q$. -/
theorem grossValue_le_of_hasAttentionCapacity {M : AssortmentModel} {QBar : ℝ}
    (hQ : HasAttentionCapacity M.compliance QBar) (S : Finset ℕ) :
    M.grossValue S ≤ M.maxItemValue * QBar :=
  le_trans (M.grossValue_le_maxItemValue_mul_totalCompliance S)
    (mul_le_mul_of_nonneg_left (hQ.2 S) M.nonneg_maxItemValue)

/-- Under uniform attention capacity $\bar Q$, net value satisfies
$R(S) \le \bar w \bar Q - \kappa C(S)$. -/
theorem netValue_le_of_hasAttentionCapacity {M : AssortmentModel} {QBar : ℝ}
    (hQ : HasAttentionCapacity M.compliance QBar) (S : Finset ℕ) :
    M.netValue S ≤ M.maxItemValue * QBar - M.tokenPrice * M.fileCost S := by
  rw [netValue_def, Papers.arxiv_2610_11007.netValue_def]
  exact sub_le_sub_right (M.grossValue_le_of_hasAttentionCapacity hQ S) _

/-- Under uniform attention capacity $\bar Q$, any file with $R(S) \ge 0$ satisfies
$\kappa C(S) \le \bar w \bar Q$. -/
theorem cost_le_of_hasAttentionCapacity {M : AssortmentModel} {QBar : ℝ}
    (hQ : HasAttentionCapacity M.compliance QBar) {S : Finset ℕ} (hS : 0 ≤ M.netValue S) :
    M.tokenPrice * M.fileCost S ≤ M.maxItemValue * QBar := by
  have hNet : M.netValue S ≤ M.maxItemValue * QBar - M.tokenPrice * M.fileCost S :=
    M.netValue_le_of_hasAttentionCapacity hQ S
  linarith

/-- Under uniform attention capacity $\bar Q$, any file with $R(S) \ge 0$ satisfies
$|S| \le \bar w \bar Q / (\kappa c_{\min})$. -/
theorem card_le_of_hasAttentionCapacity {M : AssortmentModel} {QBar : ℝ}
    (hQ : HasAttentionCapacity M.compliance QBar) {S : Finset ℕ} (hS : 0 ≤ M.netValue S) :
    (S.card : ℝ) ≤ M.maxItemValue * QBar / (M.tokenPrice * M.cMin) := by
  have hCost : M.tokenPrice * M.fileCost S ≤ M.maxItemValue * QBar :=
    M.cost_le_of_hasAttentionCapacity hQ hS
  have hCardCost : (S.card : ℝ) * (M.tokenPrice * M.cMin) ≤ M.tokenPrice * M.fileCost S := by
    calc
      (S.card : ℝ) * (M.tokenPrice * M.cMin)
          = M.tokenPrice * ((S.card : ℝ) * M.cMin) := by ring
      _ ≤ M.tokenPrice * M.fileCost S :=
          mul_le_mul_of_nonneg_left (M.card_mul_cMin_le_fileCost S) (le_of_lt M.tokenPrice_pos)
  have hDenPos : 0 < M.tokenPrice * M.cMin := mul_pos M.tokenPrice_pos M.cMin_pos
  exact (le_div_iff₀ hDenPos).mpr (le_trans hCardCost hCost)

/-- Under uniform attention capacity $\bar Q$, when $\bar w > 0$, any file with $R(S) \ge 0$
satisfies $|S| \le \bar Q / \rho$. -/
theorem card_le_div_breakEven_of_hasAttentionCapacity {M : AssortmentModel} {QBar : ℝ}
    (hQ : HasAttentionCapacity M.compliance QBar) (hw : 0 < M.maxItemValue)
    {S : Finset ℕ} (hS : 0 ≤ M.netValue S) :
    (S.card : ℝ) ≤ QBar / M.breakEvenComplianceReal := by
  have hCard := M.card_le_of_hasAttentionCapacity hQ hS
  have hEq :
      M.maxItemValue * QBar / (M.tokenPrice * M.cMin) = QBar / M.breakEvenComplianceReal := by
    rw [breakEvenComplianceReal_def]
    have hwNe : M.maxItemValue ≠ 0 := ne_of_gt hw
    have hDenNe : M.tokenPrice * M.cMin ≠ 0 :=
      ne_of_gt (mul_pos M.tokenPrice_pos M.cMin_pos)
    field_simp
  rwa [hEq] at hCard

/-- When $\bar w = 0$, every file with $R(S) \ge 0$ is empty. -/
theorem eq_empty_of_maxItemValue_eq_zero_of_nonneg_netValue {M : AssortmentModel}
    (hw : M.maxItemValue = 0) {S : Finset ℕ} (hS : 0 ≤ M.netValue S) :
    S = ∅ := by
  have hGross : M.grossValue S ≤ 0 := by
    have h := M.grossValue_le_maxItemValue_mul_totalCompliance S
    rwa [hw, zero_mul] at h
  have hCostNonneg : 0 ≤ M.fileCost S :=
    fileCost_nonneg M.tokenCost_nonneg S
  have hNet : M.netValue S = M.grossValue S - M.tokenPrice * M.fileCost S := rfl
  have hProdLe : M.tokenPrice * M.fileCost S ≤ 0 := by linarith
  have hCostLe : M.fileCost S ≤ 0 :=
    nonpos_of_mul_nonpos_right hProdLe M.tokenPrice_pos
  have hCardMul : (S.card : ℝ) * M.cMin ≤ 0 :=
    le_trans (M.card_mul_cMin_le_fileCost S) hCostLe
  have hCardLe : (S.card : ℝ) ≤ 0 :=
    nonpos_of_mul_nonpos_left hCardMul M.cMin_pos
  have hCardZero : S.card = 0 := by
    exact_mod_cast le_antisymm hCardLe (Nat.cast_nonneg S.card)
  exact Finset.card_eq_zero.mp hCardZero

/-- Extended-real capacity file size bound $|S| \le \bar Q / \rho$ in `ℝ≥0∞`, valid even when
$\bar w = 0$ ($\rho = \infty$). -/
theorem ennreal_card_le_of_hasAttentionCapacity {M : AssortmentModel} {QBar : ℝ}
    (hQ : HasAttentionCapacity M.compliance QBar) {S : Finset ℕ} (hS : 0 ≤ M.netValue S) :
    (S.card : ℝ≥0∞) ≤ ENNReal.ofReal QBar / M.breakEvenCompliance := by
  by_cases hw : 0 < M.maxItemValue
  · rw [M.breakEvenCompliance_of_pos hw]
    have hRhoPos : 0 < M.breakEvenComplianceReal := M.breakEvenComplianceReal_pos hw
    have hNeZero : ENNReal.ofReal M.breakEvenComplianceReal ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr hRhoPos
    have hNeTop : ENNReal.ofReal M.breakEvenComplianceReal ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [ENNReal.le_div_iff_mul_le (Or.inl hNeZero) (Or.inl hNeTop)]
    have hReal : (S.card : ℝ) * M.breakEvenComplianceReal ≤ QBar :=
      (le_div_iff₀ hRhoPos).mp (M.card_le_div_breakEven_of_hasAttentionCapacity hQ hw hS)
    have hCast : (S.card : ℝ≥0∞) = ENNReal.ofReal (S.card : ℝ) := by simp
    rw [hCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg S.card)]
    exact ENNReal.ofReal_le_ofReal hReal
  · have hwEq : M.maxItemValue = 0 := le_antisymm (not_lt.mp hw) M.nonneg_maxItemValue
    have hEmpty : S = ∅ := M.eq_empty_of_maxItemValue_eq_zero_of_nonneg_netValue hwEq hS
    simp [hEmpty]

/-- Under uniform attention capacity $\bar Q$, every optimal file $S^\star$ for $B \ge 0$
satisfies $\kappa C(S^\star) \le \bar w \bar Q$. -/
theorem IsOptimalFile.cost_le_of_hasAttentionCapacity {M : AssortmentModel} {QBar B : ℝ}
    (hQ : HasAttentionCapacity M.compliance QBar) (hB : 0 ≤ B) {N : ℕ} {S : Finset ℕ}
    (hS : M.IsOptimalFile B N S) :
    M.tokenPrice * M.fileCost S ≤ M.maxItemValue * QBar :=
  M.cost_le_of_hasAttentionCapacity hQ (hS.nonneg_netValue hB)

/-- Under uniform attention capacity $\bar Q$, every optimal file $S^\star$ for $B \ge 0$
satisfies $|S^\star| \le \bar w \bar Q / (\kappa c_{\min})$. -/
theorem IsOptimalFile.card_le_of_hasAttentionCapacity {M : AssortmentModel} {QBar B : ℝ}
    (hQ : HasAttentionCapacity M.compliance QBar) (hB : 0 ≤ B) {N : ℕ} {S : Finset ℕ}
    (hS : M.IsOptimalFile B N S) :
    (S.card : ℝ) ≤ M.maxItemValue * QBar / (M.tokenPrice * M.cMin) :=
  M.card_le_of_hasAttentionCapacity hQ (hS.nonneg_netValue hB)

/-- Under uniform attention capacity $\bar Q$, when $\bar w > 0$, every optimal file $S^\star$
for $B \ge 0$ satisfies $|S^\star| \le \bar Q / \rho$. -/
theorem IsOptimalFile.card_le_div_breakEven_of_hasAttentionCapacity {M : AssortmentModel}
    {QBar B : ℝ} (hQ : HasAttentionCapacity M.compliance QBar) (hw : 0 < M.maxItemValue)
    (hB : 0 ≤ B) {N : ℕ} {S : Finset ℕ} (hS : M.IsOptimalFile B N S) :
    (S.card : ℝ) ≤ QBar / M.breakEvenComplianceReal :=
  M.card_le_div_breakEven_of_hasAttentionCapacity hQ hw (hS.nonneg_netValue hB)

/-- Under uniform attention capacity $\bar Q$, every optimal file $S^\star$ for $B \ge 0$
satisfies $|S^\star| \le \bar Q / \rho$ in `ℝ≥0∞`. -/
theorem IsOptimalFile.ennreal_card_le_of_hasAttentionCapacity {M : AssortmentModel}
    {QBar B : ℝ} (hQ : HasAttentionCapacity M.compliance QBar) (hB : 0 ≤ B)
    {N : ℕ} {S : Finset ℕ} (hS : M.IsOptimalFile B N S) :
    (S.card : ℝ≥0∞) ≤ ENNReal.ofReal QBar / M.breakEvenCompliance :=
  M.ennreal_card_le_of_hasAttentionCapacity hQ (hS.nonneg_netValue hB)

/-- Under uniform attention capacity $\bar Q$, if $B \ge \bar w \bar Q / \kappa$, then the
token budget never binds: capped optima coincide with uncapped optima. -/
theorem isOptimalFile_iff_isUncappedOptimalFile_of_hasAttentionCapacity {M : AssortmentModel}
    {QBar B : ℝ} (hQ : HasAttentionCapacity M.compliance QBar)
    (hBudget : M.maxItemValue * QBar / M.tokenPrice ≤ B) (N : ℕ) (S : Finset ℕ) :
    M.IsOptimalFile B N S ↔ M.IsUncappedOptimalFile N S := by
  have hBNonneg : 0 ≤ B :=
    le_trans (div_nonneg (mul_nonneg M.nonneg_maxItemValue hQ.1)
      (le_of_lt M.tokenPrice_pos)) hBudget
  constructor
  · intro hOpt
    refine ⟨hOpt.1.1, fun S' hS'Sub ↦ ?_⟩
    by_cases hNonneg : 0 ≤ M.netValue S'
    · have hCost : M.tokenPrice * M.fileCost S' ≤ M.maxItemValue * QBar :=
        M.cost_le_of_hasAttentionCapacity hQ hNonneg
      have hCostDiv : M.fileCost S' ≤ B :=
        le_trans ((le_div_iff₀' M.tokenPrice_pos).mpr hCost) hBudget
      exact hOpt.2 S' ⟨hS'Sub, hCostDiv⟩
    · exact le_trans (le_of_lt (not_le.mp hNonneg)) (hOpt.nonneg_netValue hBNonneg)
  · intro hUncap
    have hCost : M.tokenPrice * M.fileCost S ≤ M.maxItemValue * QBar :=
      M.cost_le_of_hasAttentionCapacity hQ hUncap.nonneg_netValue
    have hCostDiv : M.fileCost S ≤ B :=
      le_trans ((le_div_iff₀' M.tokenPrice_pos).mpr hCost) hBudget
    exact ⟨⟨hUncap.1, hCostDiv⟩, fun S' hS' ↦ hUncap.2 S' hS'.1⟩

end AssortmentModel

/-! ### Proposition A.1: Shared-Dilution Full File Size Bound -/

namespace SharedDilutionModel

/-- Under shared dilution, every file $S$ satisfies
$R(S) \le \bar w\, \Theta(S)\, g(A(S)) - \kappa C(S)$. -/
theorem netValue_le_totalIntrinsic (M : SharedDilutionModel) (S : Finset ℕ) :
    M.toAssortmentModel.netValue S ≤
      M.toAssortmentModel.maxItemValue * M.totalIntrinsic S * M.dilutionCurve (M.fileLoad S) -
        M.tokenPrice * M.fileCost S := by
  rw [AssortmentModel.netValue_def, Papers.arxiv_2610_11007.netValue_def,
    ← AssortmentModel.grossValue_def, M.grossValue_eq S]
  have hgPos : 0 < M.dilutionCurve (M.fileLoad S) :=
    M.dilutionCurve_pos _ (M.fileLoad_nonneg S)
  have hSumLe :
      ∑ i ∈ S, M.toAssortmentModel.itemValue i * M.intrinsicCompliance i ≤
        M.toAssortmentModel.maxItemValue * M.totalIntrinsic S := by
    calc
      ∑ i ∈ S, M.toAssortmentModel.itemValue i * M.intrinsicCompliance i
          ≤ ∑ i ∈ S, M.toAssortmentModel.maxItemValue * M.intrinsicCompliance i := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (M.toAssortmentModel.itemValue_le_maxItemValue i)
              (le_of_lt (M.intrinsicCompliance_pos i))
      _ = M.toAssortmentModel.maxItemValue * ∑ i ∈ S, M.intrinsicCompliance i :=
          (Finset.mul_sum S _ _).symm
      _ = M.toAssortmentModel.maxItemValue * M.totalIntrinsic S := rfl
  have hGrossLe :
      M.dilutionCurve (M.fileLoad S) *
          ∑ i ∈ S, M.toAssortmentModel.itemValue i * M.intrinsicCompliance i ≤
        M.toAssortmentModel.maxItemValue * M.totalIntrinsic S *
          M.dilutionCurve (M.fileLoad S) := by
    calc
      M.dilutionCurve (M.fileLoad S) *
          ∑ i ∈ S, M.toAssortmentModel.itemValue i * M.intrinsicCompliance i
          ≤ M.dilutionCurve (M.fileLoad S) *
              (M.toAssortmentModel.maxItemValue * M.totalIntrinsic S) :=
            mul_le_mul_of_nonneg_left hSumLe (le_of_lt hgPos)
      _ = M.toAssortmentModel.maxItemValue * M.totalIntrinsic S *
            M.dilutionCurve (M.fileLoad S) := by ring
  exact sub_le_sub_right hGrossLe _

/-- Under shared dilution with $\chi < \infty$ and $\bar G < \infty$,
$\bar w\, \Theta(S)\, g(A(S)) - \kappa C(S) \le \bar w\, \chi \bar G - \kappa C(S)$. -/
theorem totalIntrinsic_mul_dilution_sub_le (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0))
    (S : Finset ℕ) :
    M.toAssortmentModel.maxItemValue * M.totalIntrinsic S * M.dilutionCurve (M.fileLoad S) -
        M.tokenPrice * M.fileCost S ≤
      M.toAssortmentModel.maxItemValue * M.chi * M.GBar - M.tokenPrice * M.fileCost S := by
  have hCap := M.hasAttentionCapacity hChi hG
  have hQLe : M.totalIntrinsic S * M.dilutionCurve (M.fileLoad S) ≤ M.chi * M.GBar := by
    rw [← M.totalCompliance_eq S]
    exact hCap.2 S
  have hProdLe :
      M.toAssortmentModel.maxItemValue * M.totalIntrinsic S * M.dilutionCurve (M.fileLoad S) ≤
        M.toAssortmentModel.maxItemValue * M.chi * M.GBar := by
    calc
      M.toAssortmentModel.maxItemValue * M.totalIntrinsic S * M.dilutionCurve (M.fileLoad S)
          = M.toAssortmentModel.maxItemValue *
              (M.totalIntrinsic S * M.dilutionCurve (M.fileLoad S)) := by ring
      _ ≤ M.toAssortmentModel.maxItemValue * (M.chi * M.GBar) :=
          mul_le_mul_of_nonneg_left hQLe M.toAssortmentModel.nonneg_maxItemValue
      _ = M.toAssortmentModel.maxItemValue * M.chi * M.GBar := by ring
  exact sub_le_sub_right hProdLe _

/-- Under shared dilution with $\chi \bar G < \infty$, every file $S$ satisfies
$R(S) \le \bar w\, \chi \bar G - \kappa C(S)$. -/
theorem netValue_le_chi_GBar (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0))
    (S : Finset ℕ) :
    M.toAssortmentModel.netValue S ≤
      M.toAssortmentModel.maxItemValue * M.chi * M.GBar - M.tokenPrice * M.fileCost S :=
  le_trans (M.netValue_le_totalIntrinsic S) (M.totalIntrinsic_mul_dilution_sub_le hChi hG S)

/-- Under shared dilution with $\chi \bar G < \infty$, any file with $R(S) \ge 0$ satisfies
$\kappa C(S) \le \bar w\, \chi \bar G$. -/
theorem cost_le_of_nonneg_netValue (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0))
    {S : Finset ℕ} (hS : 0 ≤ M.toAssortmentModel.netValue S) :
    M.tokenPrice * M.fileCost S ≤ M.toAssortmentModel.maxItemValue * M.chi * M.GBar := by
  simpa [mul_assoc] using
    M.toAssortmentModel.cost_le_of_hasAttentionCapacity (M.hasAttentionCapacity hChi hG) hS

/-- Under shared dilution with $\chi \bar G < \infty$, any file with $R(S) \ge 0$ satisfies
$|S| \le \bar w\, \chi \bar G / (\kappa c_{\min})$. -/
theorem card_le_of_nonneg_netValue (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0))
    {S : Finset ℕ} (hS : 0 ≤ M.toAssortmentModel.netValue S) :
    (S.card : ℝ) ≤ M.toAssortmentModel.maxItemValue * M.chi * M.GBar / (M.tokenPrice * M.cMin) := by
  simpa [mul_assoc] using
    M.toAssortmentModel.card_le_of_hasAttentionCapacity (M.hasAttentionCapacity hChi hG) hS

/-- Under shared dilution with $\chi \bar G < \infty$ and $\bar w > 0$, any file with
$R(S) \ge 0$ satisfies $|S| \le \chi \bar G / \rho$. -/
theorem card_le_div_breakEven_of_nonneg_netValue (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0))
    (hw : 0 < M.toAssortmentModel.maxItemValue)
    {S : Finset ℕ} (hS : 0 ≤ M.toAssortmentModel.netValue S) :
    (S.card : ℝ) ≤ M.chi * M.GBar / M.toAssortmentModel.breakEvenComplianceReal :=
  M.toAssortmentModel.card_le_div_breakEven_of_hasAttentionCapacity
    (M.hasAttentionCapacity hChi hG) hw hS

/-- Under shared dilution with $\chi \bar G < \infty$, any file with $R(S) \ge 0$ satisfies
$|S| \le \chi \bar G / \rho$ in `ℝ≥0∞`. -/
theorem ennreal_card_le_of_nonneg_netValue (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0))
    {S : Finset ℕ} (hS : 0 ≤ M.toAssortmentModel.netValue S) :
    (S.card : ℝ≥0∞) ≤ ENNReal.ofReal (M.chi * M.GBar) / M.toAssortmentModel.breakEvenCompliance :=
  M.toAssortmentModel.ennreal_card_le_of_hasAttentionCapacity (M.hasAttentionCapacity hChi hG) hS

/-- Under shared dilution with $\chi \bar G < \infty$, if $B \ge \bar w \chi \bar G / \kappa$,
the token budget never binds. -/
theorem isOptimalFile_iff_isUncappedOptimalFile (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0))
    {B : ℝ} (hBudget : M.toAssortmentModel.maxItemValue * M.chi * M.GBar / M.tokenPrice ≤ B)
    (N : ℕ) (S : Finset ℕ) :
    M.toAssortmentModel.IsOptimalFile B N S ↔ M.toAssortmentModel.IsUncappedOptimalFile N S := by
  have hBudget' :
      M.toAssortmentModel.maxItemValue * (M.chi * M.GBar) / M.toAssortmentModel.tokenPrice ≤ B := by
    simpa [mul_assoc] using hBudget
  exact M.toAssortmentModel.isOptimalFile_iff_isUncappedOptimalFile_of_hasAttentionCapacity
    (M.hasAttentionCapacity hChi hG) hBudget' N S

/-- Every optimal file $S^\star$ under shared dilution for $B \ge 0$ has $R(S^\star) \ge 0$. -/
theorem IsOptimalFile.nonneg_netValue (M : SharedDilutionModel) {B : ℝ} (hB : 0 ≤ B)
    {N : ℕ} {S : Finset ℕ} (hS : M.toAssortmentModel.IsOptimalFile B N S) :
    0 ≤ M.toAssortmentModel.netValue S :=
  hS.nonneg_netValue hB

/-- Under shared dilution with $\chi \bar G < \infty$, every optimal file $S^\star$ for
$B \ge 0$ satisfies $\kappa C(S^\star) \le \bar w\, \chi \bar G$. -/
theorem IsOptimalFile.cost_le (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0))
    {B : ℝ} (hB : 0 ≤ B) {N : ℕ} {S : Finset ℕ}
    (hS : M.toAssortmentModel.IsOptimalFile B N S) :
    M.tokenPrice * M.fileCost S ≤ M.toAssortmentModel.maxItemValue * M.chi * M.GBar :=
  M.cost_le_of_nonneg_netValue hChi hG (hS.nonneg_netValue hB)

/-- Under shared dilution with $\chi \bar G < \infty$, every optimal file $S^\star$ for
$B \ge 0$ satisfies $|S^\star| \le \bar w\, \chi \bar G / (\kappa c_{\min})$. -/
theorem IsOptimalFile.card_le (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0))
    {B : ℝ} (hB : 0 ≤ B) {N : ℕ} {S : Finset ℕ}
    (hS : M.toAssortmentModel.IsOptimalFile B N S) :
    (S.card : ℝ) ≤ M.toAssortmentModel.maxItemValue * M.chi * M.GBar / (M.tokenPrice * M.cMin) :=
  M.card_le_of_nonneg_netValue hChi hG (hS.nonneg_netValue hB)

/-- Under shared dilution, when $\chi \bar G = 1$, every file with $R(S) \ge 0$ has
$C(S) \le \bar w / \kappa$. -/
theorem singleChoice_cost_le (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0))
    (hSingle : M.chi * M.GBar = 1)
    {S : Finset ℕ} (hS : 0 ≤ M.toAssortmentModel.netValue S) :
    M.fileCost S ≤ M.toAssortmentModel.maxItemValue / M.tokenPrice := by
  have hCost := M.cost_le_of_nonneg_netValue hChi hG hS
  rw [mul_assoc, hSingle, mul_one] at hCost
  exact (le_div_iff₀' M.tokenPrice_pos).mpr hCost

/-- Under shared dilution, when $\chi \bar G = 1$, every file with $R(S) \ge 0$ has
$|S| \le \bar w / (\kappa c_{\min})$. -/
theorem singleChoice_card_le (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0))
    (hSingle : M.chi * M.GBar = 1)
    {S : Finset ℕ} (hS : 0 ≤ M.toAssortmentModel.netValue S) :
    (S.card : ℝ) ≤ M.toAssortmentModel.maxItemValue / (M.tokenPrice * M.cMin) := by
  have hCard := M.card_le_of_nonneg_netValue hChi hG hS
  rwa [mul_assoc, hSingle, mul_one] at hCard

end SharedDilutionModel

/-! ### Accretion File and Corollary 1: Unbounded Suboptimality of Accretion -/

/-- The accretion file $S_N^{\mathrm{acc}} = \{i \in [N] : v_i^{\mathrm{solo}} > 0\}$. -/
noncomputable def accretionFile (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ : ℝ) (N : ℕ) :
    Finset ℕ :=
  (pool N).filter (fun i ↦ 0 < soloValue c w q κ i)

/-- Definitional unfolding lemma for `accretionFile`. -/
theorem accretionFile_def (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ : ℝ) (N : ℕ) :
    accretionFile c w q κ N = (pool N).filter (fun i ↦ 0 < soloValue c w q κ i) := rfl

/-- The accretion closure
$\overline{S}_N^{\mathrm{acc}} = \{i \in [N] : v_i^{\mathrm{solo}} \ge 0\}$. -/
noncomputable def accretionClosure (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ : ℝ) (N : ℕ) :
    Finset ℕ :=
  (pool N).filter (fun i ↦ 0 ≤ soloValue c w q κ i)

/-- Definitional unfolding lemma for `accretionClosure`. -/
theorem accretionClosure_def (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ : ℝ) (N : ℕ) :
    accretionClosure c w q κ N = (pool N).filter (fun i ↦ 0 ≤ soloValue c w q κ i) := rfl

/-- Membership characterization for `accretionFile`. -/
@[simp]
theorem mem_accretionFile_iff (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ : ℝ) (N i : ℕ) :
    i ∈ accretionFile c w q κ N ↔ i ∈ pool N ∧ 0 < soloValue c w q κ i := by
  rw [accretionFile_def, Finset.mem_filter]

/-- Membership characterization for `accretionClosure`. -/
@[simp]
theorem mem_accretionClosure_iff (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ : ℝ) (N i : ℕ) :
    i ∈ accretionClosure c w q κ N ↔ i ∈ pool N ∧ 0 ≤ soloValue c w q κ i := by
  rw [accretionClosure_def, Finset.mem_filter]

/-- The accretion file is a subset of the candidate pool $[N]$. -/
theorem accretionFile_subset_pool (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ : ℝ) (N : ℕ) :
    accretionFile c w q κ N ⊆ pool N :=
  Finset.filter_subset _ _

/-- The accretion closure is a subset of the candidate pool $[N]$. -/
theorem accretionClosure_subset_pool (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ : ℝ) (N : ℕ) :
    accretionClosure c w q κ N ⊆ pool N :=
  Finset.filter_subset _ _

/-- The accretion file is contained in the accretion closure. -/
theorem accretionFile_subset_accretionClosure (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (κ : ℝ)
    (N : ℕ) :
    accretionFile c w q κ N ⊆ accretionClosure c w q κ N := by
  intro i hi
  rw [mem_accretionFile_iff] at hi
  rw [mem_accretionClosure_iff]
  exact ⟨hi.1, le_of_lt hi.2⟩

namespace AssortmentModel

/-- The accretion file $S_N^{\mathrm{acc}}$ under an `AssortmentModel`. -/
noncomputable def accretionFile (M : AssortmentModel) (N : ℕ) : Finset ℕ :=
  Papers.arxiv_2610_11007.accretionFile M.tokenCost M.itemValue M.compliance M.tokenPrice N

/-- Definitional unfolding lemma for `AssortmentModel.accretionFile`. -/
theorem accretionFile_def (M : AssortmentModel) (N : ℕ) :
    M.accretionFile N =
      Papers.arxiv_2610_11007.accretionFile
        M.tokenCost M.itemValue M.compliance M.tokenPrice N :=
  rfl

/-- The accretion closure $\overline{S}_N^{\mathrm{acc}}$ under an `AssortmentModel`. -/
noncomputable def accretionClosure (M : AssortmentModel) (N : ℕ) : Finset ℕ :=
  Papers.arxiv_2610_11007.accretionClosure
    M.tokenCost M.itemValue M.compliance M.tokenPrice N

/-- Definitional unfolding lemma for `AssortmentModel.accretionClosure`. -/
theorem accretionClosure_def (M : AssortmentModel) (N : ℕ) :
    M.accretionClosure N =
      Papers.arxiv_2610_11007.accretionClosure
        M.tokenCost M.itemValue M.compliance M.tokenPrice N :=
  rfl

/-- Membership characterization for `AssortmentModel.accretionFile`. -/
@[simp]
theorem mem_accretionFile_iff (M : AssortmentModel) (N i : ℕ) :
    i ∈ M.accretionFile N ↔ i ∈ pool N ∧ 0 < M.soloValue i :=
  Papers.arxiv_2610_11007.mem_accretionFile_iff _ _ _ _ N i

/-- Membership characterization for `AssortmentModel.accretionClosure`. -/
@[simp]
theorem mem_accretionClosure_iff (M : AssortmentModel) (N i : ℕ) :
    i ∈ M.accretionClosure N ↔ i ∈ pool N ∧ 0 ≤ M.soloValue i :=
  Papers.arxiv_2610_11007.mem_accretionClosure_iff _ _ _ _ N i

/-- `AssortmentModel.accretionFile` is a subset of `pool N`. -/
theorem accretionFile_subset_pool (M : AssortmentModel) (N : ℕ) :
    M.accretionFile N ⊆ pool N :=
  Papers.arxiv_2610_11007.accretionFile_subset_pool _ _ _ _ N

/-- `AssortmentModel.accretionClosure` is a subset of `pool N`. -/
theorem accretionClosure_subset_pool (M : AssortmentModel) (N : ℕ) :
    M.accretionClosure N ⊆ pool N :=
  Papers.arxiv_2610_11007.accretionClosure_subset_pool _ _ _ _ N

/-- `AssortmentModel.accretionFile` is a subset of `AssortmentModel.accretionClosure`. -/
theorem accretionFile_subset_accretionClosure (M : AssortmentModel) (N : ℕ) :
    M.accretionFile N ⊆ M.accretionClosure N :=
  Papers.arxiv_2610_11007.accretionFile_subset_accretionClosure _ _ _ _ N

/-- If infinitely many candidates have positive standalone value, then $|S_N^{\mathrm{acc}}| \to
\infty$ as $N \to \infty$. -/
theorem tendsto_card_accretionFile_of_infinite (M : AssortmentModel)
    (hInf : {i : ℕ | 0 < M.soloValue i}.Infinite) :
    Filter.Tendsto (fun N ↦ (M.accretionFile N).card) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro k
  have hPosInf : {i : ℕ | 1 ≤ i ∧ 0 < M.soloValue i}.Infinite := by
    have hDiff : ({i : ℕ | 0 < M.soloValue i} \ {0}).Infinite :=
      hInf.sdiff (Set.finite_singleton 0)
    refine hDiff.mono fun i hi ↦ ?_
    exact ⟨Nat.succ_le_of_lt (Nat.pos_of_ne_zero hi.2), hi.1⟩
  obtain ⟨F, hFSub, hFCard⟩ := hPosInf.exists_subset_card_eq k
  refine ⟨F.sup id, fun N hN ↦ ?_⟩
  rw [← hFCard]
  refine Finset.card_le_card fun i hiF ↦ ?_
  have hiMem : 1 ≤ i ∧ 0 < M.soloValue i := hFSub hiF
  rw [M.mem_accretionFile_iff, mem_pool_iff]
  exact ⟨⟨hiMem.1, le_trans (Finset.le_sup (f := id) hiF) hN⟩, hiMem.2⟩

end AssortmentModel

namespace SharedDilutionModel

/-- Under shared dilution with $\chi \bar G < \infty$, every file $S$ satisfies
$R(S) \le \bar w\, \chi \bar G - \kappa c_{\min} |S|$. -/
theorem netValue_le_chi_GBar_sub_card (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0))
    (S : Finset ℕ) :
    M.toAssortmentModel.netValue S ≤
      M.toAssortmentModel.maxItemValue * M.chi * M.GBar -
        M.tokenPrice * M.cMin * (S.card : ℝ) := by
  have hBase := M.netValue_le_chi_GBar hChi hG S
  have hCardCost : M.tokenPrice * M.cMin * (S.card : ℝ) ≤ M.tokenPrice * M.fileCost S := by
    calc
      M.tokenPrice * M.cMin * (S.card : ℝ)
          = M.tokenPrice * ((S.card : ℝ) * M.cMin) := by ring
      _ ≤ M.tokenPrice * M.fileCost S :=
          mul_le_mul_of_nonneg_left (M.toAssortmentModel.card_mul_cMin_le_fileCost S)
            (le_of_lt M.tokenPrice_pos)
  linarith

/-- Under shared dilution with $\chi \bar G < \infty$, for any optimal file $S^\star_N$ under
$B \ge 0$, the accretion suboptimality gap satisfies
$R(S^\star_N) - R(S_N^{\mathrm{acc}}) \ge
  \kappa c_{\min} |S_N^{\mathrm{acc}}| - \bar w\, \chi \bar G$. -/
theorem accretion_suboptimality_ge (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0))
    {B : ℝ} (hB : 0 ≤ B) {N : ℕ} {SStar : Finset ℕ}
    (hSStar : M.toAssortmentModel.IsOptimalFile B N SStar) :
    M.tokenPrice * M.cMin * ((M.toAssortmentModel.accretionFile N).card : ℝ) -
        M.toAssortmentModel.maxItemValue * M.chi * M.GBar ≤
      M.toAssortmentModel.netValue SStar -
        M.toAssortmentModel.netValue (M.toAssortmentModel.accretionFile N) := by
  have hOptNonneg : 0 ≤ M.toAssortmentModel.netValue SStar := hSStar.nonneg_netValue hB
  have hAccLe := M.netValue_le_chi_GBar_sub_card hChi hG (M.toAssortmentModel.accretionFile N)
  linarith

/-- Under shared dilution with $\chi \bar G < \infty$, if $|S_N^{\mathrm{acc}}| \to \infty$ in
`ℝ`, then $R(S^\star_N) - R(S_N^{\mathrm{acc}}) \to \infty$. -/
theorem tendsto_accretion_suboptimality (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0))
    {B : ℝ} (hB : 0 ≤ B) {SStar : ℕ → Finset ℕ}
    (hSStar : ∀ N, M.toAssortmentModel.IsOptimalFile B N (SStar N))
    (hTendsto : Filter.Tendsto (fun N ↦ ((M.toAssortmentModel.accretionFile N).card : ℝ))
      Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N ↦ M.toAssortmentModel.netValue (SStar N) -
        M.toAssortmentModel.netValue (M.toAssortmentModel.accretionFile N))
      Filter.atTop Filter.atTop := by
  have hSlopePos : 0 < M.tokenPrice * M.cMin := mul_pos M.tokenPrice_pos M.cMin_pos
  have hScaled :
      Filter.Tendsto
        (fun N ↦ M.tokenPrice * M.cMin * ((M.toAssortmentModel.accretionFile N).card : ℝ) -
          M.toAssortmentModel.maxItemValue * M.chi * M.GBar)
        Filter.atTop Filter.atTop := by
    simpa [sub_eq_add_neg] using
      (Filter.Tendsto.const_mul_atTop hSlopePos hTendsto).atTop_add tendsto_const_nhds
  exact Filter.tendsto_atTop_mono
    (fun N ↦ M.accretion_suboptimality_ge hChi hG hB (hSStar N)) hScaled

/-- Under shared dilution with $\chi \bar G < \infty$, if $|S_N^{\mathrm{acc}}| \to \infty$ in
`ℕ`, then $R(S^\star_N) - R(S_N^{\mathrm{acc}}) \to \infty$. -/
theorem tendsto_accretion_suboptimality_nat (M : SharedDilutionModel)
    (hChi : BddAbove (Set.range fun i ↦ M.intrinsicCompliance i / M.attentionLoad i))
    (hG : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0))
    {B : ℝ} (hB : 0 ≤ B) {SStar : ℕ → Finset ℕ}
    (hSStar : ∀ N, M.toAssortmentModel.IsOptimalFile B N (SStar N))
    (hTendsto : Filter.Tendsto (fun N ↦ (M.toAssortmentModel.accretionFile N).card)
      Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N ↦ M.toAssortmentModel.netValue (SStar N) -
        M.toAssortmentModel.netValue (M.toAssortmentModel.accretionFile N))
      Filter.atTop Filter.atTop := by
  refine M.tendsto_accretion_suboptimality hChi hG hB hSStar ?_
  rw [Filter.tendsto_atTop_atTop] at hTendsto ⊢
  intro b
  obtain ⟨k, hk⟩ := exists_nat_ge b
  obtain ⟨N₀, hN₀⟩ := hTendsto k
  exact ⟨N₀, fun N hN ↦ le_trans hk (Nat.cast_le.mpr (hN₀ N hN))⟩

end SharedDilutionModel

/-- Explicit shared-dilution witness for unbounded accretion loss: identical candidates with
$\theta_i = a_i = 1$, $c_i = 1$, $w_i = 1$, $\kappa = 1/4$, and $g(x) = 1 / (1 + x)$, so
$w_i g(1) = 1/2 > 1/4 = \kappa c_i$ and $\chi \bar G = 1 < \infty$. -/
noncomputable def infiniteAccretionModel : SharedDilutionModel where
  tokenCost := fun _ ↦ 1
  cMin := 1
  relevanceProb := fun _ ↦ 1
  conditionalGain := fun _ ↦ 1
  tokenPrice := 1 / 4
  intrinsicCompliance := fun _ ↦ 1
  attentionLoad := fun _ ↦ 1
  dilutionCurve := fun x ↦ 1 / (1 + x)
  cMin_pos := by norm_num
  cMin_le := fun _ ↦ le_rfl
  relevanceProb_nonneg := fun _ ↦ by norm_num
  relevanceProb_le_one := fun _ ↦ le_rfl
  tokenPrice_pos := by norm_num
  bddAbove_itemValue := ⟨1, by rintro _ ⟨_, rfl⟩; norm_num⟩
  intrinsicCompliance_pos := fun _ ↦ by norm_num
  attentionLoad_pos := fun _ ↦ by norm_num
  dilutionCurve_pos := fun x hx ↦ by positivity
  dilutionCurve_le_one := fun x hx ↦ div_le_one_of_le₀ (by linarith) (by positivity)
  dilutionCurve_antitone := by
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := hx
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  dilutionCurve_zero := by norm_num
  singleton_compliance_lt_one := fun _ ↦ by norm_num

/-- In `infiniteAccretionModel`, the intrinsic-compliance-to-load ratio is bounded above by $1$. -/
theorem infiniteAccretionModel_bddAbove_chi :
    BddAbove
      (Set.range fun i ↦
        infiniteAccretionModel.intrinsicCompliance i / infiniteAccretionModel.attentionLoad i) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨_, rfl⟩
  dsimp only [infiniteAccretionModel]
  norm_num

/-- In `infiniteAccretionModel`, $x g(x) = x / (1 + x)$ is bounded above by $1$ on $[0, \infty)$. -/
theorem infiniteAccretionModel_bddAbove_GBar :
    BddAbove
      ((fun x ↦ x * infiniteAccretionModel.dilutionCurve x) '' Set.Ici 0) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx0 : 0 ≤ x := hx
  dsimp only [infiniteAccretionModel]
  rw [mul_one_div]
  exact div_le_one_of_le₀ (by linarith) (by positivity)

/-- In `infiniteAccretionModel`, every instruction has positive standalone value $1/4$, so
$S_N^{\mathrm{acc}} = [N]$. -/
theorem infiniteAccretionModel_accretionFile_eq_pool (N : ℕ) :
    infiniteAccretionModel.toAssortmentModel.accretionFile N = pool N := by
  ext i
  rw [AssortmentModel.mem_accretionFile_iff, AssortmentModel.soloValue_def, soloValue_def,
    AssortmentModel.itemValue_def]
  simp only [SharedDilutionModel.toAssortmentModel_relevanceProb,
    SharedDilutionModel.toAssortmentModel_conditionalGain,
    SharedDilutionModel.toAssortmentModel_compliance,
    SharedDilutionModel.toAssortmentModel_tokenPrice,
    SharedDilutionModel.toAssortmentModel_tokenCost,
    SharedDilutionModel.singleton_compliance_eq]
  dsimp only [infiniteAccretionModel]
  norm_num

/-- In `infiniteAccretionModel`, the accretion suboptimality gap tends to $\infty$ as $N \to
\infty$ for any family of optimal files under any budget $B \ge 0$. -/
theorem infiniteAccretionModel_tendsto_accretion_suboptimality {B : ℝ} (hB : 0 ≤ B)
    {SStar : ℕ → Finset ℕ}
    (hSStar : ∀ N, infiniteAccretionModel.toAssortmentModel.IsOptimalFile B N (SStar N)) :
    Filter.Tendsto
      (fun N ↦ infiniteAccretionModel.toAssortmentModel.netValue (SStar N) -
        infiniteAccretionModel.toAssortmentModel.netValue
          (infiniteAccretionModel.toAssortmentModel.accretionFile N))
      Filter.atTop Filter.atTop := by
  refine infiniteAccretionModel.tendsto_accretion_suboptimality_nat
    infiniteAccretionModel_bddAbove_chi infiniteAccretionModel_bddAbove_GBar hB hSStar ?_
  have hCard : ∀ N, (infiniteAccretionModel.toAssortmentModel.accretionFile N).card = N := by
    intro N
    rw [infiniteAccretionModel_accretionFile_eq_pool N, card_pool]
  simp_rw [hCard]
  exact Filter.tendsto_id

/-! ### Proposition 2: Without Dilution, Accretion is Optimal -/

/-- Partitioning a finite sum over `S` into `S ∩ P` and `S \ P`. -/
private theorem sum_inter_add_sum_sdiff (f : ℕ → ℝ) (S P : Finset ℕ) :
    (∑ i ∈ S ∩ P, f i) + (∑ i ∈ S \ P, f i) = ∑ i ∈ S, f i := by
  have hDisj : Disjoint (S ∩ P) (S \ P) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hUnion : (S ∩ P) ∪ (S \ P) = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hx : x ∈ P <;> simp [hx]
  rw [← Finset.sum_union hDisj, hUnion]

/-- Partitioning a finite sum over `S` into `S.filter p` and `S \ S.filter p`. -/
private theorem sum_filter_add_sum_sdiff_filter (f : ℕ → ℝ) (S : Finset ℕ) (p : ℕ → Prop)
    [DecidablePred p] :
    (∑ i ∈ S.filter p, f i) + (∑ i ∈ S \ S.filter p, f i) = ∑ i ∈ S, f i := by
  have hInter : S ∩ S.filter p = S.filter p :=
    Finset.inter_eq_right.mpr (Finset.filter_subset p S)
  nth_rw 1 [← hInter]
  exact sum_inter_add_sum_sdiff f S (S.filter p)

/-- When compliance does not depend on the file ($q_i(S) = q_i$ for all $i \in S$), net value
is additive: $R(S) = \sum_{i \in S} v_i^{\mathrm{solo}}$. -/
theorem netValue_eq_sum_soloValue (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ) (q0 : ℕ → ℝ) (κ : ℝ)
    (hq : ∀ S i, i ∈ S → q S i = q0 i) (S : Finset ℕ) :
    netValue c w q κ S = ∑ i ∈ S, soloValue c w q κ i := by
  rw [netValue_def, grossValue_def, fileCost_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [soloValue_def, hq S i hi, hq {i} i (Finset.mem_singleton_self i)]

/-- When compliance does not depend on the file and $C(S_N^{\mathrm{acc}}) \le B$, the accretion
file $S_N^{\mathrm{acc}}$ is optimal. -/
theorem isOptimalFile_accretionFile_of_noDilution (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ)
    (q0 : ℕ → ℝ) (κ B : ℝ) (N : ℕ)
    (hq : ∀ S i, i ∈ S → q S i = q0 i)
    (hBudget : fileCost c (accretionFile c w q κ N) ≤ B) :
    IsOptimalFile c w q κ B N (accretionFile c w q κ N) := by
  refine ⟨⟨accretionFile_subset_pool c w q κ N, hBudget⟩, fun S' hS' ↦ ?_⟩
  rw [netValue_eq_sum_soloValue c w q q0 κ hq S',
    netValue_eq_sum_soloValue c w q q0 κ hq (accretionFile c w q κ N)]
  let A := accretionFile c w q κ N
  have hSplitS' :
      (∑ i ∈ S' ∩ A, soloValue c w q κ i) + (∑ i ∈ S' \ A, soloValue c w q κ i) =
        ∑ i ∈ S', soloValue c w q κ i :=
    sum_inter_add_sum_sdiff (soloValue c w q κ) S' A
  have hSplitA :
      (∑ i ∈ S' ∩ A, soloValue c w q κ i) + (∑ i ∈ A \ S', soloValue c w q κ i) =
        ∑ i ∈ A, soloValue c w q κ i := by
    rw [Finset.inter_comm S' A]
    exact sum_inter_add_sum_sdiff (soloValue c w q κ) A S'
  have hNonposDiff : ∑ i ∈ S' \ A, soloValue c w q κ i ≤ 0 := by
    refine Finset.sum_nonpos fun i hi ↦ ?_
    rw [Finset.mem_sdiff] at hi
    have hiPool : i ∈ pool N := hS'.1 hi.1
    by_contra hPos
    push Not at hPos
    exact hi.2 ((mem_accretionFile_iff c w q κ N i).mpr ⟨hiPool, hPos⟩)
  have hNonnegDiff : 0 ≤ ∑ i ∈ A \ S', soloValue c w q κ i := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    rw [Finset.mem_sdiff] at hi
    exact le_of_lt ((mem_accretionFile_iff c w q κ N i).mp hi.1).2
  linarith

/-- When compliance does not depend on the file and $C(S_N^{\mathrm{acc}}) \le B$, the optimal
files are precisely the feasible files $S$ satisfying
$S_N^{\mathrm{acc}} \subseteq S \subseteq \overline{S}_N^{\mathrm{acc}}$. -/
theorem isOptimalFile_iff_between_accretion_of_noDilution (c w : ℕ → ℝ) (q : Finset ℕ → ℕ → ℝ)
    (q0 : ℕ → ℝ) (κ B : ℝ) (N : ℕ)
    (hq : ∀ S i, i ∈ S → q S i = q0 i)
    (hBudget : fileCost c (accretionFile c w q κ N) ≤ B) (S : Finset ℕ) :
    IsOptimalFile c w q κ B N S ↔
      accretionFile c w q κ N ⊆ S ∧ S ⊆ accretionClosure c w q κ N ∧ fileCost c S ≤ B := by
  let A := accretionFile c w q κ N
  let C := accretionClosure c w q κ N
  have hAOpt : IsOptimalFile c w q κ B N A :=
    isOptimalFile_accretionFile_of_noDilution c w q q0 κ B N hq hBudget
  constructor
  · intro hOpt
    have hValEq : netValue c w q κ A = netValue c w q κ S :=
      le_antisymm (hOpt.2 A hAOpt.1) (hAOpt.2 S hOpt.1)
    rw [netValue_eq_sum_soloValue c w q q0 κ hq A,
      netValue_eq_sum_soloValue c w q q0 κ hq S] at hValEq
    have hSplitS :
        (∑ i ∈ S ∩ A, soloValue c w q κ i) + (∑ i ∈ S \ A, soloValue c w q κ i) =
          ∑ i ∈ S, soloValue c w q κ i :=
      sum_inter_add_sum_sdiff (soloValue c w q κ) S A
    have hSplitA :
        (∑ i ∈ S ∩ A, soloValue c w q κ i) + (∑ i ∈ A \ S, soloValue c w q κ i) =
          ∑ i ∈ A, soloValue c w q κ i := by
      rw [Finset.inter_comm S A]
      exact sum_inter_add_sum_sdiff (soloValue c w q κ) A S
    have hSumZero :
        (∑ i ∈ A \ S, soloValue c w q κ i) + (∑ i ∈ S \ A, (- soloValue c w q κ i)) = 0 := by
      simp only [Finset.sum_neg_distrib]
      linarith
    have hNonneg1 : 0 ≤ ∑ i ∈ A \ S, soloValue c w q κ i := by
      refine Finset.sum_nonneg fun i hi ↦ ?_
      exact le_of_lt ((mem_accretionFile_iff c w q κ N i).mp (Finset.mem_sdiff.mp hi).1).2
    have hNonneg2 : 0 ≤ ∑ i ∈ S \ A, (- soloValue c w q κ i) := by
      refine Finset.sum_nonneg fun i hi ↦ ?_
      rw [Finset.mem_sdiff] at hi
      have hiPool : i ∈ pool N := hOpt.1.1 hi.1
      have hNotPos : ¬ (0 < soloValue c w q κ i) :=
        fun hPos ↦ hi.2 ((mem_accretionFile_iff c w q κ N i).mpr ⟨hiPool, hPos⟩)
      linarith
    have hZero1 : ∑ i ∈ A \ S, soloValue c w q κ i = 0 := by linarith
    have hZero2 : ∑ i ∈ S \ A, (- soloValue c w q κ i) = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
      le_of_lt ((mem_accretionFile_iff c w q κ N i).mp (Finset.mem_sdiff.mp hi).1).2] at hZero1
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ by
      rw [Finset.mem_sdiff] at hi
      have hiPool : i ∈ pool N := hOpt.1.1 hi.1
      have hNotPos : ¬ (0 < soloValue c w q κ i) :=
        fun hPos ↦ hi.2 ((mem_accretionFile_iff c w q κ N i).mpr ⟨hiPool, hPos⟩)
      linarith] at hZero2
    have hASub : A ⊆ S := by
      intro i hiA
      by_contra hiNotS
      have hPos : 0 < soloValue c w q κ i := ((mem_accretionFile_iff c w q κ N i).mp hiA).2
      have hEq0 : soloValue c w q κ i = 0 := hZero1 i (Finset.mem_sdiff.mpr ⟨hiA, hiNotS⟩)
      linarith
    have hSubC : S ⊆ C := by
      intro i hiS
      by_cases hiA : i ∈ A
      · exact accretionFile_subset_accretionClosure c w q κ N hiA
      · have hNegEq0 : - soloValue c w q κ i = 0 := hZero2 i (Finset.mem_sdiff.mpr ⟨hiS, hiA⟩)
        exact (mem_accretionClosure_iff c w q κ N i).mpr ⟨hOpt.1.1 hiS, by linarith⟩
    exact ⟨hASub, hSubC, hOpt.1.2⟩
  · rintro ⟨hASub, hSubC, hCost⟩
    have hSubPool : S ⊆ pool N :=
      Finset.Subset.trans hSubC (accretionClosure_subset_pool c w q κ N)
    refine ⟨⟨hSubPool, hCost⟩, fun S' hS' ↦ ?_⟩
    have hLeA : netValue c w q κ S' ≤ netValue c w q κ A := hAOpt.2 S' hS'
    have hEqA : netValue c w q κ S = netValue c w q κ A := by
      rw [netValue_eq_sum_soloValue c w q q0 κ hq S,
        netValue_eq_sum_soloValue c w q q0 κ hq A]
      have hSplit :
          (∑ i ∈ S ∩ A, soloValue c w q κ i) + (∑ i ∈ S \ A, soloValue c w q κ i) =
            ∑ i ∈ S, soloValue c w q κ i :=
        sum_inter_add_sum_sdiff (soloValue c w q κ) S A
      have hInterEq : S ∩ A = A := Finset.inter_eq_right.mpr hASub
      have hDiffZero : ∑ i ∈ S \ A, soloValue c w q κ i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_sdiff] at hi
        have hNonneg : 0 ≤ soloValue c w q κ i :=
          ((mem_accretionClosure_iff c w q κ N i).mp (hSubC hi.1)).2
        have hNotPos : ¬ (0 < soloValue c w q κ i) :=
          fun hPos ↦ hi.2 ((mem_accretionFile_iff c w q κ N i).mpr ⟨hSubPool hi.1, hPos⟩)
        linarith
      rw [← hSplit, hInterEq, hDiffZero, add_zero]
    linarith

/-- Two-item counterexample showing the budget hypothesis $C(S_N^{\mathrm{acc}}) \le B$ cannot be
omitted for accretion optimality without dilution: with two identical items of standalone value
$1$ and cost $1$, and budget $B = 1$, every optimal file is a singleton and does not contain
$S_2^{\mathrm{acc}}$. -/
noncomputable def noDilutionBudgetCounterexample : AssortmentModel where
  tokenCost := fun _ ↦ 1
  cMin := 1
  relevanceProb := fun _ ↦ 1
  conditionalGain := fun _ ↦ 3
  compliance := fun _ _ ↦ 1 / 2
  tokenPrice := 1 / 2
  cMin_pos := by norm_num
  cMin_le := fun _ ↦ le_rfl
  relevanceProb_nonneg := fun _ ↦ by norm_num
  relevanceProb_le_one := fun _ ↦ le_rfl
  compliance_nonneg := fun _ _ ↦ by norm_num
  compliance_lt_one := fun _ _ ↦ by norm_num
  tokenPrice_pos := by norm_num
  bddAbove_itemValue := ⟨3, by rintro _ ⟨_, rfl⟩; norm_num⟩

/-- In `noDilutionBudgetCounterexample`, both items $1$ and $2$ belong to $S_2^{\mathrm{acc}}$,
which exceeds the budget $B = 1$, and no optimal file at $B = 1$ contains $S_2^{\mathrm{acc}}$. -/
theorem noDilutionBudgetCounterexample_spec :
    noDilutionBudgetCounterexample.accretionFile 2 = {1, 2} ∧
      1 < noDilutionBudgetCounterexample.fileCost
        (noDilutionBudgetCounterexample.accretionFile 2) ∧
      noDilutionBudgetCounterexample.IsOptimalFile 1 2 {1} ∧
      noDilutionBudgetCounterexample.IsOptimalFile 1 2 {2} ∧
      ∀ S, noDilutionBudgetCounterexample.IsOptimalFile 1 2 S →
        ¬ (noDilutionBudgetCounterexample.accretionFile 2 ⊆ S) := by
  have hAcc : noDilutionBudgetCounterexample.accretionFile 2 = {1, 2} := by
    ext i
    rw [AssortmentModel.mem_accretionFile_iff, AssortmentModel.soloValue_def, soloValue_def,
      AssortmentModel.itemValue_def, mem_pool_iff]
    dsimp only [noDilutionBudgetCounterexample]
    have hSoloPos : (0 : ℝ) < 1 * 3 * (1 / 2) - (1 / 2) * 1 := by norm_num
    simp only [hSoloPos, and_true, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hCostAcc :
      1 < noDilutionBudgetCounterexample.fileCost
        (noDilutionBudgetCounterexample.accretionFile 2) := by
    rw [hAcc, AssortmentModel.fileCost_def, fileCost_def]
    simp [noDilutionBudgetCounterexample]
  have hOptSingleton : ∀ j ∈ ({1, 2} : Finset ℕ),
      noDilutionBudgetCounterexample.IsOptimalFile 1 2 {j} := by
    intro j hj
    refine ⟨⟨?_, ?_⟩, fun S' hS' ↦ ?_⟩
    · intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      rw [mem_pool_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      omega
    · rw [fileCost_singleton]
      dsimp only [noDilutionBudgetCounterexample]
      norm_num
    · have hCardLe : (S'.card : ℝ) ≤ 1 := by
        have h1 : (S'.card : ℝ) * 1 ≤ noDilutionBudgetCounterexample.fileCost S' :=
          noDilutionBudgetCounterexample.card_mul_cMin_le_fileCost S'
        have hFeas : noDilutionBudgetCounterexample.fileCost S' ≤ 1 := hS'.2
        linarith
      have hCardNat : S'.card ≤ 1 := by exact_mod_cast hCardLe
      change netValue noDilutionBudgetCounterexample.tokenCost
          noDilutionBudgetCounterexample.itemValue
          noDilutionBudgetCounterexample.compliance
          noDilutionBudgetCounterexample.tokenPrice S' ≤
        netValue noDilutionBudgetCounterexample.tokenCost
          noDilutionBudgetCounterexample.itemValue
          noDilutionBudgetCounterexample.compliance
          noDilutionBudgetCounterexample.tokenPrice {j}
      rw [netValue_eq_sum_soloValue
          noDilutionBudgetCounterexample.tokenCost
          noDilutionBudgetCounterexample.itemValue
          noDilutionBudgetCounterexample.compliance
          (fun _ ↦ 1 / 2)
          noDilutionBudgetCounterexample.tokenPrice
          (fun _ _ _ ↦ rfl) S',
        netValue_eq_sum_soloValue
          noDilutionBudgetCounterexample.tokenCost
          noDilutionBudgetCounterexample.itemValue
          noDilutionBudgetCounterexample.compliance
          (fun _ ↦ 1 / 2)
          noDilutionBudgetCounterexample.tokenPrice
          (fun _ _ _ ↦ rfl) {j}]
      have hSoloConst : ∀ x,
          soloValue noDilutionBudgetCounterexample.tokenCost
            noDilutionBudgetCounterexample.itemValue
            noDilutionBudgetCounterexample.compliance
            noDilutionBudgetCounterexample.tokenPrice x = 1 := by
        intro x
        rw [soloValue_def, AssortmentModel.itemValue_def]
        dsimp only [noDilutionBudgetCounterexample]
        norm_num
      simp_rw [hSoloConst]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_singleton, Nat.cast_one]
      exact_mod_cast hCardNat
  have hNoContain : ∀ S, noDilutionBudgetCounterexample.IsOptimalFile 1 2 S →
      ¬ (noDilutionBudgetCounterexample.accretionFile 2 ⊆ S) := by
    intro S hS hSub
    rw [hAcc] at hSub
    have hCardGe : 2 ≤ S.card := by
      have hCard2 : ({1, 2} : Finset ℕ).card = 2 := by decide
      rw [← hCard2]
      exact Finset.card_le_card hSub
    have hCostGe : 2 ≤ noDilutionBudgetCounterexample.fileCost S := by
      have h1 : (S.card : ℝ) * 1 ≤ noDilutionBudgetCounterexample.fileCost S :=
        noDilutionBudgetCounterexample.card_mul_cMin_le_fileCost S
      have h2 : (2 : ℝ) ≤ S.card := by exact_mod_cast hCardGe
      linarith
    have hFeas : noDilutionBudgetCounterexample.fileCost S ≤ 1 := hS.1.2
    linarith
  exact ⟨hAcc, hCostAcc, hOptSingleton 1 (by simp), hOptSingleton 2 (by simp), hNoContain⟩

end Papers.arxiv_2610_11007
