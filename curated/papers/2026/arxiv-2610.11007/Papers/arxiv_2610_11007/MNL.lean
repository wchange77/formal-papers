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

public import Papers.arxiv_2610_11007.Sharpness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multinomial Logit Specialization

Formalizes the multinomial logit (MNL) specialization of the shared-dilution model from
Appendix B of Zexuan Liu, Yuning Yang, and Tiancheng Zhao, *Curating Always-Loaded Context for LLM
Agents: A Capacitated Assortment Model with Censored Feedback* (`arXiv:2610.11007v1`), in Lean with
standard axioms.

## Main declarations

- `MNLModel`: multinomial logit curation model with item attraction weights $v_i > 0$ and
  outside-option weight $v_0 > 0$.
- `MNLModel.toSharedDilutionModel`: embedding into `SharedDilutionModel` with
  $g(x) = 1 / (1 + x)$ and $\theta_i = a_i = u_i = v_i / v_0$.
- `MNLModel.chi_eq_one`, `MNLModel.GBar_eq_one`, `MNLModel.hasAttentionCapacity_one`: exact single
  choice constants $\chi = \bar G = \bar Q = 1$.
- `MNLModel.singleDeletionDefect_eq`, `MNLModel.totalDeletionDefect_eq`,
  `MNLModel.sharpCapacityTerm_eq`, `MNLModel.mul_fileCost_le_of_isDeletionStableAt`:
  closed-form deletion-stability identities $e_i(S) = 1$, $E(S) = U(S)$, and sharpened cost bound.
- `benchmarkMNLModel`: concrete non-degenerate MNL instance.

## Source correspondence

- Multinomial logit specialization: Appendix B (`\label{app:mnl}`, `\label{ass:mnl}`).
-/

@[expose] public section

namespace Papers.arxiv_2610_11007

/-! ### Multinomial Logit Specialization -/

/-- Multinomial logit context curation model with item weights $v_i > 0$ and default weight
$v_0 > 0$. -/
@[ext]
structure MNLModel where
  /-- Token cost $c_i$ of instruction $i$. -/
  tokenCost : ℕ → ℝ
  /-- Uniform positive floor $c_{\min}$ on instruction token costs. -/
  cMin : ℝ
  /-- Relevance probability $p_i \in [0, 1]$ of instruction $i$. -/
  relevanceProb : ℕ → ℝ
  /-- Expected conditional gain $r_i \in \mathbb{R}$ of instruction $i$. -/
  conditionalGain : ℕ → ℝ
  /-- Per-token setup price $\kappa > 0$. -/
  tokenPrice : ℝ
  /-- Multinomial logit attraction weight $v_i > 0$ of instruction $i$. -/
  itemWeight : ℕ → ℝ
  /-- Default outside-option weight $v_0 > 0$. -/
  defaultWeight : ℝ
  /-- The minimum token cost $c_{\min}$ is strictly positive. -/
  cMin_pos : 0 < cMin
  /-- Every instruction costs at least $c_{\min}$ tokens. -/
  cMin_le : ∀ i, cMin ≤ tokenCost i
  /-- Relevance probabilities are nonnegative. -/
  relevanceProb_nonneg : ∀ i, 0 ≤ relevanceProb i
  /-- Relevance probabilities are at most $1$. -/
  relevanceProb_le_one : ∀ i, relevanceProb i ≤ 1
  /-- The token price $\kappa$ is strictly positive. -/
  tokenPrice_pos : 0 < tokenPrice
  /-- The per-session item values $w_i = p_i r_i$ are bounded above across all candidates. -/
  bddAbove_itemValue : BddAbove (Set.range fun i ↦ relevanceProb i * conditionalGain i)
  /-- Multinomial logit attraction weights $v_i$ are strictly positive. -/
  itemWeight_pos : ∀ i, 0 < itemWeight i
  /-- Default outside-option weight $v_0$ is strictly positive. -/
  defaultWeight_pos : 0 < defaultWeight

namespace MNLModel

/-- Relative attraction weight $u_i = v_i / v_0$ of instruction $i$. -/
noncomputable def relWeight (M : MNLModel) (i : ℕ) : ℝ := M.itemWeight i / M.defaultWeight

/-- Definitional unfolding lemma for `MNLModel.relWeight`. -/
theorem relWeight_def (M : MNLModel) (i : ℕ) : M.relWeight i = M.itemWeight i / M.defaultWeight :=
  rfl

/-- Every relative attraction weight $u_i$ is strictly positive. -/
theorem relWeight_pos (M : MNLModel) (i : ℕ) : 0 < M.relWeight i :=
  div_pos (M.itemWeight_pos i) M.defaultWeight_pos

/-- Total attraction weight $V(S) = \sum_{i \in S} v_i$ of a file $S$. -/
def totalWeight (M : MNLModel) (S : Finset ℕ) : ℝ := ∑ i ∈ S, M.itemWeight i

/-- Definitional unfolding lemma for `MNLModel.totalWeight`. -/
theorem totalWeight_def (M : MNLModel) (S : Finset ℕ) : M.totalWeight S = ∑ i ∈ S, M.itemWeight i :=
  rfl

/-- Total attraction weight $V(S)$ is always nonnegative. -/
theorem totalWeight_nonneg (M : MNLModel) (S : Finset ℕ) : 0 ≤ M.totalWeight S :=
  Finset.sum_nonneg fun i _ ↦ le_of_lt (M.itemWeight_pos i)

/-- Total relative weight $U(S) = \sum_{i \in S} u_i$ of a file $S$. -/
noncomputable def totalRelWeight (M : MNLModel) (S : Finset ℕ) : ℝ := ∑ i ∈ S, M.relWeight i

/-- Definitional unfolding lemma for `MNLModel.totalRelWeight`. -/
theorem totalRelWeight_def (M : MNLModel) (S : Finset ℕ) :
    M.totalRelWeight S = ∑ i ∈ S, M.relWeight i := rfl

/-- Total relative weight $U(S)$ is always nonnegative. -/
theorem totalRelWeight_nonneg (M : MNLModel) (S : Finset ℕ) : 0 ≤ M.totalRelWeight S :=
  Finset.sum_nonneg fun i _ ↦ le_of_lt (M.relWeight_pos i)

/-- Total relative weight satisfies $U(S) = V(S) / v_0$. -/
theorem totalRelWeight_eq_div (M : MNLModel) (S : Finset ℕ) :
    M.totalRelWeight S = M.totalWeight S / M.defaultWeight := by
  simp only [totalRelWeight_def, totalWeight_def, relWeight_def, div_eq_mul_inv, ← Finset.sum_mul]

/-- Multinomial logit denominator $D(S) = 1 + U(S)$ of a file $S$. -/
noncomputable def denom (M : MNLModel) (S : Finset ℕ) : ℝ := 1 + M.totalRelWeight S

/-- Definitional unfolding lemma for `MNLModel.denom`. -/
theorem denom_def (M : MNLModel) (S : Finset ℕ) : M.denom S = 1 + M.totalRelWeight S := rfl

/-- The denominator $D(S)$ is strictly positive. -/
theorem denom_pos (M : MNLModel) (S : Finset ℕ) : 0 < M.denom S :=
  (denom_def M S) ▸ add_pos_of_pos_of_nonneg zero_lt_one (M.totalRelWeight_nonneg S)

/-- Embed an `MNLModel` into `SharedDilutionModel` with $g(x) = 1 / (1 + x)$ and
$\theta_i = a_i = u_i = v_i / v_0$. -/
noncomputable def toSharedDilutionModel (M : MNLModel) : SharedDilutionModel :=
  { tokenCost := M.tokenCost, cMin := M.cMin, relevanceProb := M.relevanceProb
    conditionalGain := M.conditionalGain, tokenPrice := M.tokenPrice
    intrinsicCompliance := M.relWeight, attentionLoad := M.relWeight
    dilutionCurve := fun x ↦ 1 / (1 + x), cMin_pos := M.cMin_pos, cMin_le := M.cMin_le
    relevanceProb_nonneg := M.relevanceProb_nonneg, relevanceProb_le_one := M.relevanceProb_le_one
    tokenPrice_pos := M.tokenPrice_pos, bddAbove_itemValue := M.bddAbove_itemValue
    intrinsicCompliance_pos := M.relWeight_pos, attentionLoad_pos := M.relWeight_pos
    dilutionCurve_pos := fun x hx ↦ one_div_pos.mpr (by linarith)
    dilutionCurve_le_one := fun x hx ↦ div_le_one_of_le₀ (by linarith) (by linarith)
    dilutionCurve_antitone := fun x hx y _ hxy ↦
      one_div_le_one_div_of_le (by have : 0 ≤ x := hx; linarith) (by linarith)
    dilutionCurve_zero := by norm_num
    singleton_compliance_lt_one := fun i ↦ by
      have huPos := M.relWeight_pos i; rw [mul_one_div, div_lt_one (by linarith)]; linarith }

/-- Projection simp lemma for `toSharedDilutionModel.intrinsicCompliance`. -/
@[simp] theorem toSharedDilutionModel_intrinsicCompliance (M : MNLModel) :
    M.toSharedDilutionModel.intrinsicCompliance = M.relWeight := rfl

/-- Projection simp lemma for `toSharedDilutionModel.attentionLoad`. -/
@[simp] theorem toSharedDilutionModel_attentionLoad (M : MNLModel) :
    M.toSharedDilutionModel.attentionLoad = M.relWeight := rfl

/-- Projection simp lemma for `toSharedDilutionModel.dilutionCurve`. -/
@[simp] theorem toSharedDilutionModel_dilutionCurve (M : MNLModel) (x : ℝ) :
    M.toSharedDilutionModel.dilutionCurve x = 1 / (1 + x) := rfl

/-- Under `MNLModel`, file attention load equals total relative weight $U(S)$. -/
@[simp] theorem toSharedDilutionModel_fileLoad (M : MNLModel) (S : Finset ℕ) :
    M.toSharedDilutionModel.fileLoad S = M.totalRelWeight S := rfl

/-- Under `MNLModel`, total intrinsic compliance equals total relative weight $U(S)$. -/
@[simp] theorem toSharedDilutionModel_totalIntrinsic (M : MNLModel) (S : Finset ℕ) :
    M.toSharedDilutionModel.totalIntrinsic S = M.totalRelWeight S := rfl

/-- Under `MNLModel`, compliance for $i \in S$ satisfies
$q_i(S) = v_i / (v_0 + V(S)) = u_i / D(S)$. -/
theorem compliance_eq (M : MNLModel) {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) :
    M.toSharedDilutionModel.compliance S i = M.itemWeight i / (M.defaultWeight + M.totalWeight S) ∧
      M.itemWeight i / (M.defaultWeight + M.totalWeight S) = M.relWeight i / M.denom S := by
  rw [M.toSharedDilutionModel.compliance_of_mem hi]
  simp only [toSharedDilutionModel_intrinsicCompliance, toSharedDilutionModel_dilutionCurve,
    toSharedDilutionModel_fileLoad, denom_def, relWeight_def, totalRelWeight_eq_div]
  have hv0Ne : M.defaultWeight ≠ 0 := M.defaultWeight_pos.ne'
  have hSumNe : M.defaultWeight + M.totalWeight S ≠ 0 :=
    (add_pos_of_pos_of_nonneg M.defaultWeight_pos (M.totalWeight_nonneg S)).ne'
  have hDenNe : 1 + M.totalWeight S / M.defaultWeight ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (M.totalWeight_nonneg S) M.defaultWeight_pos.le)).ne'
  constructor <;> field_simp

/-- Under `MNLModel`, total compliance satisfies
$Q(S) = U(S) / D(S) = 1 - 1 / D(S) < 1$. -/
theorem totalCompliance_eq (M : MNLModel) (S : Finset ℕ) :
    M.toSharedDilutionModel.toAssortmentModel.totalCompliance S = M.totalRelWeight S / M.denom S ∧
      M.totalRelWeight S / M.denom S = 1 - 1 / M.denom S ∧
      M.toSharedDilutionModel.toAssortmentModel.totalCompliance S < 1 := by
  have hQ : M.toSharedDilutionModel.toAssortmentModel.totalCompliance S =
      M.totalRelWeight S / M.denom S := by
    rw [M.toSharedDilutionModel.totalCompliance_eq S, toSharedDilutionModel_totalIntrinsic,
      toSharedDilutionModel_dilutionCurve, toSharedDilutionModel_fileLoad, ← denom_def]; ring
  have hDenPos := M.denom_pos S; have hDenNe : M.denom S ≠ 0 := hDenPos.ne'
  have hSub : M.totalRelWeight S / M.denom S = 1 - 1 / M.denom S := by
    rw [denom_def] at hDenNe ⊢; field_simp; ring
  exact ⟨hQ, hSub, by rw [hQ, hSub]; linarith [one_div_pos.mpr hDenPos]⟩

/-- In `MNLModel`, the ratio $\theta_i / a_i$ is bounded above by $1$. -/
theorem bddAbove_chi_ratio (M : MNLModel) : BddAbove (Set.range fun i ↦
    M.toSharedDilutionModel.intrinsicCompliance i / M.toSharedDilutionModel.attentionLoad i) :=
  ⟨1, by rintro _ ⟨i, rfl⟩; simp [(M.relWeight_pos i).ne']⟩

/-- In `MNLModel`, the maximum intrinsic-compliance-to-load ratio is $\chi = 1$. -/
theorem chi_eq_one (M : MNLModel) : M.toSharedDilutionModel.chi = 1 := by
  rw [SharedDilutionModel.chi_def]
  simp [(M.relWeight_pos _).ne']

/-- In `MNLModel`, the peak load-weighted dilution image $\{x g(x) : x \ge 0\}$ is bounded above
by $1$. -/
theorem bddAbove_GBar_image (M : MNLModel) :
    BddAbove ((fun x ↦ x * M.toSharedDilutionModel.dilutionCurve x) '' Set.Ici 0) :=
  ⟨1, fun _ ⟨x, (hx : 0 ≤ x), hEq⟩ ↦ hEq ▸ by
    simp only [toSharedDilutionModel_dilutionCurve, mul_one_div]
    exact div_le_one_of_le₀ (by linarith) (by linarith)⟩

/-- In `MNLModel`, the peak load-weighted dilution factor is $\bar G = 1$. -/
theorem GBar_eq_one (M : MNLModel) : M.toSharedDilutionModel.GBar = 1 := by
  rw [SharedDilutionModel.GBar_def]
  refine le_antisymm (csSup_le ⟨0, ⟨0, le_rfl, by simp⟩⟩ fun _ ⟨x, (hx : 0 ≤ x), hEq⟩ ↦ hEq ▸ by
    simp only [toSharedDilutionModel_dilutionCurve, mul_one_div]
    exact div_le_one_of_le₀ (by linarith) (by linarith)) ?_
  by_contra hLt
  set G : ℝ := sSup ((fun x ↦ x * M.toSharedDilutionModel.dilutionCurve x) '' Set.Ici 0)
  have h1 : 0 < 1 - G := sub_pos.mpr (lt_of_not_ge hLt)
  have hxLe := le_csSup M.bddAbove_GBar_image ⟨1 / (1 - G), (one_div_pos.mpr h1).le, rfl⟩
  have hDiff : 0 < (1 / (1 - G)) * M.toSharedDilutionModel.dilutionCurve (1 / (1 - G)) - G := by
    simp only [toSharedDilutionModel_dilutionCurve]
    have h1Ne : 1 - G ≠ 0 := h1.ne'; have h2Pos : 0 < 2 - G := by linarith
    have h2Ne : 2 - G ≠ 0 := h2Pos.ne'
    rw [show (1 / (1 - G)) * (1 / (1 + 1 / (1 - G))) - G = (1 - G) ^ 2 / (2 - G) by
      field_simp; ring]; positivity
  linarith

/-- Every `MNLModel` satisfies uniform attention capacity with $\bar Q = 1$. -/
theorem hasAttentionCapacity_one (M : MNLModel) :
    HasAttentionCapacity M.toSharedDilutionModel.toAssortmentModel.compliance 1 := by
  simpa [M.chi_eq_one, M.GBar_eq_one] using
    M.toSharedDilutionModel.hasAttentionCapacity M.bddAbove_chi_ratio M.bddAbove_GBar_image

private theorem mnl_sub_ne_zero (M : MNLModel) (S : Finset ℕ) (x : ℝ)
    (hx : x ≤ M.totalRelWeight S) : 1 + (M.totalRelWeight S - x) ≠ 0 := by linarith

/-- Under `MNLModel`, the single-deletion defect for $i \in S$ is identically $e_i(S) = 1$. -/
theorem singleDeletionDefect_eq (M : MNLModel) {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) :
    M.toSharedDilutionModel.singleDeletionDefect S i = 1 := by
  rw [SharedDilutionModel.singleDeletionDefect_def, toSharedDilutionModel_intrinsicCompliance,
    toSharedDilutionModel_dilutionCurve, toSharedDilutionModel_dilutionCurve,
    toSharedDilutionModel_fileLoad, toSharedDilutionModel_fileLoad,
    totalRelWeight_def, totalRelWeight_def, Finset.sum_erase_eq_sub hi]
  have huNe : M.relWeight i ≠ 0 := (M.relWeight_pos i).ne'
  have hDNe : 1 + ∑ j ∈ S, M.relWeight j ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun j (_ : j ∈ S) ↦ (M.relWeight_pos j).le)).ne'
  have hDEraseNe : 1 + (∑ j ∈ S, M.relWeight j - M.relWeight i) ≠ 0 := by
    have := Finset.sum_nonneg fun j (_ : j ∈ S.erase i) ↦ (M.relWeight_pos j).le
    rw [Finset.sum_erase_eq_sub hi] at this; linarith
  field_simp; ring

/-- Under `MNLModel`, the total deletion defect equals $E(S) = U(S)$. -/
theorem totalDeletionDefect_eq (M : MNLModel) (S : Finset ℕ) :
    M.toSharedDilutionModel.totalDeletionDefect S = M.totalRelWeight S := by
  rw [SharedDilutionModel.totalDeletionDefect_def, totalRelWeight_def]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [M.singleDeletionDefect_eq hi]

/-- Under `MNLModel`, $g(A(S)) E(S) = Q(S) < 1$ for every file $S$. -/
theorem dilutionCurve_mul_totalDeletionDefect_eq (M : MNLModel) (S : Finset ℕ) :
    M.toSharedDilutionModel.dilutionCurve (M.toSharedDilutionModel.fileLoad S) *
        M.toSharedDilutionModel.totalDeletionDefect S =
      M.toSharedDilutionModel.toAssortmentModel.totalCompliance S ∧
      M.toSharedDilutionModel.dilutionCurve (M.toSharedDilutionModel.fileLoad S) *
        M.toSharedDilutionModel.totalDeletionDefect S < 1 := by
  have hEq : M.toSharedDilutionModel.dilutionCurve (M.toSharedDilutionModel.fileLoad S) *
      M.toSharedDilutionModel.totalDeletionDefect S =
      M.toSharedDilutionModel.toAssortmentModel.totalCompliance S := by
    rw [toSharedDilutionModel_dilutionCurve, toSharedDilutionModel_fileLoad,
      M.totalDeletionDefect_eq S, (M.totalCompliance_eq S).1, denom_def]; ring
  exact ⟨hEq, hEq ▸ (M.totalCompliance_eq S).2.2⟩

/-- For any nonempty file $S$, $D(S) - u_{\max} \ge 1 > 0$. -/
theorem denom_sub_maxFileLoad_pos (M : MNLModel) (S : Finset ℕ) (hS : S.Nonempty) :
    0 < M.denom S - M.toSharedDilutionModel.maxFileLoad S hS := by
  have := M.toSharedDilutionModel.fileLoad_sub_maxFileLoad_nonneg S hS
  rw [toSharedDilutionModel_fileLoad] at this; rw [denom_def]; linarith

/-- Under `MNLModel`, $R_0(S) - R_0(S \setminus \{i\}) = \frac{u_i (w_i - R_0(S))}{D(S) - u_i}$. -/
theorem grossValue_sub_grossValue_erase_eq (M : MNLModel) {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) :
    M.toSharedDilutionModel.toAssortmentModel.grossValue S -
        M.toSharedDilutionModel.toAssortmentModel.grossValue (S.erase i) =
      (M.relWeight i *
        (M.toSharedDilutionModel.toAssortmentModel.itemValue i -
          M.toSharedDilutionModel.toAssortmentModel.grossValue S)) /
        (M.denom S - M.relWeight i) := by
  rw [M.toSharedDilutionModel.grossValue_sub_grossValue_erase hi,
    toSharedDilutionModel_intrinsicCompliance, toSharedDilutionModel_dilutionCurve,
    toSharedDilutionModel_fileLoad, totalRelWeight_def, Finset.sum_erase_eq_sub hi,
    M.singleDeletionDefect_eq hi, denom_def, totalRelWeight_def]
  have hDenEraseNe : 1 + (∑ j ∈ S, M.relWeight j - M.relWeight i) ≠ 0 := by
    have := Finset.sum_nonneg fun j (_ : j ∈ S.erase i) ↦ (M.relWeight_pos j).le
    rw [Finset.sum_erase_eq_sub hi] at this; linarith
  have hDenSubNe : (1 + ∑ j ∈ S, M.relWeight j) - M.relWeight i ≠ 0 :=
    fun h ↦ hDenEraseNe (by linarith)
  field_simp; ring

/-- Under `MNLModel`, $X_g(S) = \frac{U(S)}{D(S) (D(S) - u_{\max})}$ for nonempty $S$. -/
theorem sharpCapacityTerm_eq (M : MNLModel) (S : Finset ℕ) (hS : S.Nonempty) :
    M.toSharedDilutionModel.sharpCapacityTerm S hS =
      M.totalRelWeight S /
        (M.denom S * (M.denom S - M.toSharedDilutionModel.maxFileLoad S hS)) := by
  rw [SharedDilutionModel.sharpCapacityTerm_def, (M.dilutionCurve_mul_totalDeletionDefect_eq S).1,
    (M.totalCompliance_eq S).1, (M.totalCompliance_eq S).2.1, toSharedDilutionModel_totalIntrinsic,
    toSharedDilutionModel_dilutionCurve, toSharedDilutionModel_fileLoad, denom_def]
  have hDenNe : 1 + M.totalRelWeight S ≠ 0 := (M.denom_pos S).ne'
  have hSubNe := M.mnl_sub_ne_zero S (M.toSharedDilutionModel.maxFileLoad S hS)
    (sub_nonneg.mp (M.toSharedDilutionModel.fileLoad_sub_maxFileLoad_nonneg S hS))
  have hParNe : (1 + M.totalRelWeight S) - M.toSharedDilutionModel.maxFileLoad S hS ≠ 0 :=
    fun h ↦ hSubNe (by linarith)
  field_simp; ring

/-- Under `MNLModel`, deletion stability at $\mu > 0$ implies $w_i > R_0(S)$ for all $i \in S$. -/
theorem grossValue_lt_itemValue_of_isDeletionStableAt (M : MNLModel) {μ : ℝ} (hMu : 0 < μ)
    {S : Finset ℕ} (hStab : M.toSharedDilutionModel.toAssortmentModel.IsDeletionStableAt μ S)
    {i : ℕ} (hi : i ∈ S) :
    M.toSharedDilutionModel.toAssortmentModel.grossValue S <
      M.toSharedDilutionModel.toAssortmentModel.itemValue i := by
  simpa [M.singleDeletionDefect_eq hi] using
    M.toSharedDilutionModel.grossValue_mul_singleDeletionDefect_lt_itemValue hMu hStab hi

/-- Under `MNLModel`, deletion stability at $\mu > 0$ implies $R_0(S) > 0$. -/
theorem grossValue_pos_of_isDeletionStableAt (M : MNLModel) {μ : ℝ} (hMu : 0 < μ)
    {S : Finset ℕ} (hStab : M.toSharedDilutionModel.toAssortmentModel.IsDeletionStableAt μ S) :
    0 < M.toSharedDilutionModel.toAssortmentModel.grossValue S :=
  M.toSharedDilutionModel.grossValue_pos_of_isDeletionStableAt hMu hStab
    (M.dilutionCurve_mul_totalDeletionDefect_eq S).2

/-- Under `MNLModel`, deletion stability at $\mu > 0$ implies $w_i > 0$ for all $i \in S$. -/
theorem itemValue_pos_of_isDeletionStableAt (M : MNLModel) {μ : ℝ} (hMu : 0 < μ)
    {S : Finset ℕ} (hStab : M.toSharedDilutionModel.toAssortmentModel.IsDeletionStableAt μ S) :
    ∀ i ∈ S, 0 < M.toSharedDilutionModel.toAssortmentModel.itemValue i :=
  M.toSharedDilutionModel.itemValue_pos_of_isDeletionStableAt hMu hStab
    (M.dilutionCurve_mul_totalDeletionDefect_eq S).2

/-- Under `MNLModel`, deletion stability at $\mu > 0$ implies
$\mu C(S) \le \frac{R_0(S)}{D(S) - u_{\max}}$. -/
theorem mul_fileCost_le_of_isDeletionStableAt (M : MNLModel) {μ : ℝ} (hMu : 0 < μ)
    {S : Finset ℕ} (hStab : M.toSharedDilutionModel.toAssortmentModel.IsDeletionStableAt μ S) :
    μ * M.toSharedDilutionModel.fileCost S ≤
      M.toSharedDilutionModel.toAssortmentModel.grossValue S /
        (M.denom S - M.toSharedDilutionModel.maxFileLoad S hStab.nonempty) := by
  have hBound := M.toSharedDilutionModel.mul_fileCost_le_sharp_ratio
    hMu hStab (M.grossValue_pos_of_isDeletionStableAt hMu hStab)
  rw [(M.dilutionCurve_mul_totalDeletionDefect_eq S).1, (M.totalCompliance_eq S).1,
    (M.totalCompliance_eq S).2.1, toSharedDilutionModel_dilutionCurve,
    toSharedDilutionModel_dilutionCurve, toSharedDilutionModel_fileLoad] at hBound
  rw [denom_def] at hBound ⊢
  have hDenNe : 1 + M.totalRelWeight S ≠ 0 := (M.denom_pos S).ne'
  have hSubNe := M.mnl_sub_ne_zero S (M.toSharedDilutionModel.maxFileLoad S hStab.nonempty)
    (sub_nonneg.mp (M.toSharedDilutionModel.fileLoad_sub_maxFileLoad_nonneg S hStab.nonempty))
  have hParNe :
      (1 + M.totalRelWeight S) - M.toSharedDilutionModel.maxFileLoad S hStab.nonempty ≠ 0 :=
    fun h ↦ hSubNe (by linarith)
  rwa [show M.toSharedDilutionModel.toAssortmentModel.grossValue S *
      ((1 / (1 + (M.totalRelWeight S - M.toSharedDilutionModel.maxFileLoad S hStab.nonempty))) /
        (1 / (1 + M.totalRelWeight S))) * (1 - (1 - 1 / (1 + M.totalRelWeight S))) =
      M.toSharedDilutionModel.toAssortmentModel.grossValue S /
        (1 + M.totalRelWeight S - M.toSharedDilutionModel.maxFileLoad S hStab.nonempty) by
    field_simp; ring] at hBound

end MNLModel

/-- Concrete non-degenerate multinomial logit instance with $v_0 = 2$, $v_i = 1$, $c_i = 1$,
$p_i = 1/2$, alternating conditional gains, and $\kappa = 1/8$. -/
noncomputable def benchmarkMNLModel : MNLModel :=
  { tokenCost := fun _ ↦ 1, cMin := 1, relevanceProb := fun _ ↦ 1 / 2
    conditionalGain := fun i ↦ if i % 2 = 0 then 2 else -1, tokenPrice := 1 / 8
    itemWeight := fun _ ↦ 1, defaultWeight := 2, cMin_pos := by norm_num
    cMin_le := fun _ ↦ le_rfl, relevanceProb_nonneg := fun _ ↦ by norm_num
    relevanceProb_le_one := fun _ ↦ by norm_num, tokenPrice_pos := by norm_num
    bddAbove_itemValue := ⟨1, by rintro _ ⟨i, rfl⟩; dsimp; split_ifs <;> norm_num⟩
    itemWeight_pos := fun _ ↦ by norm_num, defaultWeight_pos := by norm_num }

/-- The benchmark multinomial logit instance satisfies uniform attention capacity with
$\bar Q = 1$. -/
theorem benchmarkMNLModel_hasAttentionCapacity :
    HasAttentionCapacity benchmarkMNLModel.toSharedDilutionModel.toAssortmentModel.compliance 1 :=
  benchmarkMNLModel.hasAttentionCapacity_one

end Papers.arxiv_2610_11007
