module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sunay Joshi, Tao Wang, Hamed Hassani, and Edgar Dobriban, "Risk-Controlled Post-Processing of
Decision Policies", arXiv:2605.06479 (v1), https://arxiv.org/abs/2605.06479. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2605_06479.RankDefs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rank Stability, Perturbation Bounds, and Low-Sum Block Lemmas

Order-statistic rank bridges, leave-one-out stability inequality (`prop:stab-K`), centered
partial-sum perturbation bound (`lem:T-perturb`), one-step crossing bounds
(`lem:endpoint-crossing`), and low-sum block lemma (`lem:block-3`) for Sunay Joshi, Tao Wang,
Hamed Hassani, and Edgar Dobriban, *"Risk-Controlled Post-Processing of Decision Policies"*
(`arXiv:2605.06479v1`, Section 4.1, Appendix C.2, and Appendix D.2–D.5), under standard Lean
axioms.

## Main declarations

- Rank bridges: `ofReal_lt_extOrderStat_iff_obsRank_lt`,
  `ofReal_lt_selectThreshold_iff_obsRank_lt_augRank`,
  `ofReal_lt_selectThreshold_loo_iff_obsRank_lt_looRank`, `bumpedEmpRisk_extOrderStat_sub_eq`,
  `bumpedEmpRisk_loo_extOrderStat_sub_eq`, `one_le_augRank_of_augPartialSum_zero_le`,
  `a_le_looRank_of_looPartialSum_zero_le`, `augPartialSum_augRank_le_zero`,
  `zero_lt_augPartialSum_augRank_succ`, `looPartialSum_looRank_le_zero`,
  `zero_lt_looPartialSum_looNextRank`.
- Results: `prop_stab_K`, `prop_stab_K_ae`, `prop_stab_K_ae_of_iIndepFun`, `lem_T_perturb`,
  `lem_endpoint_crossing`, `lem_block_3`.
-/

@[expose] public section

namespace Papers.arxiv_2605_06479

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Filter Function
open scoped ENNReal NNReal Topology

section GridAndRankBridges

variable {𝒳 𝒴 𝒜 : Type*}

/-- Strict comparison against `extOrderStat` reduces to rank comparison for injective `[0, 1]`
scores. -/
theorem ofReal_lt_extOrderStat_iff_obsRank_lt {N : ℕ} [NeZero N] {s : Fin N → ℝ}
    (hs : Function.Injective s) (hs0 : ∀ k, 0 ≤ s k) (hs1 : ∀ k, s k ≤ 1)
    (i : Fin N) (j : ℕ) : ExtThreshold.ofReal (s i) < extOrderStat s j ↔ obsRank s i < j := by
  rw [extOrderStat_def]; split_ifs with hj0 hjN
  · subst hj0; simp
  · rw [ExtThreshold.ofReal_lt_ofReal_iff (hs0 i) (hs1 i) (hs0 _) (hs1 _),
      lt_iff_obsRank_lt s hs, obsRank_rankObs s (Nat.pos_of_ne_zero hj0) hjN]
  · simp [lt_of_le_of_lt (obsRank_le s i) (Nat.lt_of_not_le hjN)]

/-- Strict monotonicity of `extOrderStat s` on `{0, ..., N + 1}` for injective scores in `(0, 1]`.
-/
theorem extOrderStat_lt_extOrderStat_iff {N : ℕ} [NeZero N] {s : Fin N → ℝ}
    (hs : Function.Injective s) (hspos : ∀ k, 0 < s k) (hs1 : ∀ k, s k ≤ 1)
    {j₁ j₂ : ℕ} (hj₁ : j₁ ≤ N + 1) (hj₂ : j₂ ≤ N + 1) :
    extOrderStat s j₁ < extOrderStat s j₂ ↔ j₁ < j₂ := by
  have hmono : ∀ a b, a ≤ N + 1 → b ≤ N + 1 → a < b → extOrderStat s a < extOrderStat s b := by
    intro a b ha hb hab; rw [extOrderStat_def, extOrderStat_def]
    by_cases ha0 : a = 0
    · simp only [ha0, ↓reduceIte]; by_cases hbN : b ≤ N
      · simp only [show b ≠ 0 by omega, hbN, ↓reduceIte, ExtThreshold.zero_def]
        rw [ExtThreshold.ofReal_lt_ofReal_iff le_rfl zero_le_one (hspos _).le (hs1 _)]
        exact hspos _
      · simp only [show b ≠ 0 by omega, hbN, ↓reduceIte]; exact ExtThreshold.ofReal_lt_top 0
    · have haN : a ≤ N := by omega
      simp only [ha0, haN, ↓reduceIte]; by_cases hbN : b ≤ N
      · simp only [show b ≠ 0 by omega, hbN, ↓reduceIte]
        rw [ExtThreshold.ofReal_lt_ofReal_iff (hspos _).le (hs1 _) (hspos _).le (hs1 _),
          lt_iff_obsRank_lt s hs, obsRank_rankObs s (Nat.pos_of_ne_zero ha0) haN,
          obsRank_rankObs s (by omega) hbN]; exact hab
      · simp only [show b ≠ 0 by omega, hbN, ↓reduceIte]; exact ExtThreshold.ofReal_lt_top _
  refine ⟨fun hlt ↦ ?_, hmono j₁ j₂ hj₁ hj₂⟩
  rcases lt_trichotomy j₁ j₂ with h | rfl | h
  · exact h
  · exact absurd hlt (lt_irrefl _)
  · exact absurd (lt_trans hlt (hmono j₂ j₁ hj₂ hj₁ h)) (lt_irrefl _)

/-- Non-strict order equivalence of `extOrderStat s` on `{0, ..., N + 1}`. -/
theorem extOrderStat_le_extOrderStat_iff {N : ℕ} [NeZero N] {s : Fin N → ℝ}
    (hs : Function.Injective s) (hspos : ∀ k, 0 < s k) (hs1 : ∀ k, s k ≤ 1)
    {j₁ j₂ : ℕ} (hj₁ : j₁ ≤ N + 1) (hj₂ : j₂ ≤ N + 1) :
    extOrderStat s j₁ ≤ extOrderStat s j₂ ↔ j₁ ≤ j₂ := by
  rw [← not_lt, extOrderStat_lt_extOrderStat_iff hs hspos hs1 hj₂ hj₁, not_lt]

/-- Any grid rank lies in `{0, ..., N + 1}`. -/
@[simp] theorem gridRank_le_add_one {N : ℕ} (s : Fin N → ℝ) (τ : ExtThreshold) :
    gridRank s τ ≤ N + 1 := by
  rw [gridRank_def]; split_ifs
  exacts [le_rfl, (obsRank_le s _).trans (Nat.le_succ N), Nat.zero_le _]

/-- `gridRank s` is a left inverse to `extOrderStat s` on `{0, ..., N + 1}`. -/
theorem gridRank_extOrderStat {N : ℕ} [NeZero N] {s : Fin N → ℝ}
    (hs : Function.Injective s) (hspos : ∀ k, 0 < s k) (hs1 : ∀ k, s k ≤ 1)
    {j : ℕ} (hj : j ≤ N + 1) : gridRank s (extOrderStat s j) = j := by
  rw [extOrderStat_def]; split_ifs with hj0 hjN
  · subst hj0; exact gridRank_zero s hspos hs1
  · rw [gridRank_ofReal s hs (fun k ↦ (hspos k).le) hs1]
    exact obsRank_rankObs s (Nat.pos_of_ne_zero hj0) hjN
  · rw [show j = N + 1 by omega]; exact gridRank_top s

/-- `extOrderStat` recovers any threshold in `thresholdGrid ΔHat X`. -/
theorem extOrderStat_gridRank_of_mem_thresholdGrid (ΔHat : 𝒳 → ℝ) {n : ℕ} (X : Fin (n + 1) → 𝒳)
    (hs : Function.Injective (fun k ↦ ΔHat (X k))) (hspos : ∀ k, 0 < ΔHat (X k))
    (hs1 : ∀ k, ΔHat (X k) ≤ 1) {τ : ExtThreshold} (hτ : τ ∈ thresholdGrid ΔHat X) :
    extOrderStat (fun k ↦ ΔHat (X k)) (gridRank (fun k ↦ ΔHat (X k)) τ) = τ := by
  let s : Fin (n + 1) → ℝ := fun k ↦ ΔHat (X k); rw [thresholdGrid_def] at hτ
  rcases Finset.mem_insert.mp hτ with rfl | hτ'
  · rw [gridRank_zero s hspos hs1, extOrderStat_zero]
  · rcases Finset.mem_insert.mp hτ' with rfl | hτ''
    · rw [gridRank_top s, extOrderStat_top]
    · rcases Finset.mem_image.mp hτ'' with ⟨k, _, rfl⟩
      rw [gridRank_ofReal s hs (fun m ↦ (hspos m).le) hs1 k, extOrderStat_obsRank]

/-- Every extended order statistic belongs to `thresholdGrid ΔHat X`. -/
theorem extOrderStat_mem_thresholdGrid (ΔHat : 𝒳 → ℝ) {n : ℕ} (X : Fin (n + 1) → 𝒳) (j : ℕ) :
    extOrderStat (fun k ↦ ΔHat (X k)) j ∈ thresholdGrid ΔHat X := by
  rw [extOrderStat_def]; split_ifs
  exacts [zero_mem_thresholdGrid ΔHat X, ofReal_mem_thresholdGrid ΔHat X _,
    top_mem_thresholdGrid ΔHat X]

/-- The leave-one-out threshold grid is contained in the augmented threshold grid. -/
theorem thresholdGrid_loo_subset (ΔHat : 𝒳 → ℝ) {n : ℕ} (X : Fin (n + 1) → 𝒳)
    (i : Fin (n + 1)) : thresholdGrid ΔHat (X ∘ i.succAbove) ⊆ thresholdGrid ΔHat X := by
  intro τ hτ; rw [thresholdGrid_def] at hτ
  rcases Finset.mem_insert.mp hτ with rfl | hτ'
  · exact zero_mem_thresholdGrid ΔHat X
  · rcases Finset.mem_insert.mp hτ' with rfl | hτ''
    · exact top_mem_thresholdGrid ΔHat X
    · rcases Finset.mem_image.mp hτ'' with ⟨k, _, rfl⟩
      exact ofReal_mem_thresholdGrid ΔHat X (i.succAbove k)

/-- Every leave-one-out index `j ∈ looIndexSet s i` maps into the leave-one-out grid. -/
theorem extOrderStat_mem_thresholdGrid_loo (ΔHat : 𝒳 → ℝ) {n : ℕ} (X : Fin (n + 1) → 𝒳)
    (i : Fin (n + 1)) {j : ℕ} (hj : j ∈ looIndexSet (fun k ↦ ΔHat (X k)) i) :
    extOrderStat (fun k ↦ ΔHat (X k)) j ∈ thresholdGrid ΔHat (X ∘ i.succAbove) := by
  let s : Fin (n + 1) → ℝ := fun k ↦ ΔHat (X k)
  rw [mem_looIndexSet_iff] at hj; rw [extOrderStat_def]; split_ifs with hj0 hjN
  · exact zero_mem_thresholdGrid ΔHat _
  · have hne : rankObs s j ≠ i := fun heq ↦
      hj.2 (by simpa [heq] using (obsRank_rankObs s (Nat.pos_of_ne_zero hj0) hjN).symm)
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
    rw [← hk]; exact ofReal_mem_thresholdGrid ΔHat (X ∘ i.succAbove) k
  · exact top_mem_thresholdGrid ΔHat _

/-- Every threshold in the leave-one-out grid has `gridRank` in `looIndexSet`. -/
theorem gridRank_mem_looIndexSet_of_mem_thresholdGrid_loo
    (ΔHat : 𝒳 → ℝ) {n : ℕ} (X : Fin (n + 1) → 𝒳) (i : Fin (n + 1))
    (hs : Function.Injective (fun k ↦ ΔHat (X k))) (hspos : ∀ k, 0 < ΔHat (X k))
    (hs1 : ∀ k, ΔHat (X k) ≤ 1) {τ : ExtThreshold} (hτ : τ ∈ thresholdGrid ΔHat (X ∘ i.succAbove)) :
    gridRank (fun k ↦ ΔHat (X k)) τ ∈ looIndexSet (fun k ↦ ΔHat (X k)) i := by
  let s : Fin (n + 1) → ℝ := fun k ↦ ΔHat (X k)
  rw [mem_looIndexSet_iff]; refine ⟨gridRank_le_add_one s τ, ?_⟩
  rw [thresholdGrid_def] at hτ; rcases Finset.mem_insert.mp hτ with rfl | hτ'
  · rw [gridRank_zero s hspos hs1]; exact (Nat.ne_of_gt (one_le_obsRank s i)).symm
  · rcases Finset.mem_insert.mp hτ' with rfl | hτ''
    · rw [gridRank_top s]; exact Nat.ne_of_gt (Nat.lt_succ_of_le (obsRank_le s i))
    · rcases Finset.mem_image.mp hτ'' with ⟨k, _, rfl⟩; dsimp only [Function.comp_apply]
      change gridRank s (ExtThreshold.ofReal (s (i.succAbove k))) ≠ obsRank s i
      rw [gridRank_ofReal s hs (fun m ↦ (hspos m).le) hs1 (i.succAbove k)]
      exact (obsRank_injective s).ne (Fin.succAbove_ne i k)

/-- `n + 2` always belongs to `looIndexSet`. -/
theorem add_two_mem_looIndexSet {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    n + 2 ∈ looIndexSet s i :=
  (mem_looIndexSet_iff s i _).mpr ⟨le_rfl, Nat.ne_of_gt (Nat.lt_succ_of_le (obsRank_le s i))⟩

/-- `0` always belongs to `looIndexSet`. -/
theorem zero_mem_looIndexSet {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    0 ∈ looIndexSet s i :=
  (mem_looIndexSet_iff s i _).mpr ⟨Nat.zero_le _, (Nat.ne_of_gt (one_le_obsRank s i)).symm⟩

section WithParams

variable (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)

/-- The augmented rank never exceeds `N + 1`. -/
@[simp] theorem augRank_le_add_one {N : ℕ} (X : Fin N → 𝒳) (Y : Fin N → 𝒴) (ε : ℝ) :
    augRank π₀ πHat ΔHat ℓ c X Y ε ≤ N + 1 := gridRank_le_add_one _ _

/-- `extOrderStat s (augRank ...)` equals `selectThreshold ...`. -/
theorem extOrderStat_augRank {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (ε : ℝ)
    (hs : Function.Injective (fun k ↦ ΔHat (X k))) (hspos : ∀ k, 0 < ΔHat (X k))
    (hs1 : ∀ k, ΔHat (X k) ≤ 1) :
    extOrderStat (fun k ↦ ΔHat (X k)) (augRank π₀ πHat ΔHat ℓ c X Y ε) =
      selectThreshold π₀ πHat ΔHat ℓ c X Y ε :=
  extOrderStat_gridRank_of_mem_thresholdGrid ΔHat X hs hspos hs1
    (selectThreshold_mem_thresholdGrid π₀ πHat ΔHat ℓ c X Y ε)

/-- `extOrderStat s (looRank ... i)` equals the leave-one-out selected threshold. -/
theorem extOrderStat_looRank {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴)
    (ε : ℝ) (i : Fin (n + 1)) (hs : Function.Injective (fun k ↦ ΔHat (X k)))
    (hspos : ∀ k, 0 < ΔHat (X k)) (hs1 : ∀ k, ΔHat (X k) ≤ 1) :
    extOrderStat (fun k ↦ ΔHat (X k)) (looRank π₀ πHat ΔHat ℓ c X Y ε i) =
      selectThreshold π₀ πHat ΔHat ℓ c (X ∘ i.succAbove) (Y ∘ i.succAbove) ε :=
  extOrderStat_gridRank_of_mem_thresholdGrid ΔHat X hs hspos hs1
    (thresholdGrid_loo_subset ΔHat X i
      (selectThreshold_mem_thresholdGrid π₀ πHat ΔHat ℓ c (X ∘ i.succAbove) (Y ∘ i.succAbove) ε))

/-- Strict comparison against `selectThreshold` matches strict rank comparison against `augRank`.
-/
theorem ofReal_lt_selectThreshold_iff_obsRank_lt_augRank {n : ℕ}
    (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (ε : ℝ)
    (hs : Function.Injective (fun k ↦ ΔHat (X k))) (hspos : ∀ k, 0 < ΔHat (X k))
    (hs1 : ∀ k, ΔHat (X k) ≤ 1) (k : Fin (n + 1)) :
    ExtThreshold.ofReal (ΔHat (X k)) < selectThreshold π₀ πHat ΔHat ℓ c X Y ε ↔
      obsRank (fun m ↦ ΔHat (X m)) k < augRank π₀ πHat ΔHat ℓ c X Y ε := by
  rw [← extOrderStat_augRank π₀ πHat ΔHat ℓ c X Y ε hs hspos hs1]
  exact ofReal_lt_extOrderStat_iff_obsRank_lt hs (fun m ↦ (hspos m).le) hs1 k _

/-- Strict comparison against the leave-one-out threshold matches strict rank comparison against
`looRank`. -/
theorem ofReal_lt_selectThreshold_loo_iff_obsRank_lt_looRank {n : ℕ}
    (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (ε : ℝ) (i : Fin (n + 1))
    (hs : Function.Injective (fun k ↦ ΔHat (X k))) (hspos : ∀ k, 0 < ΔHat (X k))
    (hs1 : ∀ k, ΔHat (X k) ≤ 1) (k : Fin (n + 1)) :
    ExtThreshold.ofReal (ΔHat (X k)) <
        selectThreshold π₀ πHat ΔHat ℓ c (X ∘ i.succAbove) (Y ∘ i.succAbove) ε ↔
      obsRank (fun m ↦ ΔHat (X m)) k < looRank π₀ πHat ΔHat ℓ c X Y ε i := by
  rw [← extOrderStat_looRank π₀ πHat ΔHat ℓ c X Y ε i hs hspos hs1]
  exact ofReal_lt_extOrderStat_iff_obsRank_lt hs (fun m ↦ (hspos m).le) hs1 k _

/-- The leave-one-out rank belongs to `looIndexSet`. -/
theorem looRank_mem_looIndexSet {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴)
    (ε : ℝ) (i : Fin (n + 1)) (hs : Function.Injective (fun k ↦ ΔHat (X k)))
    (hspos : ∀ k, 0 < ΔHat (X k)) (hs1 : ∀ k, ΔHat (X k) ≤ 1) :
    looRank π₀ πHat ΔHat ℓ c X Y ε i ∈ looIndexSet (fun k ↦ ΔHat (X k)) i :=
  gridRank_mem_looIndexSet_of_mem_thresholdGrid_loo ΔHat X i hs hspos hs1
    (selectThreshold_mem_thresholdGrid π₀ πHat ΔHat ℓ c (X ∘ i.succAbove) (Y ∘ i.succAbove) ε)

/-- The leave-one-out rank never exceeds `n + 2`. -/
@[simp] theorem looRank_le_add_one {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴)
    (ε : ℝ) (i : Fin (n + 1)) : looRank π₀ πHat ΔHat ℓ c X Y ε i ≤ n + 2 :=
  gridRank_le_add_one _ _

/-- `looNextRank` always belongs to `looIndexSet`. -/
theorem looNextRank_mem_looIndexSet {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴)
    (ε : ℝ) (i : Fin (n + 1)) :
    looNextRank π₀ πHat ΔHat ℓ c X Y ε i ∈ looIndexSet (fun k ↦ ΔHat (X k)) i := by
  rw [looNextRank_def]; dsimp only; split_ifs with hne
  exacts [(Finset.mem_filter.mp (Finset.min'_mem _ hne)).1, add_two_mem_looIndexSet _ i]

/-- `looNextRank` never exceeds `n + 2`. -/
@[simp] theorem looNextRank_le_add_one {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴)
    (ε : ℝ) (i : Fin (n + 1)) : looNextRank π₀ πHat ΔHat ℓ c X Y ε i ≤ n + 2 :=
  ((mem_looIndexSet_iff _ i _).mp (looNextRank_mem_looIndexSet π₀ πHat ΔHat ℓ c X Y ε i)).1

/-- Whenever `looRank ... i < n + 2`, `looRank ... i < looNextRank ... i`. -/
theorem looRank_lt_looNextRank {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴)
    (ε : ℝ) (i : Fin (n + 1)) (hlt : looRank π₀ πHat ΔHat ℓ c X Y ε i < n + 2) :
    looRank π₀ πHat ΔHat ℓ c X Y ε i < looNextRank π₀ πHat ΔHat ℓ c X Y ε i := by
  let S := (looIndexSet (fun k ↦ ΔHat (X k)) i).filter
    (fun j ↦ looRank π₀ πHat ΔHat ℓ c X Y ε i < j)
  have hne : S.Nonempty := ⟨n + 2, Finset.mem_filter.mpr ⟨add_two_mem_looIndexSet _ i, hlt⟩⟩
  rw [looNextRank_def]; dsimp only; split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  · exact absurd hne h

/-- No element of `looIndexSet` lies strictly between `looRank` and `looNextRank`. -/
theorem looNextRank_le_of_lt {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴)
    (ε : ℝ) (i : Fin (n + 1)) {j : ℕ} (hj : j ∈ looIndexSet (fun k ↦ ΔHat (X k)) i)
    (hlt : looRank π₀ πHat ΔHat ℓ c X Y ε i < j) :
    looNextRank π₀ πHat ΔHat ℓ c X Y ε i ≤ j := by
  let S := (looIndexSet (fun k ↦ ΔHat (X k)) i).filter
    (fun t ↦ looRank π₀ πHat ΔHat ℓ c X Y ε i < t)
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨hj, hlt⟩
  rw [looNextRank_def]; dsimp only; split_ifs with h
  · exact Finset.min'_le _ j hjS
  · exact absurd ⟨j, hjS⟩ h

end WithParams

private theorem rankObs_succ_eq_scoreSortPerm {n : ℕ} (s : Fin (n + 1) → ℝ) (m : Fin (n + 1)) :
    rankObs s ((m : ℕ) + 1) = scoreSortPerm s m := by
  rw [rankObs_def]; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt m.isLt])

private theorem obsRank_scoreSortPerm {n : ℕ} (s : Fin (n + 1) → ℝ) (m : Fin (n + 1)) :
    obsRank s (scoreSortPerm s m) = (m : ℕ) + 1 := by rw [obsRank_def, Equiv.symm_apply_apply]

private theorem sum_fin_succ_eq_sum_Icc {n : ℕ} (f : ℕ → ℝ) :
    (∑ m : Fin (n + 1), f ((m : ℕ) + 1)) = ∑ t ∈ Finset.Icc 1 (n + 1), f t := by
  refine Finset.sum_bij (fun m _ ↦ (m : ℕ) + 1)
    (fun m _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, m.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h)) ?_ (fun _ _ ↦ rfl)
  intro t ht; rcases Finset.mem_Icc.mp ht with ⟨ht1, htn⟩
  exact ⟨⟨t - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩

private theorem sum_fin_succ_succAbove {M : Type*} [AddCommMonoid M]
    {n : ℕ} (i : Fin (n + 1)) (f : Fin (n + 1) → M) :
    (∑ k : Fin n, f (i.succAbove k)) + f i = ∑ m : Fin (n + 1), f m := by
  rw [add_comm, Fin.sum_univ_succAbove]

private theorem bumpedEmpRisk_sub_eq_of_iff
    (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) {τ : ExtThreshold} {j : ℕ}
    (hτ : ∀ k, ExtThreshold.ofReal (ΔHat (X k)) < τ ↔ obsRank (fun m ↦ ΔHat (X m)) k < j) :
    bumpedEmpRisk π₀ πHat ΔHat ℓ c X Y τ - ε =
      augPartialSum π₀ πHat ΔHat ℓ c ε X Y j / (n + 2 : ℝ) := by
  let V := scoreSortPerm (fun k ↦ ΔHat (X k))
  have hden : (n + 2 : ℝ) ≠ 0 := by positivity
  have hloss : (∑ k : Fin (n + 1), violationLoss π₀ πHat ΔHat ℓ c τ (X k) (Y k)) =
      (∑ m : Fin (n + 1), fallbackViolInd πHat ℓ c (X (V m)) (Y (V m))) +
        ∑ m : Fin (n + 1),
          if (m : ℕ) + 1 < j then driftVar π₀ πHat ℓ c (X (V m)) (Y (V m)) else 0 := by
    rw [← Equiv.sum_comp V, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [violationLoss_eq_fallback_add_drift]
    have hm := hτ (V m)
    simp_rw [hm, show obsRank (fun k ↦ ΔHat (X k)) (V m) = (m : ℕ) + 1 from
      obsRank_scoreSortPerm (fun k ↦ ΔHat (X k)) m]
  have haug : augPartialSum π₀ πHat ΔHat ℓ c ε X Y j =
      (∑ m : Fin (n + 1), fallbackViolInd πHat ℓ c (X (V m)) (Y (V m))) +
        (∑ m : Fin (n + 1),
          if (m : ℕ) + 1 < j then driftVar π₀ πHat ℓ c (X (V m)) (Y (V m)) else 0) +
        1 - (n + 2 : ℝ) * ε := by
    rw [augPartialSum_def]; dsimp only
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
  rw [bumpedEmpRisk_def, Nat.cast_add, Nat.cast_one,
    show (n : ℝ) + 1 + 1 = (n + 2 : ℝ) by ring, div_sub' hden, hloss, ← haug]

private theorem bumpedEmpRisk_loo_sub_eq_of_iff
    (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (i : Fin (n + 1))
    {τ : ExtThreshold} {j : ℕ}
    (hτ : ∀ k, ExtThreshold.ofReal (ΔHat (X k)) < τ ↔ obsRank (fun m ↦ ΔHat (X m)) k < j) :
    bumpedEmpRisk π₀ πHat ΔHat ℓ c (X ∘ i.succAbove) (Y ∘ i.succAbove) τ - ε =
      looPartialSum π₀ πHat ΔHat ℓ c ε X Y i j / (n + 1 : ℝ) := by
  let s : Fin (n + 1) → ℝ := fun k ↦ ΔHat (X k)
  have hden : (n + 1 : ℝ) ≠ 0 := by positivity
  have hsub := sum_fin_succ_succAbove i fun m ↦ violationLoss π₀ πHat ΔHat ℓ c τ (X m) (Y m)
  have hVi : violationLoss π₀ πHat ΔHat ℓ c τ (X i) (Y i) = fallbackViolInd πHat ℓ c (X i) (Y i) +
      if obsRank s i < j then driftVar π₀ πHat ℓ c (X i) (Y i) else 0 := by
    have hi : ExtThreshold.ofReal (ΔHat (X i)) < τ ↔ obsRank s i < j := hτ i
    rw [violationLoss_eq_fallback_add_drift]; simp_rw [hi]
  have haug := bumpedEmpRisk_sub_eq_of_iff π₀ πHat ΔHat ℓ c ε X Y hτ
  rw [bumpedEmpRisk_def, Nat.cast_add, Nat.cast_one,
    show (n : ℝ) + 1 + 1 = (n + 2 : ℝ) by ring] at haug
  have haug_num : augPartialSum π₀ πHat ΔHat ℓ c ε X Y j =
      (∑ m : Fin (n + 1), violationLoss π₀ πHat ΔHat ℓ c τ (X m) (Y m)) +
        1 - ε * (n + 2 : ℝ) := by
    have hmul := congrArg (· * (n + 2 : ℝ)) haug
    have h2 : (n + 2 : ℝ) ≠ 0 := by positivity
    field_simp at hmul; linarith
  have hloo_num : looPartialSum π₀ πHat ΔHat ℓ c ε X Y i j =
      (∑ k : Fin n, violationLoss π₀ πHat ΔHat ℓ c τ
        ((X ∘ i.succAbove) k) ((Y ∘ i.succAbove) k)) + 1 - (n + 1 : ℝ) * ε := by
    rw [looPartialSum_def]; dsimp only [Function.comp_apply]
    change augPartialSum π₀ πHat ΔHat ℓ c ε X Y j - (fallbackViolInd πHat ℓ c (X i) (Y i) - ε) -
      (if obsRank s i < j then driftVar π₀ πHat ℓ c (X i) (Y i) else 0) = _
    rw [haug_num, ← hsub, hVi]; ring
  rw [bumpedEmpRisk_def, div_sub' hden, ← hloo_num]

section PartialSumBridges

variable (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)

/-- Centered partial-sum identity for `bumpedEmpRisk` evaluated at `ExtThreshold.zero`. -/
theorem bumpedEmpRisk_zero_sub_eq (ε : ℝ) {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) :
    bumpedEmpRisk π₀ πHat ΔHat ℓ c X Y ExtThreshold.zero - ε =
      augPartialSum π₀ πHat ΔHat ℓ c ε X Y 0 / (n + 2 : ℝ) :=
  bumpedEmpRisk_sub_eq_of_iff π₀ πHat ΔHat ℓ c ε X Y fun k ↦ by simp

/-- Feasibility of `ExtThreshold.zero` is equivalent to `augPartialSum ... 0 ≤ 0`. -/
theorem bumpedEmpRisk_zero_le_iff_augPartialSum_zero_le (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) :
    bumpedEmpRisk π₀ πHat ΔHat ℓ c X Y ExtThreshold.zero ≤ ε ↔
      augPartialSum π₀ πHat ΔHat ℓ c ε X Y 0 ≤ 0 := by
  rw [← sub_nonpos, bumpedEmpRisk_zero_sub_eq, div_le_iff₀ (by positivity), zero_mul]

/-- Centered partial-sum identity for `bumpedEmpRisk` evaluated at `extOrderStat s j`. -/
theorem bumpedEmpRisk_extOrderStat_sub_eq (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴)
    (hs : Function.Injective (fun k ↦ ΔHat (X k)))
    (hs0 : ∀ k, 0 ≤ ΔHat (X k)) (hs1 : ∀ k, ΔHat (X k) ≤ 1) (j : ℕ) :
    bumpedEmpRisk π₀ πHat ΔHat ℓ c X Y (extOrderStat (fun k ↦ ΔHat (X k)) j) - ε =
      augPartialSum π₀ πHat ΔHat ℓ c ε X Y j / (n + 2 : ℝ) :=
  bumpedEmpRisk_sub_eq_of_iff π₀ πHat ΔHat ℓ c ε X Y
    (fun k ↦ ofReal_lt_extOrderStat_iff_obsRank_lt hs hs0 hs1 k j)

/-- Feasibility of `extOrderStat s j` is equivalent to `augPartialSum ... j ≤ 0`. -/
theorem bumpedEmpRisk_extOrderStat_le_iff_augPartialSum_le_zero (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴)
    (hs : Function.Injective (fun k ↦ ΔHat (X k)))
    (hs0 : ∀ k, 0 ≤ ΔHat (X k)) (hs1 : ∀ k, ΔHat (X k) ≤ 1) (j : ℕ) :
    bumpedEmpRisk π₀ πHat ΔHat ℓ c X Y (extOrderStat (fun k ↦ ΔHat (X k)) j) ≤ ε ↔
      augPartialSum π₀ πHat ΔHat ℓ c ε X Y j ≤ 0 := by
  rw [← sub_nonpos, bumpedEmpRisk_extOrderStat_sub_eq π₀ πHat ΔHat ℓ c ε X Y hs hs0 hs1 j,
    div_le_iff₀ (by positivity), zero_mul]

/-- Leave-one-out centered partial-sum identity at `ExtThreshold.zero`. -/
theorem bumpedEmpRisk_loo_zero_sub_eq (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (i : Fin (n + 1)) :
    bumpedEmpRisk π₀ πHat ΔHat ℓ c (X ∘ i.succAbove) (Y ∘ i.succAbove) ExtThreshold.zero - ε =
      looPartialSum π₀ πHat ΔHat ℓ c ε X Y i 0 / (n + 1 : ℝ) :=
  bumpedEmpRisk_loo_sub_eq_of_iff π₀ πHat ΔHat ℓ c ε X Y i fun k ↦ by simp

/-- Leave-one-out feasibility of `ExtThreshold.zero` equals `looPartialSum ... i 0 ≤ 0`. -/
theorem bumpedEmpRisk_loo_zero_le_iff_looPartialSum_zero_le (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (i : Fin (n + 1)) :
    bumpedEmpRisk π₀ πHat ΔHat ℓ c (X ∘ i.succAbove) (Y ∘ i.succAbove) ExtThreshold.zero ≤ ε ↔
      looPartialSum π₀ πHat ΔHat ℓ c ε X Y i 0 ≤ 0 := by
  rw [← sub_nonpos, bumpedEmpRisk_loo_zero_sub_eq, div_le_iff₀ (by positivity), zero_mul]

/-- Leave-one-out centered partial-sum identity at `extOrderStat s j`. -/
theorem bumpedEmpRisk_loo_extOrderStat_sub_eq (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (i : Fin (n + 1))
    (hs : Function.Injective (fun k ↦ ΔHat (X k)))
    (hs0 : ∀ k, 0 ≤ ΔHat (X k)) (hs1 : ∀ k, ΔHat (X k) ≤ 1) (j : ℕ) :
    bumpedEmpRisk π₀ πHat ΔHat ℓ c (X ∘ i.succAbove) (Y ∘ i.succAbove)
        (extOrderStat (fun k ↦ ΔHat (X k)) j) - ε =
      looPartialSum π₀ πHat ΔHat ℓ c ε X Y i j / (n + 1 : ℝ) :=
  bumpedEmpRisk_loo_sub_eq_of_iff π₀ πHat ΔHat ℓ c ε X Y i
    (fun k ↦ ofReal_lt_extOrderStat_iff_obsRank_lt hs hs0 hs1 k j)

/-- Leave-one-out feasibility of `extOrderStat s j` equals `looPartialSum ... i j ≤ 0`. -/
theorem bumpedEmpRisk_loo_extOrderStat_le_iff_looPartialSum_le_zero (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (i : Fin (n + 1))
    (hs : Function.Injective (fun k ↦ ΔHat (X k)))
    (hs0 : ∀ k, 0 ≤ ΔHat (X k)) (hs1 : ∀ k, ΔHat (X k) ≤ 1) (j : ℕ) :
    bumpedEmpRisk π₀ πHat ΔHat ℓ c (X ∘ i.succAbove) (Y ∘ i.succAbove)
        (extOrderStat (fun k ↦ ΔHat (X k)) j) ≤ ε ↔
      looPartialSum π₀ πHat ΔHat ℓ c ε X Y i j ≤ 0 := by
  rw [← sub_nonpos, bumpedEmpRisk_loo_extOrderStat_sub_eq π₀ πHat ΔHat ℓ c ε X Y i hs hs0 hs1 j,
    div_le_iff₀ (by positivity), zero_mul]

private theorem ite_sub_ite_eq_ite_mem_Icc {a j₁ j₂ : ℕ} (ha : 1 ≤ a) (hj : j₁ ≤ j₂) (v : ℝ) :
    (if a < j₂ then v else 0) - (if a < j₁ then v else 0) =
      if a ∈ Finset.Icc (max 1 j₁) (j₂ - 1) then v else 0 := by
  by_cases h1 : a < j₁ <;> by_cases h2 : a < j₂
  · simp [h1, h2, show a ∉ Finset.Icc (max 1 j₁) (j₂ - 1) by simp; omega]
  · omega
  · simp [h1, h2, show a ∈ Finset.Icc (max 1 j₁) (j₂ - 1) by simp; omega]
  · simp [h1, h2, show a ∉ Finset.Icc (max 1 j₁) (j₂ - 1) by simp; omega]

/-- Difference of augmented centered partial sums for `j₁ ≤ j₂ ≤ n + 2`. -/
theorem augPartialSum_sub_augPartialSum_eq (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴)
    {j₁ j₂ : ℕ} (hj₁₂ : j₁ ≤ j₂) (hj₂ : j₂ ≤ n + 2) :
    augPartialSum π₀ πHat ΔHat ℓ c ε X Y j₂ - augPartialSum π₀ πHat ΔHat ℓ c ε X Y j₁ =
      ∑ t ∈ Finset.Icc (max 1 j₁) (j₂ - 1),
        driftVar π₀ πHat ℓ c
          (X (rankObs (fun k ↦ ΔHat (X k)) t)) (Y (rankObs (fun k ↦ ΔHat (X k)) t)) := by
  let s : Fin (n + 1) → ℝ := fun k ↦ ΔHat (X k)
  let w : ℕ → ℝ := fun t ↦ driftVar π₀ πHat ℓ c (X (rankObs s t)) (Y (rankObs s t))
  have hV : ∀ m : Fin (n + 1),
      driftVar π₀ πHat ℓ c (X (scoreSortPerm s m)) (Y (scoreSortPerm s m)) = w ((m : ℕ) + 1) :=
    fun m ↦ by simp [w, rankObs_succ_eq_scoreSortPerm]
  have hsub : (∑ m : Fin (n + 1), if (m : ℕ) + 1 < j₂ then w ((m : ℕ) + 1) else 0) -
      (∑ m : Fin (n + 1), if (m : ℕ) + 1 < j₁ then w ((m : ℕ) + 1) else 0) =
      ∑ t ∈ Finset.Icc 1 (n + 1), if t ∈ Finset.Icc (max 1 j₁) (j₂ - 1) then w t else 0 := by
    rw [← Finset.sum_sub_distrib, ← sum_fin_succ_eq_sum_Icc]
    exact Finset.sum_congr rfl fun m _ ↦ ite_sub_ite_eq_ite_mem_Icc (Nat.succ_pos _) hj₁₂ _
  have hIcc : Finset.Icc 1 (n + 1) ∩ Finset.Icc (max 1 j₁) (j₂ - 1) =
      Finset.Icc (max 1 j₁) (j₂ - 1) := Finset.inter_eq_right.mpr fun t ht ↦ by
    rcases Finset.mem_Icc.mp ht with ⟨ht1, ht2⟩
    exact Finset.mem_Icc.mpr ⟨(le_max_left 1 j₁).trans ht1, ht2.trans (by omega)⟩
  rw [augPartialSum_def, augPartialSum_def]; dsimp only
  change (∑ m : Fin (n + 1), (fallbackViolInd πHat ℓ c (X (scoreSortPerm s m))
        (Y (scoreSortPerm s m)) - ε)) +
      (∑ m : Fin (n + 1), if (m : ℕ) + 1 < j₂ then
        driftVar π₀ πHat ℓ c (X (scoreSortPerm s m)) (Y (scoreSortPerm s m)) else 0) + (1 - ε) -
      ((∑ m : Fin (n + 1), (fallbackViolInd πHat ℓ c (X (scoreSortPerm s m))
        (Y (scoreSortPerm s m)) - ε)) +
      (∑ m : Fin (n + 1), if (m : ℕ) + 1 < j₁ then
        driftVar π₀ πHat ℓ c (X (scoreSortPerm s m)) (Y (scoreSortPerm s m)) else 0) + (1 - ε)) =
      ∑ t ∈ Finset.Icc (max 1 j₁) (j₂ - 1), w t
  simp_rw [hV]
  rw [show ∀ x y z u : ℝ, (x + y + z) - (x + u + z) = y - u from fun _ _ _ _ ↦ by ring]
  rw [hsub, Finset.sum_ite_mem, hIcc]

/-- Difference of leave-one-out centered partial sums for `j₁ ≤ j₂ ≤ n + 2`. -/
theorem looPartialSum_sub_looPartialSum_eq (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (i : Fin (n + 1))
    {j₁ j₂ : ℕ} (hj₁₂ : j₁ ≤ j₂) (hj₂ : j₂ ≤ n + 2) :
    looPartialSum π₀ πHat ΔHat ℓ c ε X Y i j₂ -
        looPartialSum π₀ πHat ΔHat ℓ c ε X Y i j₁ =
      ∑ t ∈ (Finset.Icc (max 1 j₁) (j₂ - 1)).erase (obsRank (fun k ↦ ΔHat (X k)) i),
        driftVar π₀ πHat ℓ c
          (X (rankObs (fun k ↦ ΔHat (X k)) t)) (Y (rankObs (fun k ↦ ΔHat (X k)) t)) := by
  let s : Fin (n + 1) → ℝ := fun k ↦ ΔHat (X k)
  let w : ℕ → ℝ := fun t ↦ driftVar π₀ πHat ℓ c (X (rankObs s t)) (Y (rankObs s t))
  have hWi : w (obsRank s i) = driftVar π₀ πHat ℓ c (X i) (Y i) := by simp [w, rankObs_obsRank]
  have hite := ite_sub_ite_eq_ite_mem_Icc (one_le_obsRank s i) hj₁₂ (w (obsRank s i))
  have hdiff : looPartialSum π₀ πHat ΔHat ℓ c ε X Y i j₂ -
      looPartialSum π₀ πHat ΔHat ℓ c ε X Y i j₁ =
      (augPartialSum π₀ πHat ΔHat ℓ c ε X Y j₂ - augPartialSum π₀ πHat ΔHat ℓ c ε X Y j₁) -
        if obsRank s i ∈ Finset.Icc (max 1 j₁) (j₂ - 1) then w (obsRank s i) else 0 := by
    rw [looPartialSum_def, looPartialSum_def]; dsimp only
    change _ - (_ - _ - if obsRank s i < j₁ then _ else _) = _; rw [← hite, hWi]; ring
  rw [hdiff, augPartialSum_sub_augPartialSum_eq π₀ πHat ΔHat ℓ c ε X Y hj₁₂ hj₂]
  change _ - _ = ∑ t ∈ (Finset.Icc (max 1 j₁) (j₂ - 1)).erase (obsRank s i), w t
  by_cases hmem : obsRank s i ∈ Finset.Icc (max 1 j₁) (j₂ - 1)
  · simp only [hmem, ↓reduceIte]; rw [← Finset.sum_erase_add _ w hmem, add_sub_cancel_right]
  · simp only [hmem, ↓reduceIte, sub_zero, Finset.erase_eq_of_notMem hmem]; rfl

/-- Explicit unpermuted expression for `augPartialSum ... 0`. -/
theorem augPartialSum_zero_eq (ε : ℝ) {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) :
    augPartialSum π₀ πHat ΔHat ℓ c ε X Y 0 =
      (∑ k : Fin (n + 1), (fallbackViolInd πHat ℓ c (X k) (Y k) - ε)) + (1 - ε) := by
  rw [augPartialSum_def]; dsimp only
  simp [Equiv.sum_comp (scoreSortPerm (fun k ↦ ΔHat (X k)))
    (fun k ↦ fallbackViolInd πHat ℓ c (X k) (Y k) - ε)]

/-- Explicit unpermuted expression for `looPartialSum ... i 0`. -/
theorem looPartialSum_zero_eq (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (i : Fin (n + 1)) :
    looPartialSum π₀ πHat ΔHat ℓ c ε X Y i 0 =
      augPartialSum π₀ πHat ΔHat ℓ c ε X Y 0 - (fallbackViolInd πHat ℓ c (X i) (Y i) - ε) := by
  rw [looPartialSum_def]; simp

/-- Explicit unpermuted expression for `augPartialSum ... (n + 2)`. -/
theorem augPartialSum_top_eq (ε : ℝ) {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) :
    augPartialSum π₀ πHat ΔHat ℓ c ε X Y (n + 2) =
      (∑ k : Fin (n + 1), (baselineViolInd π₀ ℓ c (X k) (Y k) - ε)) + (1 - ε) := by
  let V := scoreSortPerm (fun k ↦ ΔHat (X k))
  rw [augPartialSum_def]; dsimp only
  have hsum : (∑ m : Fin (n + 1), (fallbackViolInd πHat ℓ c (X (V m)) (Y (V m)) - ε)) +
      (∑ m : Fin (n + 1),
        if (m : ℕ) + 1 < n + 2 then driftVar π₀ πHat ℓ c (X (V m)) (Y (V m)) else 0) =
      ∑ m : Fin (n + 1), (baselineViolInd π₀ ℓ c (X (V m)) (Y (V m)) - ε) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Nat.lt_succ_of_le m.isLt, ↓reduceIte, driftVar_def]; ring
  rw [hsum, Equiv.sum_comp V fun k ↦ baselineViolInd π₀ ℓ c (X k) (Y k) - ε]

/-- Explicit unpermuted expression for `looPartialSum ... i (n + 2)`. -/
theorem looPartialSum_top_eq (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (i : Fin (n + 1)) :
    looPartialSum π₀ πHat ΔHat ℓ c ε X Y i (n + 2) =
      (∑ k : Fin n, (baselineViolInd π₀ ℓ c ((X ∘ i.succAbove) k) ((Y ∘ i.succAbove) k) - ε)) +
        (1 - ε) := by
  have hsub := sum_fin_succ_succAbove i fun m ↦ baselineViolInd π₀ ℓ c (X m) (Y m) - ε
  rw [looPartialSum_def]; dsimp only
  simp only [Nat.lt_succ_of_le (obsRank_le _ i), ↓reduceIte, augPartialSum_top_eq, ← hsub,
    driftVar_def, Function.comp_apply]; ring

/-- Upper bound `T_j ≤ T_0 + (j - 1)` for `1 ≤ j ≤ n + 2`. -/
theorem augPartialSum_le_augPartialSum_zero_add (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ n + 2) :
    augPartialSum π₀ πHat ΔHat ℓ c ε X Y j ≤
      augPartialSum π₀ πHat ΔHat ℓ c ε X Y 0 + ((j : ℝ) - 1) := by
  have hdiff := augPartialSum_sub_augPartialSum_eq π₀ πHat ΔHat ℓ c ε X Y (Nat.zero_le j) hj2
  have hle : (∑ t ∈ Finset.Icc (max 1 0) (j - 1),
      driftVar π₀ πHat ℓ c (X (rankObs (fun k ↦ ΔHat (X k)) t))
        (Y (rankObs (fun k ↦ ΔHat (X k)) t))) ≤ (j : ℝ) - 1 := by
    calc _ ≤ ∑ _t ∈ Finset.Icc (max 1 0) (j - 1), (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ (abs_le.mp (abs_driftVar_le_one _ _ _ _ _ _)).2
      _ = ((j - 1 : ℕ) : ℝ) := by simp [Nat.card_Icc]
      _ = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
  linarith

end PartialSumBridges

/-- Nonemptiness of `J_{-i} \ {0, n + 2}` when `1 ≤ n`. -/
theorem looMinPosRankSet_nonempty {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (hn : 1 ≤ n) :
    (((looIndexSet s i).erase 0).erase (n + 2)).Nonempty := by
  by_cases h1 : obsRank s i = 1
  · exact ⟨2, Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega,
      (mem_looIndexSet_iff s i 2).mpr ⟨by omega, by omega⟩⟩⟩⟩
  · exact ⟨1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega,
      (mem_looIndexSet_iff s i 1).mpr ⟨by omega, Ne.symm h1⟩⟩⟩⟩

/-- Smallest positive finite rank `a_i := min (J_{-i} \ {0, N + 1})` for `1 ≤ n`. -/
def looMinPosRank {n : ℕ} (hn : 1 ≤ n) (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℕ :=
  (((looIndexSet s i).erase 0).erase (n + 2)).min' (looMinPosRankSet_nonempty s i hn)

theorem looMinPosRank_def {n : ℕ} (hn : 1 ≤ n) (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    looMinPosRank hn s i =
      (((looIndexSet s i).erase 0).erase (n + 2)).min' (looMinPosRankSet_nonempty s i hn) := rfl

theorem looMinPosRank_mem_looIndexSet {n : ℕ} (hn : 1 ≤ n) (s : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) : looMinPosRank hn s i ∈ looIndexSet s i :=
  Finset.erase_subset _ _ (Finset.erase_subset _ _
    (Finset.min'_mem _ (looMinPosRankSet_nonempty s i hn)))

theorem one_le_looMinPosRank {n : ℕ} (hn : 1 ≤ n) (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    1 ≤ looMinPosRank hn s i :=
  Nat.pos_of_ne_zero (Finset.mem_erase.mp (Finset.erase_subset _ _
    (Finset.min'_mem _ (looMinPosRankSet_nonempty s i hn)))).1

theorem looMinPosRank_lt_add_two {n : ℕ} (hn : 1 ≤ n) (s : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) : looMinPosRank hn s i < n + 2 := by
  have htop : looMinPosRank hn s i ≠ n + 2 :=
    (Finset.mem_erase.mp (Finset.min'_mem _ (looMinPosRankSet_nonempty s i hn))).1
  have hle := ((mem_looIndexSet_iff s i _).mp (looMinPosRank_mem_looIndexSet hn s i)).1; omega

theorem looMinPosRank_le_of_mem {n : ℕ} (hn : 1 ≤ n) (s : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    {j : ℕ} (hj : j ∈ looIndexSet s i) (hj0 : 0 < j) (hjtop : j < n + 2) :
    looMinPosRank hn s i ≤ j :=
  Finset.min'_le _ j (Finset.mem_erase.mpr ⟨hjtop.ne, Finset.mem_erase.mpr ⟨hj0.ne', hj⟩⟩)

/-- Nonemptiness of `J_{-i} \ {n + 2}`. -/
theorem looMaxFinRankSet_nonempty {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    ((looIndexSet s i).erase (n + 2)).Nonempty :=
  ⟨0, Finset.mem_erase.mpr ⟨by omega, zero_mem_looIndexSet s i⟩⟩

/-- Largest finite rank `b_i := max (J_{-i} \ {N + 1})`. -/
def looMaxFinRank {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℕ :=
  ((looIndexSet s i).erase (n + 2)).max' (looMaxFinRankSet_nonempty s i)

theorem looMaxFinRank_def {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    looMaxFinRank s i = ((looIndexSet s i).erase (n + 2)).max' (looMaxFinRankSet_nonempty s i) :=
  rfl

theorem looMaxFinRank_mem_looIndexSet {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    looMaxFinRank s i ∈ looIndexSet s i :=
  Finset.erase_subset _ _ (Finset.max'_mem _ (looMaxFinRankSet_nonempty s i))

theorem looMaxFinRank_lt_add_two {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    looMaxFinRank s i < n + 2 := by
  have htop : looMaxFinRank s i ≠ n + 2 :=
    (Finset.mem_erase.mp (Finset.max'_mem _ (looMaxFinRankSet_nonempty s i))).1
  have hle := ((mem_looIndexSet_iff s i _).mp (looMaxFinRank_mem_looIndexSet s i)).1; omega

theorem le_looMaxFinRank_of_mem {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    {j : ℕ} (hj : j ∈ looIndexSet s i) (hjtop : j < n + 2) : j ≤ looMaxFinRank s i :=
  Finset.le_max' _ j (Finset.mem_erase.mpr ⟨hjtop.ne, hj⟩)

section FeasibilityAndMaximalityBridges

variable (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)

/-- `T_1 = T_0`. -/
theorem augPartialSum_one_eq_zero (ε : ℝ) {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) :
    augPartialSum π₀ πHat ΔHat ℓ c ε X Y 1 = augPartialSum π₀ πHat ΔHat ℓ c ε X Y 0 := by
  have h := augPartialSum_sub_augPartialSum_eq π₀ πHat ΔHat ℓ c ε X Y (Nat.zero_le 1) (by omega)
  rw [show Finset.Icc (max 1 0) (1 - 1) = ∅ by simp, Finset.sum_empty] at h
  exact sub_eq_zero.mp h

/-- `T^{-i}_{a_i} = T^{-i}_0` when `1 ≤ n`. -/
theorem looPartialSum_looMinPosRank_eq_zero (ε : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (i : Fin (n + 1)) :
    looPartialSum π₀ πHat ΔHat ℓ c ε X Y i (looMinPosRank hn (fun k ↦ ΔHat (X k)) i) =
      looPartialSum π₀ πHat ΔHat ℓ c ε X Y i 0 := by
  let s : Fin (n + 1) → ℝ := fun k ↦ ΔHat (X k)
  let a := looMinPosRank hn s i
  have ha_lt := looMinPosRank_lt_add_two hn s i
  have h := looPartialSum_sub_looPartialSum_eq π₀ πHat ΔHat ℓ c ε X Y i (Nat.zero_le a) ha_lt.le
  have h_empty : (Finset.Icc (max 1 0) (a - 1)).erase (obsRank s i) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun t ht ↦ ?_
    rcases Finset.mem_erase.mp ht with ⟨htne, htIcc⟩
    rcases Finset.mem_Icc.mp htIcc with ⟨ht1, hta⟩
    have hle := looMinPosRank_le_of_mem hn s i ((mem_looIndexSet_iff s i t).mpr ⟨by omega, htne⟩)
      (by omega) (by omega)
    omega
  rw [h_empty, Finset.sum_empty] at h; exact sub_eq_zero.mp h

/-- Feasibility of `0` implies the augmented feasible grid is nonempty. -/
theorem feasibleGrid_nonempty_of_augPartialSum_zero_le (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴)
    (h0 : augPartialSum π₀ πHat ΔHat ℓ c ε X Y 0 ≤ 0) :
    (feasibleGrid π₀ πHat ΔHat ℓ c X Y ε).Nonempty :=
  ⟨ExtThreshold.zero, (mem_feasibleGrid_iff ..).mpr ⟨zero_mem_thresholdGrid ΔHat X,
    (bumpedEmpRisk_zero_le_iff_augPartialSum_zero_le π₀ πHat ΔHat ℓ c ε X Y).mpr h0⟩⟩

/-- Feasibility of `0` implies the leave-one-out feasible grid is nonempty. -/
theorem feasibleGrid_loo_nonempty_of_looPartialSum_zero_le (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (i : Fin (n + 1))
    (h0 : looPartialSum π₀ πHat ΔHat ℓ c ε X Y i 0 ≤ 0) :
    (feasibleGrid π₀ πHat ΔHat ℓ c (X ∘ i.succAbove) (Y ∘ i.succAbove) ε).Nonempty :=
  ⟨ExtThreshold.zero, (mem_feasibleGrid_iff ..).mpr ⟨zero_mem_thresholdGrid ΔHat _,
    (bumpedEmpRisk_loo_zero_le_iff_looPartialSum_zero_le π₀ πHat ΔHat ℓ c ε X Y i).mpr h0⟩⟩

/-- If `T_0 ≤ 0`, then `1 ≤ augRank`. -/
theorem one_le_augRank_of_augPartialSum_zero_le (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴)
    (hs : Function.Injective (fun k ↦ ΔHat (X k))) (hspos : ∀ k, 0 < ΔHat (X k))
    (hs1 : ∀ k, ΔHat (X k) ≤ 1) (h0 : augPartialSum π₀ πHat ΔHat ℓ c ε X Y 0 ≤ 0) :
    1 ≤ augRank π₀ πHat ΔHat ℓ c X Y ε := by
  have hr1 := (bumpedEmpRisk_extOrderStat_le_iff_augPartialSum_le_zero
    π₀ πHat ΔHat ℓ c ε X Y hs (fun k ↦ (hspos k).le) hs1 1).mpr
    (by rw [augPartialSum_one_eq_zero]; exact h0)
  have hle := le_selectThreshold_of_mem_feasibleGrid π₀ πHat ΔHat ℓ c X Y ε
    ((mem_feasibleGrid_iff ..).mpr ⟨extOrderStat_mem_thresholdGrid ΔHat X 1, hr1⟩)
  rw [← extOrderStat_augRank π₀ πHat ΔHat ℓ c X Y ε hs hspos hs1] at hle
  exact (extOrderStat_le_extOrderStat_iff hs hspos hs1
    (by omega : 1 ≤ n + 2) (augRank_le_add_one π₀ πHat ΔHat ℓ c X Y ε)).mp hle

/-- If `T^{-i}_0 ≤ 0` and `1 ≤ n`, then `a_i ≤ looRank ... i`. -/
theorem a_le_looRank_of_looPartialSum_zero_le (ε : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (i : Fin (n + 1))
    (hs : Function.Injective (fun k ↦ ΔHat (X k))) (hspos : ∀ k, 0 < ΔHat (X k))
    (hs1 : ∀ k, ΔHat (X k) ≤ 1) (h0 : looPartialSum π₀ πHat ΔHat ℓ c ε X Y i 0 ≤ 0) :
    looMinPosRank hn (fun k ↦ ΔHat (X k)) i ≤ looRank π₀ πHat ΔHat ℓ c X Y ε i := by
  let s : Fin (n + 1) → ℝ := fun k ↦ ΔHat (X k); let a := looMinPosRank hn s i
  have hra := (bumpedEmpRisk_loo_extOrderStat_le_iff_looPartialSum_le_zero
    π₀ πHat ΔHat ℓ c ε X Y i hs (fun k ↦ (hspos k).le) hs1 a).mpr
    (by rw [looPartialSum_looMinPosRank_eq_zero π₀ πHat ΔHat ℓ c ε hn X Y i]; exact h0)
  have hle := le_selectThreshold_of_mem_feasibleGrid
    π₀ πHat ΔHat ℓ c (X ∘ i.succAbove) (Y ∘ i.succAbove) ε
    ((mem_feasibleGrid_iff ..).mpr
      ⟨extOrderStat_mem_thresholdGrid_loo ΔHat X i (looMinPosRank_mem_looIndexSet hn s i), hra⟩)
  rw [← extOrderStat_looRank π₀ πHat ΔHat ℓ c X Y ε i hs hspos hs1] at hle
  exact (extOrderStat_le_extOrderStat_iff hs hspos hs1
    (looMinPosRank_lt_add_two hn s i).le (looRank_le_add_one π₀ πHat ΔHat ℓ c X Y ε i)).mp hle

/-- If `T^{-i}_0 ≤ 0` and `1 ≤ n`, then `1 ≤ looRank ... i`. -/
theorem one_le_looRank_of_looPartialSum_zero_le (ε : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (i : Fin (n + 1))
    (hs : Function.Injective (fun k ↦ ΔHat (X k))) (hspos : ∀ k, 0 < ΔHat (X k))
    (hs1 : ∀ k, ΔHat (X k) ≤ 1) (h0 : looPartialSum π₀ πHat ΔHat ℓ c ε X Y i 0 ≤ 0) :
    1 ≤ looRank π₀ πHat ΔHat ℓ c X Y ε i :=
  (one_le_looMinPosRank hn _ i).trans
    (a_le_looRank_of_looPartialSum_zero_le π₀ πHat ΔHat ℓ c ε hn X Y i hs hspos hs1 h0)

/-- When the augmented feasible grid is nonempty, `augPartialSum ... (augRank ...) ≤ 0`. -/
theorem augPartialSum_augRank_le_zero (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴)
    (hs : Function.Injective (fun k ↦ ΔHat (X k))) (hspos : ∀ k, 0 < ΔHat (X k))
    (hs1 : ∀ k, ΔHat (X k) ≤ 1) (hne : (feasibleGrid π₀ πHat ΔHat ℓ c X Y ε).Nonempty) :
    augPartialSum π₀ πHat ΔHat ℓ c ε X Y (augRank π₀ πHat ΔHat ℓ c X Y ε) ≤ 0 := by
  have hle := bumpedEmpRisk_selectThreshold_le π₀ πHat ΔHat ℓ c X Y ε hne
  rw [← extOrderStat_augRank π₀ πHat ΔHat ℓ c X Y ε hs hspos hs1] at hle
  exact (bumpedEmpRisk_extOrderStat_le_iff_augPartialSum_le_zero
    π₀ πHat ΔHat ℓ c ε X Y hs (fun k ↦ (hspos k).le) hs1 _).mp hle

/-- Corollary of `augPartialSum_augRank_le_zero` from `augPartialSum ... 0 ≤ 0`. -/
theorem augPartialSum_augRank_le_zero_of_zero_le (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴)
    (hs : Function.Injective (fun k ↦ ΔHat (X k))) (hspos : ∀ k, 0 < ΔHat (X k))
    (hs1 : ∀ k, ΔHat (X k) ≤ 1) (h0 : augPartialSum π₀ πHat ΔHat ℓ c ε X Y 0 ≤ 0) :
    augPartialSum π₀ πHat ΔHat ℓ c ε X Y (augRank π₀ πHat ΔHat ℓ c X Y ε) ≤ 0 :=
  augPartialSum_augRank_le_zero π₀ πHat ΔHat ℓ c ε X Y hs hspos hs1
    (feasibleGrid_nonempty_of_augPartialSum_zero_le π₀ πHat ΔHat ℓ c ε X Y h0)

/-- Whenever `augRank < n + 2`, the next rank satisfies `0 < augPartialSum ... (augRank + 1)`. -/
theorem zero_lt_augPartialSum_augRank_succ (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴)
    (hs : Function.Injective (fun k ↦ ΔHat (X k))) (hspos : ∀ k, 0 < ΔHat (X k))
    (hs1 : ∀ k, ΔHat (X k) ≤ 1) (hlt : augRank π₀ πHat ΔHat ℓ c X Y ε < n + 2) :
    0 < augPartialSum π₀ πHat ΔHat ℓ c ε X Y (augRank π₀ πHat ΔHat ℓ c X Y ε + 1) := by
  let jHat := augRank π₀ πHat ΔHat ℓ c X Y ε
  rw [← not_le, ← bumpedEmpRisk_extOrderStat_le_iff_augPartialSum_le_zero
    π₀ πHat ΔHat ℓ c ε X Y hs (fun k ↦ (hspos k).le) hs1 (jHat + 1)]
  intro hle
  have hsel := le_selectThreshold_of_mem_feasibleGrid π₀ πHat ΔHat ℓ c X Y ε
    ((mem_feasibleGrid_iff ..).mpr ⟨extOrderStat_mem_thresholdGrid ΔHat X _, hle⟩)
  rw [← extOrderStat_augRank π₀ πHat ΔHat ℓ c X Y ε hs hspos hs1] at hsel
  have hle_nat := (extOrderStat_le_extOrderStat_iff hs hspos hs1 hlt hlt.le).mp hsel; omega

/-- When the leave-one-out feasible grid is nonempty, `looPartialSum ... i (looRank ... i) ≤ 0`.
-/
theorem looPartialSum_looRank_le_zero (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (i : Fin (n + 1))
    (hs : Function.Injective (fun k ↦ ΔHat (X k))) (hspos : ∀ k, 0 < ΔHat (X k))
    (hs1 : ∀ k, ΔHat (X k) ≤ 1)
    (hne : (feasibleGrid π₀ πHat ΔHat ℓ c (X ∘ i.succAbove) (Y ∘ i.succAbove) ε).Nonempty) :
    looPartialSum π₀ πHat ΔHat ℓ c ε X Y i (looRank π₀ πHat ΔHat ℓ c X Y ε i) ≤ 0 := by
  have hle := bumpedEmpRisk_selectThreshold_le π₀ πHat ΔHat ℓ c
    (X ∘ i.succAbove) (Y ∘ i.succAbove) ε hne
  rw [← extOrderStat_looRank π₀ πHat ΔHat ℓ c X Y ε i hs hspos hs1] at hle
  exact (bumpedEmpRisk_loo_extOrderStat_le_iff_looPartialSum_le_zero
    π₀ πHat ΔHat ℓ c ε X Y i hs (fun k ↦ (hspos k).le) hs1 _).mp hle

/-- Corollary of `looPartialSum_looRank_le_zero` from `looPartialSum ... i 0 ≤ 0`. -/
theorem looPartialSum_looRank_le_zero_of_zero_le (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (i : Fin (n + 1))
    (hs : Function.Injective (fun k ↦ ΔHat (X k))) (hspos : ∀ k, 0 < ΔHat (X k))
    (hs1 : ∀ k, ΔHat (X k) ≤ 1) (h0 : looPartialSum π₀ πHat ΔHat ℓ c ε X Y i 0 ≤ 0) :
    looPartialSum π₀ πHat ΔHat ℓ c ε X Y i (looRank π₀ πHat ΔHat ℓ c X Y ε i) ≤ 0 :=
  looPartialSum_looRank_le_zero π₀ πHat ΔHat ℓ c ε X Y i hs hspos hs1
    (feasibleGrid_loo_nonempty_of_looPartialSum_zero_le π₀ πHat ΔHat ℓ c ε X Y i h0)

/-- Whenever `looRank ... i < n + 2`, `0 < looPartialSum ... i (looNextRank ... i)`. -/
theorem zero_lt_looPartialSum_looNextRank (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (i : Fin (n + 1))
    (hs : Function.Injective (fun k ↦ ΔHat (X k))) (hspos : ∀ k, 0 < ΔHat (X k))
    (hs1 : ∀ k, ΔHat (X k) ≤ 1) (hlt : looRank π₀ πHat ΔHat ℓ c X Y ε i < n + 2) :
    0 < looPartialSum π₀ πHat ΔHat ℓ c ε X Y i (looNextRank π₀ πHat ΔHat ℓ c X Y ε i) := by
  let jNext := looNextRank π₀ πHat ΔHat ℓ c X Y ε i
  rw [← not_le, ← bumpedEmpRisk_loo_extOrderStat_le_iff_looPartialSum_le_zero
    π₀ πHat ΔHat ℓ c ε X Y i hs (fun k ↦ (hspos k).le) hs1 jNext]
  intro hle
  have hsel := le_selectThreshold_of_mem_feasibleGrid
    π₀ πHat ΔHat ℓ c (X ∘ i.succAbove) (Y ∘ i.succAbove) ε
    ((mem_feasibleGrid_iff ..).mpr ⟨extOrderStat_mem_thresholdGrid_loo ΔHat X i
      (looNextRank_mem_looIndexSet π₀ πHat ΔHat ℓ c X Y ε i), hle⟩)
  rw [← extOrderStat_looRank π₀ πHat ΔHat ℓ c X Y ε i hs hspos hs1] at hsel
  have hle_nat := (extOrderStat_le_extOrderStat_iff hs hspos hs1
    (looNextRank_le_add_one π₀ πHat ΔHat ℓ c X Y ε i) hlt.le).mp hsel
  have hlt_next := looRank_lt_looNextRank π₀ πHat ΔHat ℓ c X Y ε i hlt; omega

/-- If `n + 1` and `n + 2` have positive augmented partial sum, then `augRank < n + 1`. -/
theorem augRank_lt_add_one_of_pos (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴)
    (hs : Function.Injective (fun k ↦ ΔHat (X k))) (hspos : ∀ k, 0 < ΔHat (X k))
    (hs1 : ∀ k, ΔHat (X k) ≤ 1) (hN : 0 < augPartialSum π₀ πHat ΔHat ℓ c ε X Y (n + 1))
    (hN1 : 0 < augPartialSum π₀ πHat ΔHat ℓ c ε X Y (n + 2)) :
    augRank π₀ πHat ΔHat ℓ c X Y ε < n + 1 := by
  let jHat := augRank π₀ πHat ΔHat ℓ c X Y ε
  have hle : jHat ≤ n + 2 := augRank_le_add_one π₀ πHat ΔHat ℓ c X Y ε
  by_cases hfe : (feasibleGrid π₀ πHat ΔHat ℓ c X Y ε).Nonempty
  · have hT_le := augPartialSum_augRank_le_zero π₀ πHat ΔHat ℓ c ε X Y hs hspos hs1 hfe
    by_contra hnot; rcases Nat.eq_or_lt_of_le (not_lt.mp hnot) with heq | hgt
    · rw [← heq] at hT_le; linarith
    · change augPartialSum π₀ πHat ΔHat ℓ c ε X Y jHat ≤ 0 at hT_le
      rw [show jHat = n + 2 by omega] at hT_le; linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hfe
    have hj0 : jHat = 0 := by
      simp [jHat, augRank_def, selectThreshold_def, hfe, gridRank_zero _ hspos hs1]
    change jHat < n + 1; omega

/-- If `looMaxFinRank s i` and `n + 2` have positive leave-one-out partial sum, then
`looRank ... i < looMaxFinRank s i` when `1 ≤ n`. -/
theorem looRank_lt_looMaxFinRank_of_pos (ε : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (i : Fin (n + 1))
    (hs : Function.Injective (fun k ↦ ΔHat (X k))) (hspos : ∀ k, 0 < ΔHat (X k))
    (hs1 : ∀ k, ΔHat (X k) ≤ 1)
    (hb : 0 < looPartialSum π₀ πHat ΔHat ℓ c ε X Y i (looMaxFinRank (fun k ↦ ΔHat (X k)) i))
    (hN1 : 0 < looPartialSum π₀ πHat ΔHat ℓ c ε X Y i (n + 2)) :
    looRank π₀ πHat ΔHat ℓ c X Y ε i < looMaxFinRank (fun k ↦ ΔHat (X k)) i := by
  let s : Fin (n + 1) → ℝ := fun k ↦ ΔHat (X k)
  let jLoo := looRank π₀ πHat ΔHat ℓ c X Y ε i; let b := looMaxFinRank s i
  have hb_pos : 0 < b := lt_of_lt_of_le (one_le_looMinPosRank hn s i)
    (le_looMaxFinRank_of_mem s i (looMinPosRank_mem_looIndexSet hn s i)
      (looMinPosRank_lt_add_two hn s i))
  by_cases hfe : (feasibleGrid π₀ πHat ΔHat ℓ c (X ∘ i.succAbove) (Y ∘ i.succAbove) ε).Nonempty
  · have hT_le := looPartialSum_looRank_le_zero π₀ πHat ΔHat ℓ c ε X Y i hs hspos hs1 hfe
    change looPartialSum π₀ πHat ΔHat ℓ c ε X Y i jLoo ≤ 0 at hT_le
    have hmem := looRank_mem_looIndexSet π₀ πHat ΔHat ℓ c X Y ε i hs hspos hs1
    have hle := ((mem_looIndexSet_iff s i jLoo).mp hmem).1
    by_contra hnot; have hge : b ≤ jLoo := not_lt.mp hnot
    by_cases htop : jLoo < n + 2
    · have heq : jLoo = b := Nat.le_antisymm (le_looMaxFinRank_of_mem s i hmem htop) hge
      rw [heq] at hT_le; linarith
    · rw [show jLoo = n + 2 by omega] at hT_le; linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hfe
    have hj0 : jLoo = 0 := by
      simp [jLoo, looRank_def, selectThreshold_def, hfe, gridRank_zero _ hspos hs1]
    change jLoo < b; omega

/-- Corollary: `looRank ... i < n + 1` when `looMaxFinRank s i` and `n + 2` have positive
leave-one-out partial sum (`1 ≤ n`). -/
theorem looRank_lt_add_one_of_pos (ε : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (i : Fin (n + 1))
    (hs : Function.Injective (fun k ↦ ΔHat (X k))) (hspos : ∀ k, 0 < ΔHat (X k))
    (hs1 : ∀ k, ΔHat (X k) ≤ 1)
    (hb : 0 < looPartialSum π₀ πHat ΔHat ℓ c ε X Y i (looMaxFinRank (fun k ↦ ΔHat (X k)) i))
    (hN1 : 0 < looPartialSum π₀ πHat ΔHat ℓ c ε X Y i (n + 2)) :
    looRank π₀ πHat ΔHat ℓ c X Y ε i < n + 1 := by
  have hlt := looRank_lt_looMaxFinRank_of_pos π₀ πHat ΔHat ℓ c ε hn X Y i hs hspos hs1 hb hN1
  have hb_lt := looMaxFinRank_lt_add_two (fun k ↦ ΔHat (X k)) i
  change looRank π₀ πHat ΔHat ℓ c X Y ε i < looMaxFinRank (fun k ↦ ΔHat (X k)) i at hlt; omega

end FeasibilityAndMaximalityBridges

end GridAndRankBridges

section RankStabilityProp

variable {𝒳 𝒴 𝒜 : Type*}

/-- **Rank-stability proposition** (`prop:stab-K`):
when the sample scores are pairwise distinct and lie in `(0, 1]`,
$\frac{1}{N}\sum_{i=1}^N |L(Z_i; \hat{\tau}_{-i}) - L(Z_i; \hat{\tau}_{1:N})| \le \frac{2K}{N}$. -/
theorem prop_stab_K (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (ε : ℝ)
    (hs : Function.Injective (fun k ↦ ΔHat (X k)))
    (hspos : ∀ k, 0 < ΔHat (X k)) (hs1 : ∀ k, ΔHat (X k) ≤ 1) :
    ((n + 1 : ℝ)⁻¹) * ∑ i : Fin (n + 1),
        |violationLoss π₀ πHat ΔHat ℓ c
            (selectThreshold π₀ πHat ΔHat ℓ c (X ∘ i.succAbove) (Y ∘ i.succAbove) ε)
            (X i) (Y i) -
          violationLoss π₀ πHat ΔHat ℓ c
            (selectThreshold π₀ πHat ΔHat ℓ c X Y ε) (X i) (Y i)| ≤
      2 * (rankInstability π₀ πHat ΔHat ℓ c X Y ε : ℝ) / (n + 1 : ℝ) := by
  let s : Fin (n + 1) → ℝ := fun k ↦ ΔHat (X k)
  let jHat := augRank π₀ πHat ΔHat ℓ c X Y ε
  let jLoo := fun i ↦ looRank π₀ πHat ΔHat ℓ c X Y ε i
  let K := rankInstability π₀ πHat ΔHat ℓ c X Y ε
  let Spos : Finset (Fin (n + 1)) :=
    Finset.univ.filter (fun i ↦ jHat ≤ obsRank s i ∧ obsRank s i < jLoo i)
  let Sneg : Finset (Fin (n + 1)) :=
    Finset.univ.filter (fun i ↦ jLoo i ≤ obsRank s i ∧ obsRank s i < jHat)
  let f : Fin (n + 1) → ℝ := fun i ↦
    |violationLoss π₀ πHat ΔHat ℓ c
        (selectThreshold π₀ πHat ΔHat ℓ c (X ∘ i.succAbove) (Y ∘ i.succAbove) ε) (X i) (Y i) -
      violationLoss π₀ πHat ΔHat ℓ c (selectThreshold π₀ πHat ΔHat ℓ c X Y ε) (X i) (Y i)|
  change ((n + 1 : ℝ)⁻¹) * ∑ i, f i ≤ 2 * (K : ℝ) / (n + 1 : ℝ)
  have hterm : ∀ i : Fin (n + 1),
      f i ≤ (if i ∈ Spos then (1 : ℝ) else 0) + (if i ∈ Sneg then 1 else 0) := by
    intro i
    have h1eq : ExtThreshold.ofReal (ΔHat (X i)) <
        selectThreshold π₀ πHat ΔHat ℓ c (X ∘ i.succAbove) (Y ∘ i.succAbove) ε ↔
        obsRank s i < jLoo i :=
      ofReal_lt_selectThreshold_loo_iff_obsRank_lt_looRank π₀ πHat ΔHat ℓ c X Y ε i hs hspos hs1 i
    have h2eq : ExtThreshold.ofReal (ΔHat (X i)) <
        selectThreshold π₀ πHat ΔHat ℓ c X Y ε ↔ obsRank s i < jHat :=
      ofReal_lt_selectThreshold_iff_obsRank_lt_augRank π₀ πHat ΔHat ℓ c X Y ε hs hspos hs1 i
    dsimp only [f]; rw [violationLoss_eq_fallback_add_drift, violationLoss_eq_fallback_add_drift]
    simp_rw [h1eq, h2eq]; have hW := abs_driftVar_le_one π₀ πHat ℓ c (X i) (Y i)
    by_cases h1 : obsRank s i < jLoo i <;> by_cases h2 : obsRank s i < jHat
    · simp only [h1, h2, ↓reduceIte, sub_self, abs_zero]; positivity
    · have hi : i ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp h2, h1⟩
      simp only [h1, h2, ↓reduceIte, add_zero, add_sub_cancel_left, hi]
      linarith [show (0 : ℝ) ≤ if i ∈ Sneg then 1 else 0 by positivity]
    · have hi : i ∈ Sneg := Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp h1, h2⟩
      simp only [h1, h2, ↓reduceIte, add_zero, hi]
      rw [show fallbackViolInd πHat ℓ c (X i) (Y i) - (fallbackViolInd πHat ℓ c (X i) (Y i) +
          driftVar π₀ πHat ℓ c (X i) (Y i)) = -driftVar π₀ πHat ℓ c (X i) (Y i) by ring, abs_neg]
      linarith [show (0 : ℝ) ≤ if i ∈ Spos then 1 else 0 by positivity]
    · simp only [h1, h2, ↓reduceIte, add_zero, sub_self, abs_zero]; positivity
  have hSpos_le : Spos.card ≤ K := by
    have hsub : Spos.image (obsRank s) ⊆ Finset.Ico jHat (jHat + K) := by
      intro q hq; rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
      rcases (Finset.mem_filter.mp hi).2 with ⟨hge, hlt⟩
      have hdiff : (jLoo i : ℤ) - (jHat : ℤ) ≤ (K : ℤ) := le_trans (le_abs_self _) (by
        simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr
          (dist_looRank_augRank_le π₀ πHat ΔHat ℓ c X Y ε i))
      exact Finset.mem_Ico.mpr ⟨hge, lt_of_lt_of_le hlt (by omega)⟩
    exact (Finset.card_image_of_injective Spos (obsRank_injective s)).symm.trans_le
      ((Finset.card_le_card hsub).trans (by simp))
  have hSneg_le : Sneg.card ≤ K := by
    have hsub : Sneg.image (obsRank s) ⊆ Finset.Ico (jHat - K) jHat := by
      intro q hq; rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
      rcases (Finset.mem_filter.mp hi).2 with ⟨hge, hlt⟩
      have hdiff : (jHat : ℤ) - (jLoo i : ℤ) ≤ (K : ℤ) := by
        have h1 : -((jLoo i : ℤ) - (jHat : ℤ)) ≤ |(jLoo i : ℤ) - (jHat : ℤ)| := neg_le_abs _
        have h2 : |(jLoo i : ℤ) - (jHat : ℤ)| ≤ (K : ℤ) := by
          simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr
            (dist_looRank_augRank_le π₀ πHat ΔHat ℓ c X Y ε i)
        linarith
      exact Finset.mem_Ico.mpr ⟨le_trans (by omega) hge, hlt⟩
    calc Sneg.card = (Sneg.image (obsRank s)).card :=
          (Finset.card_image_of_injective Sneg (obsRank_injective s)).symm
      _ ≤ (Finset.Ico (jHat - K) jHat).card := Finset.card_le_card hsub
      _ ≤ K := by rw [Nat.card_Ico]; omega
  have hsum_le : ∑ i : Fin (n + 1), f i ≤ 2 * (K : ℝ) := by
    calc _ ≤ ∑ i : Fin (n + 1), ((if i ∈ Spos then (1 : ℝ) else 0) + (if i ∈ Sneg then 1 else 0)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (Spos.card : ℝ) + (Sneg.card : ℝ) := by simp [Finset.sum_add_distrib]
      _ ≤ (K : ℝ) + (K : ℝ) := add_le_add (Nat.cast_le.mpr hSpos_le) (Nat.cast_le.mpr hSneg_le)
      _ = 2 * (K : ℝ) := (two_mul _).symm
  calc ((n + 1 : ℝ)⁻¹) * ∑ i, f i ≤ ((n + 1 : ℝ)⁻¹) * (2 * (K : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 2 * (K : ℝ) / (n + 1 : ℝ) := by rw [div_eq_mul_inv, mul_comm]

/-- Almost-sure rank-stability bound whenever the scores are a.s. injective in `(0, 1]`. -/
theorem prop_stab_K_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)
    {n : ℕ} (X : Fin (n + 1) → Ω → 𝒳) (Y : Fin (n + 1) → Ω → 𝒴) (ε : ℝ)
    (hae : ∀ᵐ ω ∂P, Function.Injective (fun k ↦ ΔHat (X k ω)) ∧
      ∀ k, ΔHat (X k ω) ∈ Set.Ioc (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, ((n + 1 : ℝ)⁻¹) * ∑ i : Fin (n + 1),
        |violationLoss π₀ πHat ΔHat ℓ c
            (selectThreshold π₀ πHat ΔHat ℓ c
              ((fun k ↦ X k ω) ∘ i.succAbove) ((fun k ↦ Y k ω) ∘ i.succAbove) ε)
            (X i ω) (Y i ω) -
          violationLoss π₀ πHat ΔHat ℓ c
            (selectThreshold π₀ πHat ΔHat ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω) ε)
            (X i ω) (Y i ω)| ≤
      2 * (rankInstability π₀ πHat ΔHat ℓ c
        (fun k ↦ X k ω) (fun k ↦ Y k ω) ε : ℝ) / (n + 1 : ℝ) := by
  filter_upwards [hae] with ω ⟨hinj, hIoc⟩
  exact prop_stab_K π₀ πHat ΔHat ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω) ε hinj
    (fun k ↦ (hIoc k).1) (fun k ↦ (hIoc k).2)

/-- Independent atomless scores in `[0, 1]` are almost surely pairwise distinct and lie in
`(0, 1]`. -/
theorem ae_injective_and_mem_Ioc_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ΔHat : 𝒳 → ℝ)
    {n : ℕ} (X : Fin (n + 1) → Ω → 𝒳) (hΔX : ∀ k, Measurable (fun ω ↦ ΔHat (X k ω)))
    (hΔ01 : ∀ x, ΔHat x ∈ Set.Icc (0 : ℝ) 1) (hind : iIndepFun (fun k ω ↦ ΔHat (X k ω)) P)
    (hnoatom : ∀ k, NullSingletonClass (P.map (fun ω ↦ ΔHat (X k ω)))) :
    ∀ᵐ ω ∂P, Function.Injective (fun k ↦ ΔHat (X k ω)) ∧
      ∀ k, ΔHat (X k ω) ∈ Set.Ioc (0 : ℝ) 1 := by
  have hIoc : ∀ᵐ ω ∂P, ∀ k : Fin (n + 1), ΔHat (X k ω) ∈ Set.Ioc (0 : ℝ) 1 := by
    refine ae_all_iff.mpr fun k ↦ ?_
    have hzero : P {ω | ΔHat (X k ω) = 0} = 0 := by
      rw [show {ω | ΔHat (X k ω) = 0} = (fun ω ↦ ΔHat (X k ω)) ⁻¹' {0} from rfl,
        ← Measure.map_apply (hΔX k) (measurableSet_singleton 0)]
      exact @measure_singleton _ _ _ (hnoatom k) 0
    filter_upwards [show ∀ᵐ ω ∂P, ΔHat (X k ω) ≠ 0 by simpa [ae_iff] using hzero] with ω hω
    exact ⟨lt_of_le_of_ne (hΔ01 (X k ω)).1 hω.symm, (hΔ01 (X k ω)).2⟩
  have hinj : ∀ᵐ ω ∂P, Function.Injective (fun k ↦ ΔHat (X k ω)) := by
    have hpair : ∀ k₁ k₂ : Fin (n + 1), k₁ ≠ k₂ → ∀ᵐ ω ∂P, ΔHat (X k₁ ω) ≠ ΔHat (X k₂ ω) := by
      intro k₁ k₂ hk
      let f₁ : Ω → ℝ := fun ω ↦ ΔHat (X k₁ ω); let f₂ : Ω → ℝ := fun ω ↦ ΔHat (X k₂ ω)
      have _ : IsFiniteMeasure (P.map f₁) := Measure.isFiniteMeasure_map P f₁
      have _ : IsFiniteMeasure (P.map f₂) := Measure.isFiniteMeasure_map P f₂
      have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
        measurableSet_eq_fun measurable_fst measurable_snd
      have hnull : P {ω | ¬ f₁ ω ≠ f₂ ω} = 0 := by
        rw [show {ω | ¬ f₁ ω ≠ f₂ ω} = (fun ω ↦ (f₁ ω, f₂ ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} by
            ext ω; simp,
          ← Measure.map_apply ((hΔX k₁).prodMk (hΔX k₂)) hdiag,
          (hind.indepFun hk).map_prod_eq_prod_map_map (hΔX k₁).aemeasurable (hΔX k₂).aemeasurable,
          Measure.prod_apply hdiag]
        have hint0 : ∀ x : ℝ, (P.map f₂) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x ↦ by
          rw [show Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} by ext y; simp [eq_comm]]
          exact @measure_singleton _ _ _ (hnoatom k₂) x
        rw [MeasureTheory.lintegral_congr (fun x ↦ hint0 x), lintegral_zero]
      exact ae_iff.mpr hnull
    have hall : ∀ᵐ ω ∂P, ∀ k₁ k₂ : Fin (n + 1), k₁ ≠ k₂ → ΔHat (X k₁ ω) ≠ ΔHat (X k₂ ω) := by
      refine ae_all_iff.mpr fun k₁ ↦ ae_all_iff.mpr fun k₂ ↦ ?_
      by_cases hk : k₁ = k₂
      · exact Filter.Eventually.of_forall fun _ h ↦ (h hk).elim
      · exact (hpair k₁ k₂ hk).mono fun _ h _ ↦ h
    filter_upwards [hall] with ω hω k₁ k₂ heq; by_contra hk; exact hω k₁ k₂ hk heq
  exact hinj.and hIoc

/-- Almost-sure rank-stability bound (`prop:stab-K`) for independent atomless scores in `[0, 1]`.
-/
theorem prop_stab_K_ae_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)
    {n : ℕ} (X : Fin (n + 1) → Ω → 𝒳) (Y : Fin (n + 1) → Ω → 𝒴) (ε : ℝ)
    (hΔX : ∀ k, Measurable (fun ω ↦ ΔHat (X k ω)))
    (hΔ01 : ∀ x, ΔHat x ∈ Set.Icc (0 : ℝ) 1)
    (hind : iIndepFun (fun k ω ↦ ΔHat (X k ω)) P)
    (hnoatom : ∀ k, NullSingletonClass (P.map (fun ω ↦ ΔHat (X k ω)))) :
    ∀ᵐ ω ∂P, ((n + 1 : ℝ)⁻¹) * ∑ i : Fin (n + 1),
        |violationLoss π₀ πHat ΔHat ℓ c
            (selectThreshold π₀ πHat ΔHat ℓ c
              ((fun k ↦ X k ω) ∘ i.succAbove) ((fun k ↦ Y k ω) ∘ i.succAbove) ε)
            (X i ω) (Y i ω) -
          violationLoss π₀ πHat ΔHat ℓ c
            (selectThreshold π₀ πHat ΔHat ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω) ε)
            (X i ω) (Y i ω)| ≤
      2 * (rankInstability π₀ πHat ΔHat ℓ c
        (fun k ↦ X k ω) (fun k ↦ Y k ω) ε : ℝ) / (n + 1 : ℝ) :=
  prop_stab_K_ae P π₀ πHat ΔHat ℓ c X Y ε
    (ae_injective_and_mem_Ioc_of_iIndepFun P ΔHat X hΔX hΔ01 hind hnoatom)

end RankStabilityProp

section PerturbationAndEndpointBounds

variable {𝒳 𝒴 𝒜 : Type*}
variable (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)

/-- **Uniform perturbation bound** (`lem:T-perturb`):
for `ε ∈ [0, 1]`, $|T_j^{-i} - T_j| \le 1$ for every $i \in [N]$ and $j$. -/
theorem lem_T_perturb {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (i : Fin (n + 1)) (j : ℕ) :
    |looPartialSum π₀ πHat ΔHat ℓ c ε X Y i j - augPartialSum π₀ πHat ΔHat ℓ c ε X Y j| ≤ 1 := by
  rw [looPartialSum_def]; dsimp only
  rw [driftVar_def, baselineViolInd_def, fallbackViolInd_def]
  split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Part 3 of `lem:endpoint-crossing`: $|T_{N+1} - T_N| \le 1$. -/
theorem abs_augPartialSum_top_sub_last_le_one (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) :
    |augPartialSum π₀ πHat ΔHat ℓ c ε X Y (n + 2) -
      augPartialSum π₀ πHat ΔHat ℓ c ε X Y (n + 1)| ≤ 1 := by
  rw [augPartialSum_sub_augPartialSum_eq π₀ πHat ΔHat ℓ c ε X Y (Nat.le_succ _) le_rfl,
    show Finset.Icc (max 1 (n + 1)) (n + 2 - 1) = {n + 1} by ext t; simp,
    Finset.sum_singleton]
  exact abs_driftVar_le_one _ _ _ _ _ _

/-- Part 4 of `lem:endpoint-crossing`: $|T_{N+1}^{-i} - T_{b_i}^{-i}| \le 1$. -/
theorem abs_looPartialSum_top_sub_maxFin_le_one (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (i : Fin (n + 1)) :
    |looPartialSum π₀ πHat ΔHat ℓ c ε X Y i (n + 2) -
      looPartialSum π₀ πHat ΔHat ℓ c ε X Y i (looMaxFinRank (fun k ↦ ΔHat (X k)) i)| ≤ 1 := by
  let s : Fin (n + 1) → ℝ := fun k ↦ ΔHat (X k); let b := looMaxFinRank s i
  let S := (Finset.Icc (max 1 b) (n + 2 - 1)).erase (obsRank s i)
  rw [looPartialSum_sub_looPartialSum_eq π₀ πHat ΔHat ℓ c ε X Y i
    (looMaxFinRank_lt_add_two s i).le le_rfl]
  change |∑ t ∈ S, driftVar π₀ πHat ℓ c (X (rankObs s t)) (Y (rankObs s t))| ≤ 1
  have hsub : S ⊆ {b} := fun t ht ↦ by
    rcases Finset.mem_erase.mp ht with ⟨htne, htIcc⟩
    rcases Finset.mem_Icc.mp htIcc with ⟨htb, htN⟩
    have hle := le_looMaxFinRank_of_mem s i ((mem_looIndexSet_iff s i t).mpr ⟨by omega, htne⟩)
      (by omega)
    exact Finset.mem_singleton.mpr (by omega)
  by_cases hmem : b ∈ S
  · rw [Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem), Finset.sum_singleton]
    exact abs_driftVar_le_one _ _ _ _ _ _
  · rw [Finset.eq_empty_of_forall_notMem fun t ht ↦
      hmem (Finset.mem_singleton.mp (hsub ht) ▸ ht), Finset.sum_empty, abs_zero]; exact zero_le_one

/-- General one-step bound for `augPartialSum`: $|T_{j+1} - T_j| \le 1$ whenever $j < N + 1$. -/
theorem abs_augPartialSum_succ_sub_le_one_of_lt (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) {j : ℕ} (hj : j < n + 2) :
    |augPartialSum π₀ πHat ΔHat ℓ c ε X Y (j + 1) - augPartialSum π₀ πHat ΔHat ℓ c ε X Y j| ≤
      1 := by
  by_cases hj0 : j = 0
  · subst hj0; rw [augPartialSum_one_eq_zero, sub_self, abs_zero]; exact zero_le_one
  · rw [augPartialSum_sub_augPartialSum_eq π₀ πHat ΔHat ℓ c ε X Y (Nat.le_succ j) hj,
      show Finset.Icc (max 1 j) (j + 1 - 1) = {j} by ext t; simp; omega, Finset.sum_singleton]
    exact abs_driftVar_le_one _ _ _ _ _ _

/-- Part 5 of `lem:endpoint-crossing`: $|T_{\hat{j}+1} - T_{\hat{j}}| \le 1$ when
$0 < \hat{j} < N + 1$. -/
theorem abs_augPartialSum_succ_sub_le_one (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴)
    (hpos : 0 < augRank π₀ πHat ΔHat ℓ c X Y ε)
    (hj : augRank π₀ πHat ΔHat ℓ c X Y ε < n + 2) :
    |augPartialSum π₀ πHat ΔHat ℓ c ε X Y (augRank π₀ πHat ΔHat ℓ c X Y ε + 1) -
      augPartialSum π₀ πHat ΔHat ℓ c ε X Y (augRank π₀ πHat ΔHat ℓ c X Y ε)| ≤ 1 := by
  let j := augRank π₀ πHat ΔHat ℓ c X Y ε
  rw [augPartialSum_sub_augPartialSum_eq π₀ πHat ΔHat ℓ c ε X Y (Nat.le_succ j) hj,
    show Finset.Icc (max 1 j) (j + 1 - 1) = {j} by ext t; simp; omega, Finset.sum_singleton]
  exact abs_driftVar_le_one _ _ _ _ _ _

/-- Part 6 of `lem:endpoint-crossing`:
$|T_{\hat{j}_{-i}^+}^{-i} - T_{\hat{j}_{-i}}^{-i}| \le 1$ when $0 < \hat{j}_{-i} < N + 1$. -/
theorem abs_looPartialSum_looNextRank_sub_le_one (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (i : Fin (n + 1))
    (hpos : 0 < looRank π₀ πHat ΔHat ℓ c X Y ε i)
    (hj : looRank π₀ πHat ΔHat ℓ c X Y ε i < n + 2) :
    |looPartialSum π₀ πHat ΔHat ℓ c ε X Y i (looNextRank π₀ πHat ΔHat ℓ c X Y ε i) -
      looPartialSum π₀ πHat ΔHat ℓ c ε X Y i (looRank π₀ πHat ΔHat ℓ c X Y ε i)| ≤ 1 := by
  let s : Fin (n + 1) → ℝ := fun k ↦ ΔHat (X k)
  let jLoo := looRank π₀ πHat ΔHat ℓ c X Y ε i; let jNext := looNextRank π₀ πHat ΔHat ℓ c X Y ε i
  let S := (Finset.Icc jLoo (jNext - 1)).erase (obsRank s i)
  have htop := looNextRank_le_add_one π₀ πHat ΔHat ℓ c X Y ε i
  rw [looPartialSum_sub_looPartialSum_eq π₀ πHat ΔHat ℓ c ε X Y i
    (looRank_lt_looNextRank π₀ πHat ΔHat ℓ c X Y ε i hj).le htop,
    max_eq_right (Nat.succ_le_of_lt hpos)]
  change |∑ t ∈ S, driftVar π₀ πHat ℓ c (X (rankObs s t)) (Y (rankObs s t))| ≤ 1
  have hsub : S ⊆ {jLoo} := fun t ht ↦ by
    rcases Finset.mem_erase.mp ht with ⟨htne, htIcc⟩
    rcases Finset.mem_Icc.mp htIcc with ⟨ht1, ht2⟩
    have hnot : ¬ jLoo < t := fun hgt ↦ absurd (looNextRank_le_of_lt π₀ πHat ΔHat ℓ c X Y ε i
      ((mem_looIndexSet_iff s i t).mpr ⟨by omega, htne⟩) hgt) (by omega)
    exact Finset.mem_singleton.mpr (by omega)
  by_cases hmem : jLoo ∈ S
  · rw [Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem), Finset.sum_singleton]
    exact abs_driftVar_le_one _ _ _ _ _ _
  · rw [Finset.eq_empty_of_forall_notMem fun t ht ↦
      hmem (Finset.mem_singleton.mp (hsub ht) ▸ ht), Finset.sum_empty, abs_zero]; exact zero_le_one

/-- **One-step bounds** (`lem:endpoint-crossing`):
collects all six endpoint and interior one-step identities and bounds for `N = n + 1 ≥ 2`. -/
theorem lem_endpoint_crossing (ε : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) :
    augPartialSum π₀ πHat ΔHat ℓ c ε X Y 1 = augPartialSum π₀ πHat ΔHat ℓ c ε X Y 0 ∧
      (∀ i : Fin (n + 1),
        looPartialSum π₀ πHat ΔHat ℓ c ε X Y i
          (looMinPosRank hn (fun k ↦ ΔHat (X k)) i) =
        looPartialSum π₀ πHat ΔHat ℓ c ε X Y i 0) ∧
      |augPartialSum π₀ πHat ΔHat ℓ c ε X Y (n + 2) -
        augPartialSum π₀ πHat ΔHat ℓ c ε X Y (n + 1)| ≤ 1 ∧
      (∀ i : Fin (n + 1),
        |looPartialSum π₀ πHat ΔHat ℓ c ε X Y i (n + 2) -
          looPartialSum π₀ πHat ΔHat ℓ c ε X Y i (looMaxFinRank (fun k ↦ ΔHat (X k)) i)| ≤ 1) ∧
      (0 < augRank π₀ πHat ΔHat ℓ c X Y ε →
        augRank π₀ πHat ΔHat ℓ c X Y ε < n + 2 →
        |augPartialSum π₀ πHat ΔHat ℓ c ε X Y (augRank π₀ πHat ΔHat ℓ c X Y ε + 1) -
          augPartialSum π₀ πHat ΔHat ℓ c ε X Y (augRank π₀ πHat ΔHat ℓ c X Y ε)| ≤ 1) ∧
      (∀ i : Fin (n + 1),
        0 < looRank π₀ πHat ΔHat ℓ c X Y ε i →
        looRank π₀ πHat ΔHat ℓ c X Y ε i < n + 2 →
        |looPartialSum π₀ πHat ΔHat ℓ c ε X Y i (looNextRank π₀ πHat ΔHat ℓ c X Y ε i) -
          looPartialSum π₀ πHat ΔHat ℓ c ε X Y i (looRank π₀ πHat ΔHat ℓ c X Y ε i)| ≤ 1) :=
  ⟨augPartialSum_one_eq_zero π₀ πHat ΔHat ℓ c ε X Y,
    fun i ↦ looPartialSum_looMinPosRank_eq_zero π₀ πHat ΔHat ℓ c ε hn X Y i,
    abs_augPartialSum_top_sub_last_le_one π₀ πHat ΔHat ℓ c ε X Y,
    fun i ↦ abs_looPartialSum_top_sub_maxFin_le_one π₀ πHat ΔHat ℓ c ε X Y i,
    abs_augPartialSum_succ_sub_le_one π₀ πHat ΔHat ℓ c ε X Y,
    fun i ↦ abs_looPartialSum_looNextRank_sub_le_one π₀ πHat ΔHat ℓ c ε X Y i⟩

end PerturbationAndEndpointBounds

section LowSumBlockLemma

variable {𝒳 𝒴 𝒜 : Type*}

/-- Integer-valued drift increment $I^0(x, y) - I^s(x, y) \in \{-1, 0, 1\}$. -/
def driftVarInt (π₀ πHat : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (x : 𝒳) (y : 𝒴) : ℤ :=
  (if c ≤ ℓ (π₀ x) y then 1 else 0) - (if c ≤ ℓ (πHat x) y then 1 else 0)

theorem driftVarInt_def (π₀ πHat : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (x : 𝒳) (y : 𝒴) :
    driftVarInt π₀ πHat ℓ c x y =
      (if c ≤ ℓ (π₀ x) y then 1 else 0) - (if c ≤ ℓ (πHat x) y then 1 else 0) := rfl

/-- `driftVar` equals the integer cast of `driftVarInt`. -/
theorem driftVar_eq_intCast (π₀ πHat : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (x : 𝒳) (y : 𝒴) :
    driftVar π₀ πHat ℓ c x y = (driftVarInt π₀ πHat ℓ c x y : ℝ) := by
  rw [driftVar_def, baselineViolInd_def, fallbackViolInd_def, driftVarInt_def]
  push_cast; split_ifs <;> norm_num

/-- A finite sum of `driftVar` values strictly below `2` is at most `1`. -/
theorem sum_driftVar_le_one_of_lt_two {ι : Type*} (S : Finset ι)
    (π₀ πHat : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (x : ι → 𝒳) (y : ι → 𝒴)
    (hlt : (∑ t ∈ S, driftVar π₀ πHat ℓ c (x t) (y t)) < 2) :
    (∑ t ∈ S, driftVar π₀ πHat ℓ c (x t) (y t)) ≤ 1 := by
  have heq : (∑ t ∈ S, driftVar π₀ πHat ℓ c (x t) (y t)) =
      ((∑ t ∈ S, driftVarInt π₀ πHat ℓ c (x t) (y t) : ℤ) : ℝ) := by
    push_cast; exact Finset.sum_congr rfl fun t _ ↦ driftVar_eq_intCast π₀ πHat ℓ c (x t) (y t)
  rw [heq] at hlt ⊢
  have hlt_int : (∑ t ∈ S, driftVarInt π₀ πHat ℓ c (x t) (y t)) < 2 := by exact_mod_cast hlt
  exact_mod_cast (by omega : (∑ t ∈ S, driftVarInt π₀ πHat ℓ c (x t) (y t)) ≤ 1)

section CrossingBounds

variable (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)

/-- Lower bound $-1 < T_{\hat{j}}$ at a crossing $T_{\hat{j}} \le 0 < T_{\hat{j}+1}$. -/
theorem neg_one_lt_augPartialSum_augRank (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴)
    (haug_lt : augRank π₀ πHat ΔHat ℓ c X Y ε < n + 2)
    (haug_gt : 0 < augPartialSum π₀ πHat ΔHat ℓ c ε X Y
      (augRank π₀ πHat ΔHat ℓ c X Y ε + 1)) :
    -1 < augPartialSum π₀ πHat ΔHat ℓ c ε X Y (augRank π₀ πHat ΔHat ℓ c X Y ε) := by
  have hstep := abs_augPartialSum_succ_sub_le_one_of_lt π₀ πHat ΔHat ℓ c ε X Y haug_lt
  linarith [(abs_le.mp hstep).2]

/-- Lower bound $-1 < T_{\hat{j}_{-i}}^{-i}$ at a crossing
$T_{\hat{j}_{-i}}^{-i} \le 0 < T_{\hat{j}_{-i}^+}^{-i}$. -/
theorem neg_one_lt_looPartialSum_looRank (ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (i : Fin (n + 1))
    (hloo_lt : looRank π₀ πHat ΔHat ℓ c X Y ε i < n + 2)
    (hloo_le : looPartialSum π₀ πHat ΔHat ℓ c ε X Y i
      (looRank π₀ πHat ΔHat ℓ c X Y ε i) ≤ 0)
    (hloo_gt : 0 < looPartialSum π₀ πHat ΔHat ℓ c ε X Y i
      (looNextRank π₀ πHat ΔHat ℓ c X Y ε i)) :
    -1 < looPartialSum π₀ πHat ΔHat ℓ c ε X Y i (looRank π₀ πHat ΔHat ℓ c X Y ε i) := by
  let s : Fin (n + 1) → ℝ := fun k ↦ ΔHat (X k)
  let jLoo := looRank π₀ πHat ΔHat ℓ c X Y ε i; let jNext := looNextRank π₀ πHat ΔHat ℓ c X Y ε i
  have hj_pos : 0 < jLoo := by
    by_contra hnot; have hj0 : jLoo = 0 := Nat.eq_zero_of_not_pos hnot
    have hdiff := looPartialSum_sub_looPartialSum_eq π₀ πHat ΔHat ℓ c ε X Y i
      (Nat.zero_le jNext) (looNextRank_le_add_one π₀ πHat ΔHat ℓ c X Y ε i)
    have h_empty : (Finset.Icc (max 1 0) (jNext - 1)).erase (obsRank s i) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun t ht ↦ ?_
      rcases Finset.mem_erase.mp ht with ⟨htne, htIcc⟩
      rcases Finset.mem_Icc.mp htIcc with ⟨ht1, htnext⟩
      have htop := looNextRank_le_add_one π₀ πHat ΔHat ℓ c X Y ε i
      have hle := looNextRank_le_of_lt π₀ πHat ΔHat ℓ c X Y ε i
        ((mem_looIndexSet_iff s i t).mpr ⟨by omega, htne⟩) (by omega : jLoo < t); omega
    rw [h_empty, Finset.sum_empty] at hdiff; have heq := sub_eq_zero.mp hdiff
    change looPartialSum π₀ πHat ΔHat ℓ c ε X Y i jLoo ≤ 0 at hloo_le
    rw [hj0] at hloo_le; linarith
  have hstep := abs_looPartialSum_looNextRank_sub_le_one π₀ πHat ΔHat ℓ c ε X Y i hj_pos hloo_lt
  linarith [(abs_le.mp hstep).2]

/-- Lower bound $-2 < T_{\hat{j}_{-i}}$ from a leave-one-out crossing when $\varepsilon \in [0, 1]$.
-/
theorem neg_two_lt_augPartialSum_looRank {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (i : Fin (n + 1))
    (hloo_lt : looRank π₀ πHat ΔHat ℓ c X Y ε i < n + 2)
    (hloo_le : looPartialSum π₀ πHat ΔHat ℓ c ε X Y i
      (looRank π₀ πHat ΔHat ℓ c X Y ε i) ≤ 0)
    (hloo_gt : 0 < looPartialSum π₀ πHat ΔHat ℓ c ε X Y i
      (looNextRank π₀ πHat ΔHat ℓ c X Y ε i)) :
    -2 < augPartialSum π₀ πHat ΔHat ℓ c ε X Y (looRank π₀ πHat ΔHat ℓ c X Y ε i) := by
  have h1 := neg_one_lt_looPartialSum_looRank π₀ πHat ΔHat ℓ c ε X Y i hloo_lt hloo_le hloo_gt
  have hp := lem_T_perturb π₀ πHat ΔHat ℓ c hε0 hε1 X Y i (looRank π₀ πHat ΔHat ℓ c X Y ε i)
  linarith [(abs_le.mp hp).2]

/-- **Low-sum block lemma** (`lem:block-3`):
under crossing conditions at $\hat{j}$ and $\hat{j}_{-i}$ and $\varepsilon \in [0, 1]$,
$\sum_{t = \max\{1, \min\{\hat{j}, \hat{j}_{-i}\}\}}^{\max\{\hat{j}, \hat{j}_{-i}\}-1}
W_{(t)} \le 1$. -/
theorem lem_block_3 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴)
    (haug_lt : augRank π₀ πHat ΔHat ℓ c X Y ε < n + 2)
    (haug_le : augPartialSum π₀ πHat ΔHat ℓ c ε X Y (augRank π₀ πHat ΔHat ℓ c X Y ε) ≤ 0)
    (haug_gt : 0 < augPartialSum π₀ πHat ΔHat ℓ c ε X Y
      (augRank π₀ πHat ΔHat ℓ c X Y ε + 1))
    (i : Fin (n + 1))
    (hloo_lt : looRank π₀ πHat ΔHat ℓ c X Y ε i < n + 2)
    (hloo_le : looPartialSum π₀ πHat ΔHat ℓ c ε X Y i
      (looRank π₀ πHat ΔHat ℓ c X Y ε i) ≤ 0)
    (hloo_gt : 0 < looPartialSum π₀ πHat ΔHat ℓ c ε X Y i
      (looNextRank π₀ πHat ΔHat ℓ c X Y ε i)) :
    (∑ t ∈ Finset.Icc
        (max 1 (min (augRank π₀ πHat ΔHat ℓ c X Y ε) (looRank π₀ πHat ΔHat ℓ c X Y ε i)))
        (max (augRank π₀ πHat ΔHat ℓ c X Y ε) (looRank π₀ πHat ΔHat ℓ c X Y ε i) - 1),
      driftVar π₀ πHat ℓ c
        (X (rankObs (fun k ↦ ΔHat (X k)) t)) (Y (rankObs (fun k ↦ ΔHat (X k)) t))) ≤ 1 := by
  let s : Fin (n + 1) → ℝ := fun k ↦ ΔHat (X k)
  let jHat := augRank π₀ πHat ΔHat ℓ c X Y ε; let jLoo := looRank π₀ πHat ΔHat ℓ c X Y ε i
  have hTaug_gt := neg_one_lt_augPartialSum_augRank π₀ πHat ΔHat ℓ c ε X Y haug_lt haug_gt
  have hTloo_gt := neg_one_lt_looPartialSum_looRank π₀ πHat ΔHat ℓ c ε X Y i hloo_lt hloo_le hloo_gt
  have hp := lem_T_perturb π₀ πHat ΔHat ℓ c hε0 hε1 X Y i jLoo
  have hTaug_loo_le : augPartialSum π₀ πHat ΔHat ℓ c ε X Y jLoo ≤ 1 := by
    linarith [(abs_le.mp hp).1]
  have hTaug_loo_gt : -2 < augPartialSum π₀ πHat ΔHat ℓ c ε X Y jLoo := by
    linarith [(abs_le.mp hp).2]
  have hlt_two :
      (∑ t ∈ Finset.Icc (max 1 (min jHat jLoo)) (max jHat jLoo - 1),
        driftVar π₀ πHat ℓ c (X (rankObs s t)) (Y (rankObs s t))) < 2 := by
    by_cases hle : jHat ≤ jLoo
    · rw [min_eq_left hle, max_eq_right hle,
        ← augPartialSum_sub_augPartialSum_eq π₀ πHat ΔHat ℓ c ε X Y hle hloo_lt.le]
      linarith [hTaug_gt, hTaug_loo_le]
    · have hlt : jLoo ≤ jHat := (not_le.mp hle).le
      rw [min_eq_right hlt, max_eq_left hlt,
        ← augPartialSum_sub_augPartialSum_eq π₀ πHat ΔHat ℓ c ε X Y hlt haug_lt.le]
      linarith [haug_le, hTaug_loo_gt]
  exact sum_driftVar_le_one_of_lt_two _ π₀ πHat ℓ c
    (fun t ↦ X (rankObs s t)) (fun t ↦ Y (rankObs s t)) hlt_two

end CrossingBounds

end LowSumBlockLemma

end

end Papers.arxiv_2605_06479
