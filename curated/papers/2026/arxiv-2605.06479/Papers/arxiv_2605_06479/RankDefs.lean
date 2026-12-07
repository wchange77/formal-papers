module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sunay Joshi, Tao Wang, Hamed Hassani, and Edgar Dobriban, "Risk-Controlled Post-Processing of
Decision Policies", arXiv:2605.06479 (v1), https://arxiv.org/abs/2605.06479. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2605_06479.Defs
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Data.Fin.Tuple.Sort

/-!
# Near-Optimality and Rank-Stability Definitions

This module defines the near-optimality parameters, order-statistic ranks, augmented and
leave-one-out centered partial sums, and suffix low-sum block lengths for Sunay Joshi, Tao Wang,
Hamed Hassani, and Edgar Dobriban, *"Risk-Controlled Post-Processing of Decision Policies"*
(`arXiv:2605.06479v1`):

- **Near-optimality parameters**:
  - `Papers.«arxiv-2605.06479».thresholdDisagreementModulus`: uniform threshold disagreement
    modulus $\mathcal{E}_\Delta(u) = \mathbb{P}(|\hat{\Delta}(X) - \Delta(X)| > u) +
    \sup_{t \in [0, 1]} \mathbb{P}(|\Delta(X) - t| \le u)$.
  - `Papers.«arxiv-2605.06479».thresholdApproxError`:
    $\varepsilon_\Delta = \inf_{u > 0} \mathcal{E}_\Delta(u)$.
  - `Papers.«arxiv-2605.06479».adaptiveConcBound`: adaptive empirical concentration bound
    $\varepsilon_{1,n}(\delta) = \sqrt{\frac{\log(4/\delta)}{2n}} +
    \sqrt{\frac{\hat{p}\log(4/\delta)}{2n}}$.
- **Rank stability, partial sums, and suffix low-sum blocks**:
  - `Papers.«arxiv-2605.06479».scoreSortPerm`, `Papers.«arxiv-2605.06479».obsRank`,
    `Papers.«arxiv-2605.06479».rankObs`, `Papers.«arxiv-2605.06479».extOrderStat`,
    `Papers.«arxiv-2605.06479».gridRank`.
  - `Papers.«arxiv-2605.06479».augRank`, `Papers.«arxiv-2605.06479».looRank`,
    `Papers.«arxiv-2605.06479».looIndexSet`, `Papers.«arxiv-2605.06479».looNextRank`,
    `Papers.«arxiv-2605.06479».rankInstability`.
  - `Papers.«arxiv-2605.06479».baselineViolInd`, `Papers.«arxiv-2605.06479».fallbackViolInd`,
    `Papers.«arxiv-2605.06479».driftVar`, `Papers.«arxiv-2605.06479».augPartialSum`,
    `Papers.«arxiv-2605.06479».looPartialSum`, `Papers.«arxiv-2605.06479».lowSumBlockLength`.

## Main declarations

- `Papers.«arxiv-2605.06479».thresholdDisagreementModulus`,
  `Papers.«arxiv-2605.06479».thresholdApproxError`,
  `Papers.«arxiv-2605.06479».adaptiveConcBound`.
- `Papers.«arxiv-2605.06479».obsRank`, `Papers.«arxiv-2605.06479».rankObs`,
  `Papers.«arxiv-2605.06479».extOrderStat`, `Papers.«arxiv-2605.06479».gridRank`,
  `Papers.«arxiv-2605.06479».augRank`, `Papers.«arxiv-2605.06479».looRank`,
  `Papers.«arxiv-2605.06479».looNextRank`, `Papers.«arxiv-2605.06479».rankInstability`.
- `Papers.«arxiv-2605.06479».augPartialSum`, `Papers.«arxiv-2605.06479».looPartialSum`,
  `Papers.«arxiv-2605.06479».lowSumBlockLength`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2605.06479v1`):

- Section 4.3 (`\ref{subsubsec:conc}`) and Appendix C.3 (`\ref{app:near-optimality-full}`):
  `thresholdDisagreementModulus`, `thresholdApproxError`, `adaptiveConcBound`.
- Appendix C.1 (`\ref{app:constants}`) and C.2 (`\ref{app:formal-rank-stability}`):
  `scoreSortPerm`, `obsRank`, `rankObs`, `extOrderStat`, `gridRank`, `augRank`, `looRank`,
  `looIndexSet`, `looNextRank`, `rankInstability`, `baselineViolInd`, `fallbackViolInd`,
  `driftVar`, `augPartialSum`, `looPartialSum`.
- Appendix C.5 (`\ref{app:low-sum-blocks}`): `lowSumBlockLength`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_06479

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Filter Function
open scoped ENNReal NNReal Topology

section NearOptimalityDefs

/-- Threshold-disagreement modulus
$\mathcal{E}_\Delta(u) := \mathbb{P}(|\hat{\Delta}(X) - \Delta(X)| > u) +
\sup_{t \in [0, 1]} \mathbb{P}(|\Delta(X) - t| \le u)$. -/
def thresholdDisagreementModulus {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → 𝒳) (ΔHat Δ : 𝒳 → ℝ) (u : ℝ) : ℝ :=
  P.real {ω | u < |ΔHat (X ω) - Δ (X ω)|} +
    ⨆ t : Set.Icc (0 : ℝ) 1, P.real {ω | |Δ (X ω) - t.1| ≤ u}

theorem thresholdDisagreementModulus_def {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → 𝒳) (ΔHat Δ : 𝒳 → ℝ) (u : ℝ) :
    thresholdDisagreementModulus P X ΔHat Δ u =
      P.real {ω | u < |ΔHat (X ω) - Δ (X ω)|} +
        ⨆ t : Set.Icc (0 : ℝ) 1, P.real {ω | |Δ (X ω) - t.1| ≤ u} :=
  rfl

/-- Uniform threshold approximation error
$\varepsilon_\Delta := \inf_{u > 0} \mathcal{E}_\Delta(u)$. -/
def thresholdApproxError {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → 𝒳) (ΔHat Δ : 𝒳 → ℝ) : ℝ :=
  sInf (thresholdDisagreementModulus P X ΔHat Δ '' Set.Ioi (0 : ℝ))

theorem thresholdApproxError_def {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → 𝒳) (ΔHat Δ : 𝒳 → ℝ) :
    thresholdApproxError P X ΔHat Δ =
      sInf (thresholdDisagreementModulus P X ΔHat Δ '' Set.Ioi (0 : ℝ)) :=
  rfl

theorem thresholdDisagreementModulus_nonneg {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → 𝒳) (ΔHat Δ : 𝒳 → ℝ) (u : ℝ) :
    0 ≤ thresholdDisagreementModulus P X ΔHat Δ u := by
  rw [thresholdDisagreementModulus_def]
  exact add_nonneg measureReal_nonneg (Real.iSup_nonneg fun _ ↦ measureReal_nonneg)

@[simp]
theorem thresholdApproxError_nonneg {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → 𝒳) (ΔHat Δ : 𝒳 → ℝ) :
    0 ≤ thresholdApproxError P X ΔHat Δ := by
  rw [thresholdApproxError_def]
  refine Real.sInf_nonneg fun y hy ↦ ?_
  rcases hy with ⟨u, _, rfl⟩
  exact thresholdDisagreementModulus_nonneg P X ΔHat Δ u

/-- Adaptive concentration bound
$\varepsilon_{1,n}(\delta) := \sqrt{\frac{\log(4/\delta)}{2n}} +
\sqrt{\frac{\hat{p}\log(4/\delta)}{2n}}$. -/
def adaptiveConcBound (n : ℕ) (pHat δ : ℝ) : ℝ :=
  Real.sqrt (Real.log (4 / δ) / (2 * n)) + Real.sqrt (pHat * Real.log (4 / δ) / (2 * n))

theorem adaptiveConcBound_def (n : ℕ) (pHat δ : ℝ) :
    adaptiveConcBound n pHat δ =
      Real.sqrt (Real.log (4 / δ) / (2 * n)) + Real.sqrt (pHat * Real.log (4 / δ) / (2 * n)) :=
  rfl

theorem adaptiveConcBound_le {n : ℕ} (hn : 0 < n) {pHat δ : ℝ} (hp : pHat ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    adaptiveConcBound n pHat δ ≤ Real.sqrt (2 * Real.log (4 / δ) / n) := by
  rw [adaptiveConcBound_def]
  have hlog : 0 ≤ Real.log (4 / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : Real.sqrt (pHat * Real.log (4 / δ) / (2 * n)) ≤
      Real.sqrt (Real.log (4 / δ) / (2 * n)) := by
    refine Real.sqrt_le_sqrt ?_
    gcongr
    nlinarith
  have h2 : Real.sqrt (Real.log (4 / δ) / (2 * n)) + Real.sqrt (Real.log (4 / δ) / (2 * n)) =
      Real.sqrt (2 * Real.log (4 / δ) / n) := by
    have hmul : (2 : ℝ) * Real.sqrt (Real.log (4 / δ) / (2 * n)) =
        Real.sqrt (2 ^ 2 * (Real.log (4 / δ) / (2 * n))) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    calc
      Real.sqrt (Real.log (4 / δ) / (2 * n)) + Real.sqrt (Real.log (4 / δ) / (2 * n))
          = 2 * Real.sqrt (Real.log (4 / δ) / (2 * n)) := (two_mul _).symm
      _ = Real.sqrt (2 ^ 2 * (Real.log (4 / δ) / (2 * n))) := hmul
      _ = Real.sqrt (2 * Real.log (4 / δ) / n) := by
        congr 1
        field_simp
  linarith

end NearOptimalityDefs

section RankStabilityDefs

variable {𝒳 𝒴 𝒜 : Type*}

/-- Rank-sorting permutation $v_0, \dots, v_{N-1}$ of $\hat{\Delta}(X_0), \dots,
\hat{\Delta}(X_{N-1})$ in non-decreasing order. -/
def scoreSortPerm {N : ℕ} (s : Fin N → ℝ) : Equiv.Perm (Fin N) :=
  Tuple.sort s

theorem scoreSortPerm_def {N : ℕ} (s : Fin N → ℝ) :
    scoreSortPerm s = Tuple.sort s :=
  rfl

/-- Observation rank $q_i \in \{1, \dots, N\}$ such that
$\hat{\Delta}_i = \hat{\Delta}_{(q_i)}$. -/
def obsRank {N : ℕ} (s : Fin N → ℝ) (i : Fin N) : ℕ :=
  ((scoreSortPerm s).symm i : ℕ) + 1

theorem obsRank_def {N : ℕ} (s : Fin N → ℝ) (i : Fin N) :
    obsRank s i = ((scoreSortPerm s).symm i : ℕ) + 1 :=
  rfl

@[simp]
theorem one_le_obsRank {N : ℕ} (s : Fin N → ℝ) (i : Fin N) : 1 ≤ obsRank s i :=
  Nat.succ_pos _

@[simp]
theorem obsRank_le {N : ℕ} (s : Fin N → ℝ) (i : Fin N) : obsRank s i ≤ N :=
  ((scoreSortPerm s).symm i).isLt

@[simp]
theorem obsRank_injective {N : ℕ} (s : Fin N → ℝ) : Function.Injective (obsRank s) := by
  intro i₁ i₂ h
  simp only [obsRank] at h
  exact (scoreSortPerm s).symm.injective (Fin.ext (Nat.succ.inj h))

/-- Observation index $v_j \in \mathrm{Fin}\,N$ corresponding to rank $j \in \{1, \dots, N\}$. -/
def rankObs {N : ℕ} [NeZero N] (s : Fin N → ℝ) (j : ℕ) : Fin N :=
  scoreSortPerm s ⟨(j - 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩

theorem rankObs_def {N : ℕ} [NeZero N] (s : Fin N → ℝ) (j : ℕ) :
    rankObs s j = scoreSortPerm s ⟨(j - 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ :=
  rfl

@[simp, grind =]
theorem rankObs_obsRank {N : ℕ} [NeZero N] (s : Fin N → ℝ) (i : Fin N) :
    rankObs s (obsRank s i) = i := by
  rw [rankObs_def, obsRank_def]
  have hmod : (((scoreSortPerm s).symm i : ℕ) + 1 - 1) % N = ((scoreSortPerm s).symm i : ℕ) := by
    rw [Nat.add_sub_cancel]
    exact Nat.mod_eq_of_lt ((scoreSortPerm s).symm i).isLt
  have hfin : (⟨(((scoreSortPerm s).symm i : ℕ) + 1 - 1) % N,
      Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N) = (scoreSortPerm s).symm i :=
    Fin.ext hmod
  rw [hfin, Equiv.apply_symm_apply]

@[simp, grind =]
theorem obsRank_rankObs {N : ℕ} [NeZero N] (s : Fin N → ℝ) {j : ℕ}
    (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    obsRank s (rankObs s j) = j := by
  rw [obsRank_def, rankObs_def, Equiv.symm_apply_apply]
  dsimp only
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem lt_iff_obsRank_lt {N : ℕ} (s : Fin N → ℝ) (hs : Function.Injective s)
    (i₁ i₂ : Fin N) :
    s i₁ < s i₂ ↔ obsRank s i₁ < obsRank s i₂ := by
  have hstrict : StrictMono (s ∘ scoreSortPerm s) := Tuple.strictMono_comp_sort hs
  have hlt : ((scoreSortPerm s).symm i₁ : ℕ) < ((scoreSortPerm s).symm i₂ : ℕ) ↔
      (scoreSortPerm s).symm i₁ < (scoreSortPerm s).symm i₂ := Iff.rfl
  rw [obsRank_def, obsRank_def, Nat.add_lt_add_iff_right, hlt, ← hstrict.lt_iff_lt,
      Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Extended order statistics $\hat{\Delta}_{(j)} \in \overline{\mathcal{T}}$ for
$j \in \{0, \dots, N + 1\}$, with $\hat{\Delta}_{(0)} := 0$ and $\hat{\Delta}_{(N+1)} := \top$. -/
def extOrderStat {N : ℕ} [NeZero N] (s : Fin N → ℝ) (j : ℕ) : ExtThreshold :=
  if j = 0 then ExtThreshold.zero
  else if j ≤ N then ExtThreshold.ofReal (s (rankObs s j))
  else ⊤

theorem extOrderStat_def {N : ℕ} [NeZero N] (s : Fin N → ℝ) (j : ℕ) :
    extOrderStat s j =
      if j = 0 then ExtThreshold.zero
      else if j ≤ N then ExtThreshold.ofReal (s (rankObs s j))
      else ⊤ :=
  rfl

@[simp, grind =]
theorem extOrderStat_zero {N : ℕ} [NeZero N] (s : Fin N → ℝ) :
    extOrderStat s 0 = ExtThreshold.zero := by
  simp [extOrderStat_def]

@[simp, grind =]
theorem extOrderStat_top {N : ℕ} [NeZero N] (s : Fin N → ℝ) :
    extOrderStat s (N + 1) = ⊤ := by
  rw [extOrderStat_def]
  have h2 : ¬ N + 1 ≤ N := Nat.not_succ_le_self N
  simp [h2]

@[simp, grind =]
theorem extOrderStat_obsRank {N : ℕ} [NeZero N] (s : Fin N → ℝ) (i : Fin N) :
    extOrderStat s (obsRank s i) = ExtThreshold.ofReal (s i) := by
  rw [extOrderStat_def]
  have h1 : obsRank s i ≠ 0 := Nat.ne_of_gt (one_le_obsRank s i)
  have h2 : obsRank s i ≤ N := obsRank_le s i
  simp [h1, h2]

/-- Canonical rank index in $\{0, \dots, N + 1\}$ associated with any grid threshold
$\tau \in \mathcal{T}(X)$. -/
def gridRank {N : ℕ} (s : Fin N → ℝ) (τ : ExtThreshold) : ℕ :=
  @dite ℕ (τ = ⊤) (Classical.propDecidable _) (fun _ ↦ N + 1) fun _ ↦
    @dite ℕ (∃ i : Fin N, ExtThreshold.ofReal (s i) = τ) (Classical.propDecidable _)
      (fun h ↦ obsRank s (Classical.choose h)) fun _ ↦ 0

theorem gridRank_def {N : ℕ} (s : Fin N → ℝ) (τ : ExtThreshold) :
    gridRank s τ =
      @dite ℕ (τ = ⊤) (Classical.propDecidable _) (fun _ ↦ N + 1) fun _ ↦
        @dite ℕ (∃ i : Fin N, ExtThreshold.ofReal (s i) = τ) (Classical.propDecidable _)
          (fun h ↦ obsRank s (Classical.choose h)) fun _ ↦ 0 :=
  rfl

@[simp]
theorem gridRank_top {N : ℕ} (s : Fin N → ℝ) :
    gridRank s ⊤ = N + 1 := by
  simp [gridRank_def]

@[simp]
theorem gridRank_zero {N : ℕ} (s : Fin N → ℝ) (hs_pos : ∀ i : Fin N, 0 < s i)
    (hs_le : ∀ i : Fin N, s i ≤ 1) :
    gridRank s ExtThreshold.zero = 0 := by
  have hnot : ¬ ∃ i : Fin N, ExtThreshold.ofReal (s i) = ExtThreshold.zero := by
    rintro ⟨i, hi⟩
    rw [ExtThreshold.ofReal_eq_zero_iff (hs_pos i).le (hs_le i)] at hi
    exact (hs_pos i).ne' hi
  simp only [gridRank_def, ExtThreshold.zero_ne_top, hnot, ↓reduceDIte]

@[simp]
theorem gridRank_ofReal {N : ℕ} (s : Fin N → ℝ) (hs : Function.Injective s)
    (hs0 : ∀ i, 0 ≤ s i) (hs1 : ∀ i, s i ≤ 1) (i : Fin N) :
    gridRank s (ExtThreshold.ofReal (s i)) = obsRank s i := by
  have hex : ∃ k : Fin N, ExtThreshold.ofReal (s k) = ExtThreshold.ofReal (s i) := ⟨i, rfl⟩
  simp only [gridRank_def, ExtThreshold.ofReal_ne_top, hex, ↓reduceDIte]
  congr 1
  have hspec := Classical.choose_spec hex
  rw [ExtThreshold.ofReal_eq_ofReal_iff (hs0 _) (hs1 _) (hs0 i) (hs1 i)] at hspec
  exact hs hspec

/-- Augmented threshold rank $\hat{j}$. -/
def augRank (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)
    {N : ℕ} (X : Fin N → 𝒳) (Y : Fin N → 𝒴) (ε : ℝ) : ℕ :=
  gridRank (fun k ↦ ΔHat (X k)) (selectThreshold π₀ πHat ΔHat ℓ c X Y ε)

theorem augRank_def (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)
    {N : ℕ} (X : Fin N → 𝒳) (Y : Fin N → 𝒴) (ε : ℝ) :
    augRank π₀ πHat ΔHat ℓ c X Y ε =
      gridRank (fun k ↦ ΔHat (X k)) (selectThreshold π₀ πHat ΔHat ℓ c X Y ε) :=
  rfl

/-- Leave-one-out threshold rank $\hat{j}_{-i}$. -/
def looRank (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (ε : ℝ) (i : Fin (n + 1)) : ℕ :=
  gridRank (fun k ↦ ΔHat (X k))
    (selectThreshold π₀ πHat ΔHat ℓ c (X ∘ i.succAbove) (Y ∘ i.succAbove) ε)

theorem looRank_def (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (ε : ℝ) (i : Fin (n + 1)) :
    looRank π₀ πHat ΔHat ℓ c X Y ε i =
      gridRank (fun k ↦ ΔHat (X k))
        (selectThreshold π₀ πHat ΔHat ℓ c (X ∘ i.succAbove) (Y ∘ i.succAbove) ε) :=
  rfl

/-- Leave-one-out index set $\mathcal{J}_{-i} := \{0, \dots, N + 1\} \setminus \{q_i\}$. -/
def looIndexSet {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : Finset ℕ :=
  (Finset.Icc 0 (n + 2)).erase (obsRank s i)

theorem looIndexSet_def {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    looIndexSet s i = (Finset.Icc 0 (n + 2)).erase (obsRank s i) :=
  rfl

@[simp]
theorem mem_looIndexSet_iff {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (j : ℕ) :
    j ∈ looIndexSet s i ↔ j ≤ n + 2 ∧ j ≠ obsRank s i := by
  simp only [looIndexSet_def, Finset.mem_erase, Finset.mem_Icc, Nat.zero_le, true_and]
  exact and_comm

/-- Right-neighbor leave-one-out index
$\hat{j}_{-i}^+ := \min\{j \in \mathcal{J}_{-i} : j > \hat{j}_{-i}\}$. -/
def looNextRank (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (ε : ℝ) (i : Fin (n + 1)) : ℕ :=
  let s : Fin (n + 1) → ℝ := fun k ↦ ΔHat (X k)
  let jLoo := looRank π₀ πHat ΔHat ℓ c X Y ε i
  let S := (looIndexSet s i).filter (fun j ↦ jLoo < j)
  if h : S.Nonempty then S.min' h else n + 2

theorem looNextRank_def (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (ε : ℝ) (i : Fin (n + 1)) :
    looNextRank π₀ πHat ΔHat ℓ c X Y ε i =
      let s : Fin (n + 1) → ℝ := fun k ↦ ΔHat (X k)
      let jLoo := looRank π₀ πHat ΔHat ℓ c X Y ε i
      let S := (looIndexSet s i).filter (fun j ↦ jLoo < j)
      if h : S.Nonempty then S.min' h else n + 2 :=
  rfl

/-- Rank instability parameter $K := \max_{i \in [N]} |\hat{j}_{-i} - \hat{j}|$. -/
def rankInstability (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (ε : ℝ) : ℕ :=
  Finset.univ.sup (fun i : Fin (n + 1) ↦
    Int.natAbs ((looRank π₀ πHat ΔHat ℓ c X Y ε i : ℤ) -
      (augRank π₀ πHat ΔHat ℓ c X Y ε : ℤ)))

theorem rankInstability_def (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (ε : ℝ) :
    rankInstability π₀ πHat ΔHat ℓ c X Y ε =
      Finset.univ.sup (fun i : Fin (n + 1) ↦
        Int.natAbs ((looRank π₀ πHat ΔHat ℓ c X Y ε i : ℤ) -
          (augRank π₀ πHat ΔHat ℓ c X Y ε : ℤ))) :=
  rfl

theorem dist_looRank_augRank_le (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (ε : ℝ) (i : Fin (n + 1)) :
    Int.natAbs ((looRank π₀ πHat ΔHat ℓ c X Y ε i : ℤ) -
        (augRank π₀ πHat ΔHat ℓ c X Y ε : ℤ)) ≤
      rankInstability π₀ πHat ΔHat ℓ c X Y ε :=
  Finset.le_sup (f := fun k : Fin (n + 1) ↦
    Int.natAbs ((looRank π₀ πHat ΔHat ℓ c X Y ε k : ℤ) -
      (augRank π₀ πHat ΔHat ℓ c X Y ε : ℤ))) (Finset.mem_univ i)

/-- Baseline violation indicator $I^0(x, y) := \mathbf{1}\{\ell(\pi_0(x), y) \ge c\}$. -/
def baselineViolInd (π₀ : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (x : 𝒳) (y : 𝒴) : ℝ :=
  if c ≤ ℓ (π₀ x) y then 1 else 0

theorem baselineViolInd_def (π₀ : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (x : 𝒳) (y : 𝒴) :
    baselineViolInd π₀ ℓ c x y = if c ≤ ℓ (π₀ x) y then 1 else 0 :=
  rfl

/-- Fallback violation indicator $I^s(x, y) := \mathbf{1}\{\ell(\hat{\pi}_*(x), y) \ge c\}$. -/
def fallbackViolInd (πHat : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (x : 𝒳) (y : 𝒴) : ℝ :=
  if c ≤ ℓ (πHat x) y then 1 else 0

theorem fallbackViolInd_def (πHat : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (x : 𝒳) (y : 𝒴) :
    fallbackViolInd πHat ℓ c x y = if c ≤ ℓ (πHat x) y then 1 else 0 :=
  rfl

/-- Drift increment $W(x, y) := I^0(x, y) - I^s(x, y) \in \{-1, 0, 1\}$. -/
def driftVar (π₀ πHat : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (x : 𝒳) (y : 𝒴) : ℝ :=
  baselineViolInd π₀ ℓ c x y - fallbackViolInd πHat ℓ c x y

theorem driftVar_def (π₀ πHat : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (x : 𝒳) (y : 𝒴) :
    driftVar π₀ πHat ℓ c x y = baselineViolInd π₀ ℓ c x y - fallbackViolInd πHat ℓ c x y :=
  rfl

@[simp]
theorem abs_driftVar_le_one (π₀ πHat : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (x : 𝒳) (y : 𝒴) :
    |driftVar π₀ πHat ℓ c x y| ≤ 1 := by
  rw [driftVar_def, baselineViolInd_def, fallbackViolInd_def]
  split_ifs <;> norm_num

theorem violationLoss_eq_fallback_add_drift (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (τ : ExtThreshold) (x : 𝒳) (y : 𝒴) :
    violationLoss π₀ πHat ΔHat ℓ c τ x y =
      fallbackViolInd πHat ℓ c x y +
        if ExtThreshold.ofReal (ΔHat x) < τ then driftVar π₀ πHat ℓ c x y else 0 := by
  rw [violationLoss_def, postProcessPolicy_def, driftVar_def,
      baselineViolInd_def, fallbackViolInd_def]
  split_ifs <;> ring

/-- Augmented centered partial sum
$T_j := \sum_{t=1}^N (I_{(t)}^s - \varepsilon) +
\sum_{t=1}^N W_{(t)}\mathbf{1}\{t < j\} + (1 - \varepsilon)$. -/
def augPartialSum (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (j : ℕ) : ℝ :=
  let s : Fin (n + 1) → ℝ := fun k ↦ ΔHat (X k)
  let V := scoreSortPerm s
  (∑ m : Fin (n + 1), (fallbackViolInd πHat ℓ c (X (V m)) (Y (V m)) - ε)) +
    (∑ m : Fin (n + 1),
      if (m : ℕ) + 1 < j then driftVar π₀ πHat ℓ c (X (V m)) (Y (V m)) else 0) +
    (1 - ε)

theorem augPartialSum_def (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (j : ℕ) :
    augPartialSum π₀ πHat ΔHat ℓ c ε X Y j =
      let s : Fin (n + 1) → ℝ := fun k ↦ ΔHat (X k)
      let V := scoreSortPerm s
      (∑ m : Fin (n + 1), (fallbackViolInd πHat ℓ c (X (V m)) (Y (V m)) - ε)) +
        (∑ m : Fin (n + 1), if (m : ℕ) + 1 < j then
          driftVar π₀ πHat ℓ c (X (V m)) (Y (V m)) else 0) +
        (1 - ε) :=
  rfl

/-- Leave-one-out centered partial sum
$T_j^{-i} := T_j - (I_i^s - \varepsilon) - W_i \mathbf{1}\{q_i < j\}$. -/
def looPartialSum (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (i : Fin (n + 1)) (j : ℕ) : ℝ :=
  let s : Fin (n + 1) → ℝ := fun k ↦ ΔHat (X k)
  augPartialSum π₀ πHat ΔHat ℓ c ε X Y j -
    (fallbackViolInd πHat ℓ c (X i) (Y i) - ε) -
    (if obsRank s i < j then driftVar π₀ πHat ℓ c (X i) (Y i) else 0)

theorem looPartialSum_def (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (i : Fin (n + 1)) (j : ℕ) :
    looPartialSum π₀ πHat ΔHat ℓ c ε X Y i j =
      let s : Fin (n + 1) → ℝ := fun k ↦ ΔHat (X k)
      augPartialSum π₀ πHat ΔHat ℓ c ε X Y j -
        (fallbackViolInd πHat ℓ c (X i) (Y i) - ε) -
        (if obsRank s i < j then driftVar π₀ πHat ℓ c (X i) (Y i) else 0) :=
  rfl

/-- Suffix low-sum block length $M_{i_0}^{(b)}(n)$:
$\max\bigl(\{0\} \cup \{h \in [n] : \exists r \in \{i_0, \dots, n - h + 1\},\
\sum_{t=r}^{r+h-1} S_t \le b\}\bigr)$. -/
def lowSumBlockLength (S : ℕ → ℝ) (i₀ n : ℕ) (b : ℝ) : ℕ :=
  (insert 0 (@Finset.filter ℕ
    (fun h ↦ ∃ r : ℕ, i₀ ≤ r ∧ r + h - 1 ≤ n ∧
      (∑ t ∈ Finset.Icc r (r + h - 1), S t) ≤ b)
    (Classical.decPred _) (Finset.Icc 1 n))).max'
    (Finset.insert_nonempty 0 _)

theorem lowSumBlockLength_def (S : ℕ → ℝ) (i₀ n : ℕ) (b : ℝ) :
    lowSumBlockLength S i₀ n b =
      (insert 0 (@Finset.filter ℕ
        (fun h ↦ ∃ r : ℕ, i₀ ≤ r ∧ r + h - 1 ≤ n ∧
          (∑ t ∈ Finset.Icc r (r + h - 1), S t) ≤ b)
        (Classical.decPred _) (Finset.Icc 1 n))).max'
        (Finset.insert_nonempty 0 _) :=
  rfl

@[simp]
theorem lowSumBlockLength_le (S : ℕ → ℝ) (i₀ n : ℕ) (b : ℝ) :
    lowSumBlockLength S i₀ n b ≤ n := by
  classical
  rw [lowSumBlockLength_def, Finset.max'_le_iff]
  intro h hh
  rcases Finset.mem_insert.mp hh with rfl | hh'
  · exact Nat.zero_le n
  · exact (Finset.mem_Icc.mp (Finset.filter_subset _ _ hh')).2

theorem le_lowSumBlockLength_of_block (S : ℕ → ℝ) {i₀ n h r : ℕ} {b : ℝ}
    (hh1 : 1 ≤ h) (hhn : h ≤ n) (hir : i₀ ≤ r) (hrn : r + h - 1 ≤ n)
    (hsum : (∑ t ∈ Finset.Icc r (r + h - 1), S t) ≤ b) :
    h ≤ lowSumBlockLength S i₀ n b := by
  classical
  rw [lowSumBlockLength_def]
  refine Finset.le_max' _ h (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ?_))
  exact ⟨Finset.mem_Icc.mpr ⟨hh1, hhn⟩, ⟨r, hir, hrn, hsum⟩⟩

end RankStabilityDefs

end

end Papers.arxiv_2605_06479
