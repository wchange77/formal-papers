module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikos G. Evgenidis, Nikos A. Mitsiou,
   Sotiris A. Tegos, Panagiotis D. Diamantoulakis, George K. Karagiannidis, "Split Learning in
   Computer Vision for Semantic Segmentation Delay Minimization", arXiv:2412.14272 (v1),
   https://arxiv.org/abs/2412.14272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.WithBot
public import Papers.arxiv_2412_14272.ParallelProcessing

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Closed-Form Fixed-Bandwidth Parallel Allocation and Lemma 1 (`arXiv:2412.14272`)

Formalization of the fixed-bandwidth parallel-processing optimization problem `(P2)`, equalizing
server-frequency reduction (`Eqs. (5)–(6)`), Lemma 1
(`\label{lem:solFeas}`, `Eqs. (7)–(9)`), global `(P2)` optimality, `(P1)` vs. `(P2)` dominance,
and `Table IV` `sampleENetDevice` witnesses from Section IV-A of
Nikos G. Evgenidis, Nikos A. Mitsiou, Sotiris A. Tegos, Panagiotis D. Diamantoulakis, and
George K. Karagiannidis, *"Split Learning in Computer Vision for Semantic Segmentation Delay
Minimization"* (`arXiv:2412.14272v1`).

## Main declarations

- **Closed-Form Equalization & Asymptote Theory (`Eqs. (5)–(9)`)**: `activeServerDevices`
  ($\mathcal{F}$), `delayDiff` ($\Delta c_{m,k}$), `equalizingFreq` ($g_k$), `equalCons_iff`,
  `inferenceDelay_equalizingFreq`, `closedFormServerSum` ($q$), `strictLaterServerDevices`,
  `asymptoteBound` ($f_b \in \mathrm{WithTop}\,\mathbb{R}$), `closedForm_denom_pos`,
  `closedForm_validity_eq_ratio`.
- **Lemma 1 & Global `(P2)` Optimality**:
  `lemma1_closedForm_solFeas_of_strictGap`, `lemma1_closedForm_solFeas_of_tie`,
  `lemma1_closedForm_solFeas`, `closedForm_feasible_and_optimal`,
  `exists_closedForm_p2FixedCutOptimal`, `exists_isP2Optimal`, `exists_isP2Optimal_matrix`,
  `p1Optimal_le_p2Optimal`.
- **Tie Discrepancy Counterexample & Asymmetric Witness (`Table IV`)**:
  `erratum_lem1_tie_no_finite_asymptote`, `sampleENet_asymmetric_lemma1`.

## Source correspondence & errata (`main.tex` lines 277–335, `arXiv:2412.14272v1`)

- In Lemma 1, `Eq. (7)` defines
  $f_b = \min_{k \in \mathcal{F}, k \neq m} (-F_m / \Delta c_{m,k})$ and line 322 asserts
  $\lim_{x \to f_b^-} q(x) = \infty$. When $|\mathcal{F}| = 1$ or $C_k = C_m$ for all
  $k \in \mathcal{F}$, $\Delta c_{m,k} = 0$ and $q(x) = (x / F_m)\sum_{k \in \mathcal{F}} F_k$ has
  no finite vertical asymptote (`erratum_lem1_tie_no_finite_asymptote`). Filtering to
  `strictLaterServerDevices` ($C_m < C_k$) with `asymptoteBound : WithTop ℝ` (`⊤` when empty)
  repairs Lemma 1 in all regimes (`lemma1_closedForm_solFeas`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2412_14272

open Set Filter Topology Real

/-! ### Closed-Form Fixed-Bandwidth Theory and Lemma 1 (`lem:solFeas`) -/

section ClosedFormFixedBandwidth

/-- Active server devices `ℱ = {k | F k ≠ 0}` requiring central-server computation. -/
noncomputable def activeServerDevices {K : ℕ} (F : Fin K → ℝ) : Finset (Fin K) :=
  Finset.univ.filter fun k ↦ F k ≠ 0
theorem activeServerDevices_def {K : ℕ} (F : Fin K → ℝ) :
    activeServerDevices F = Finset.univ.filter fun k ↦ F k ≠ 0 := by rfl
@[simp, grind =] theorem mem_activeServerDevices {K : ℕ} (F : Fin K → ℝ) (k : Fin K) :
    k ∈ activeServerDevices F ↔ F k ≠ 0 := by simp [activeServerDevices_def]

/-- Local-plus-transmission delay difference `Δc_{m,k} = C_m - C_k` (`Eq. (5)`). -/
def delayDiff {K : ℕ} (C : Fin K → ℝ) (m k : Fin K) : ℝ := C m - C k
theorem delayDiff_def {K : ℕ} (C : Fin K → ℝ) (m k : Fin K) :
    delayDiff C m k = C m - C k := by rfl
@[simp, grind =] theorem delayDiff_apply {K : ℕ} (C : Fin K → ℝ) (m k : Fin K) :
    delayDiff C m k = C m - C k := by rfl
theorem delayDiff_self {K : ℕ} (C : Fin K → ℝ) (m : Fin K) : delayDiff C m m = 0 := sub_self _

/-- Closed-form equalizing server frequency `g_k(x) = x F_k / (F_m + x Δc_{m,k})` (`Eq. (5)`). -/
noncomputable def equalizingFreq {K : ℕ} (C F : Fin K → ℝ) (m : Fin K) (x : ℝ) (k : Fin K) :
    ℝ := x * F k / (F m + x * delayDiff C m k)
theorem equalizingFreq_def {K : ℕ} (C F : Fin K → ℝ) (m : Fin K) (x : ℝ) (k : Fin K) :
    equalizingFreq C F m x k = x * F k / (F m + x * delayDiff C m k) := by rfl
@[simp, grind =] theorem equalizingFreq_apply {K : ℕ} (C F : Fin K → ℝ) (m : Fin K) (x : ℝ)
    (k : Fin K) : equalizingFreq C F m x k = x * F k / (F m + x * delayDiff C m k) := by rfl
theorem equalizingFreq_zero {K : ℕ} (C F : Fin K → ℝ) (m k : Fin K) :
    equalizingFreq C F m 0 k = 0 := by simp

theorem equalizingFreq_of_not_mem {K : ℕ} (C F : Fin K → ℝ) (m : Fin K) (x : ℝ) {k : Fin K}
    (hk : k ∉ activeServerDevices F) : equalizingFreq C F m x k = 0 := by
  have hFk : F k = 0 := by simpa using hk
  simp [equalizingFreq_apply, hFk]

theorem equalizingFreq_self {K : ℕ} (C F : Fin K → ℝ) {m : Fin K} (x : ℝ) (hm : F m ≠ 0) :
    equalizingFreq C F m x m = x := by
  simp only [equalizingFreq_apply, delayDiff_self, mul_zero, add_zero]
  exact mul_div_cancel_right₀ x hm

theorem equalizingFreq_sub_equalizingFreq {K : ℕ} (C F : Fin K → ℝ) (m k : Fin K) {x y : ℝ}
    (hxden : F m + x * delayDiff C m k ≠ 0) (hyden : F m + y * delayDiff C m k ≠ 0) :
    equalizingFreq C F m y k - equalizingFreq C F m x k =
      (y - x) * F k * F m / ((F m + x * delayDiff C m k) * (F m + y * delayDiff C m k)) := by
  rw [equalizingFreq_apply, equalizingFreq_apply, div_sub_div _ _ hyden hxden]; congr 1 <;> ring

/-- Exact equivalence of delay equalization (`Eq. (5)`): for `x ≠ 0` and
`F k ≠ 0`, nonzero `fSk` equates `C_k + F_k / f_{k,s}` to `C_m + F_m / x` iff the denominator
`F_m + x Δc_{m,k}` is nonzero and `fSk = equalizingFreq C F m x k`. -/
theorem equalCons_iff {K : ℕ} {C F : Fin K → ℝ} {m k : Fin K} {x fSk : ℝ}
    (hx : x ≠ 0) (hFk : F k ≠ 0) :
    (fSk ≠ 0 ∧ C k + F k / fSk = C m + F m / x) ↔
      (F m + x * delayDiff C m k ≠ 0 ∧ fSk = equalizingFreq C F m x k) := by
  refine ⟨fun ⟨hfSk, heq⟩ ↦ ?_, fun ⟨hden, hfEq⟩ ↦ ?_⟩
  · have hmul : x * F k = fSk * (F m + x * delayDiff C m k) := by
      have hsub : F k / fSk = (F m + x * (C m - C k)) / x := by
        rw [add_div, mul_div_cancel_left₀ _ hx]; linarith
      rw [div_eq_div_iff hfSk hx] at hsub
      rw [delayDiff_apply]; linear_combination hsub
    have hden : F m + x * delayDiff C m k ≠ 0 := fun h0 ↦
      mul_ne_zero hx hFk (by rw [hmul, h0, mul_zero])
    exact ⟨hden, by rw [equalizingFreq_apply, eq_div_iff hden, hmul]⟩
  · subst hfEq
    refine ⟨div_ne_zero (mul_ne_zero hx hFk) hden, ?_⟩
    rw [equalizingFreq_apply, div_div_eq_mul_div, mul_comm x (F k),
      mul_div_mul_left _ _ hFk, delayDiff_apply]
    field_simp [hx]; ring

/-- Equalization identity (`Eq. (5)`): when `x ≠ 0`, `F k ≠ 0`, and `F_m + x Δc_{m,k} ≠ 0`,
`equalizingFreq C F m x k` is nonzero and equates device `k`'s delay to device `m`'s delay. -/
theorem inferenceDelay_equalizingFreq {K : ℕ} {C F : Fin K → ℝ} {m k : Fin K} {x : ℝ}
    (hx : x ≠ 0) (hFk : F k ≠ 0) (hden : F m + x * delayDiff C m k ≠ 0) :
    equalizingFreq C F m x k ≠ 0 ∧ C k + F k / equalizingFreq C F m x k = C m + F m / x :=
  (equalCons_iff hx hFk).mpr ⟨hden, rfl⟩

/-- Total closed-form server frequency sum `q(x) = x + ∑_{k ∈ ℱ \ {m}} g_k(x)` (`Eqs. (6), (8)`). -/
noncomputable def closedFormServerSum {K : ℕ} (C F : Fin K → ℝ) (m : Fin K) (x : ℝ) : ℝ :=
  x + ∑ k ∈ (activeServerDevices F).erase m, equalizingFreq C F m x k
theorem closedFormServerSum_def {K : ℕ} (C F : Fin K → ℝ) (m : Fin K) (x : ℝ) :
    closedFormServerSum C F m x =
      x + ∑ k ∈ (activeServerDevices F).erase m, equalizingFreq C F m x k := by rfl
@[simp, grind =] theorem closedFormServerSum_apply {K : ℕ} (C F : Fin K → ℝ) (m : Fin K)
    (x : ℝ) : closedFormServerSum C F m x =
      x + ∑ k ∈ (activeServerDevices F).erase m, equalizingFreq C F m x k := by rfl
theorem closedFormServerSum_zero {K : ℕ} (C F : Fin K → ℝ) (m : Fin K) :
    closedFormServerSum C F m 0 = 0 := by simp

theorem closedFormServerSum_eq_sum_univ {K : ℕ} (C F : Fin K → ℝ) {m : Fin K}
    (hm : m ∈ activeServerDevices F) (x : ℝ) :
    closedFormServerSum C F m x = ∑ k : Fin K, equalizingFreq C F m x k := by
  have hmF : F m ≠ 0 := (mem_activeServerDevices F m).mp hm
  have h1 : closedFormServerSum C F m x =
      ∑ k ∈ activeServerDevices F, equalizingFreq C F m x k := by
    rw [closedFormServerSum_apply]; nth_rw 1 [← equalizingFreq_self C F x hmF]
    exact Finset.add_sum_erase (activeServerDevices F) (equalizingFreq C F m x) hm
  rw [h1]
  exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ equalizingFreq_of_not_mem C F m x hk

/-- Active server devices with strictly larger local-plus-transmission delay (`C m < C k`). -/
noncomputable def strictLaterServerDevices {K : ℕ} (C F : Fin K → ℝ) (m : Fin K) :
    Finset (Fin K) := (activeServerDevices F).filter fun k ↦ C m < C k
theorem strictLaterServerDevices_def {K : ℕ} (C F : Fin K → ℝ) (m : Fin K) :
    strictLaterServerDevices C F m = (activeServerDevices F).filter fun k ↦ C m < C k := by rfl
@[simp, grind =] theorem mem_strictLaterServerDevices {K : ℕ} (C F : Fin K → ℝ) (m k : Fin K) :
    k ∈ strictLaterServerDevices C F m ↔ k ∈ activeServerDevices F ∧ C m < C k := by
  simp [strictLaterServerDevices_def]

/-- Extended asymptote bound `f_b ∈ WithTop ℝ`: equals `min_{k ∈ ℱ, C m < C k} (-F_m / Δc_{m,k})`
when `strictLaterServerDevices C F m` is nonempty, and `⊤` (`+∞`) when `C k = C m` on `ℱ`. -/
noncomputable def asymptoteBound {K : ℕ} (C F : Fin K → ℝ) (m : Fin K) : WithTop ℝ :=
  if h : (strictLaterServerDevices C F m).Nonempty then
    (↑((strictLaterServerDevices C F m).inf' h fun k ↦ -F m / delayDiff C m k) : WithTop ℝ)
  else ⊤
theorem asymptoteBound_def {K : ℕ} (C F : Fin K → ℝ) (m : Fin K) :
    asymptoteBound C F m = if h : (strictLaterServerDevices C F m).Nonempty then
      (↑((strictLaterServerDevices C F m).inf' h fun k ↦ -F m / delayDiff C m k) : WithTop ℝ)
    else ⊤ := by rfl

theorem asymptoteBound_eq_coe {K : ℕ} (C F : Fin K → ℝ) (m : Fin K)
    (h : (strictLaterServerDevices C F m).Nonempty) :
    asymptoteBound C F m =
      (↑((strictLaterServerDevices C F m).inf' h fun k ↦ -F m / delayDiff C m k) : WithTop ℝ) :=
  by simp only [asymptoteBound_def, h, ↓reduceDIte]

theorem asymptoteBound_eq_top {K : ℕ} (C F : Fin K → ℝ) (m : Fin K)
    (h : strictLaterServerDevices C F m = ∅) : asymptoteBound C F m = ⊤ := by
  rw [asymptoteBound_def, dite_eq_right_iff]; intro hpos; simp [h] at hpos

theorem asymptoteBound_pos {K : ℕ} {C F : Fin K → ℝ} {m : Fin K}
    (hFm : 0 < F m) : (0 : WithTop ℝ) < asymptoteBound C F m := by
  by_cases h : (strictLaterServerDevices C F m).Nonempty
  · rw [asymptoteBound_eq_coe C F m h]; change ((0 : ℝ) : WithTop ℝ) < _
    rw [WithTop.coe_lt_coe, Finset.lt_inf'_iff]; intro k hk
    exact div_pos_of_neg_of_neg (neg_neg_of_pos hFm)
      (sub_neg.mpr ((mem_strictLaterServerDevices C F m k).mp hk).2)
  · rw [asymptoteBound_eq_top C F m (Finset.not_nonempty_iff_eq_empty.mp h)]
    exact WithTop.coe_lt_top (0 : ℝ)

/-- Strict denominator positivity (`Eq. (9)` repaired strictly for `x < f_b`). -/
theorem closedForm_denom_pos {K : ℕ} {C F : Fin K → ℝ} {m : Fin K}
    (hm_mem : m ∈ activeServerDevices F) (hm_min : ∀ k ∈ activeServerDevices F, C m ≤ C k)
    (hF : ∀ k, 0 ≤ F k) {x : ℝ} (hxb : (x : WithTop ℝ) < asymptoteBound C F m) :
    ∀ k ∈ activeServerDevices F, 0 < F m + x * delayDiff C m k := by
  have hFm : 0 < F m := lt_of_le_of_ne (hF m) ((mem_activeServerDevices F m).mp hm_mem).symm
  intro k hk; rcases (hm_min k hk).eq_or_lt with hEq | hlt
  · simp [delayDiff_apply, hEq, hFm]
  · have hstrict : (strictLaterServerDevices C F m).Nonempty :=
      ⟨k, (mem_strictLaterServerDevices C F m k).mpr ⟨hk, hlt⟩⟩
    rw [asymptoteBound_eq_coe C F m hstrict, WithTop.coe_lt_coe] at hxb
    have hle := Finset.inf'_le (fun j ↦ -F m / delayDiff C m j)
      ((mem_strictLaterServerDevices C F m k).mpr ⟨hk, hlt⟩)
    have hrew : -F m / delayDiff C m k = F m / (C k - C m) := by
      rw [delayDiff_apply, ← neg_sub (C k) (C m), div_neg, neg_div, neg_neg]
    have hmul : x * (C k - C m) < F m := (lt_div_iff₀ (sub_pos.mpr hlt)).mp (by linarith)
    rw [delayDiff_apply]; linarith

/-- Algebraic validity identity of `Eq. (9)` (`\label{eq:validity}`, `main.tex` lines 325–331):
when `strictLaterServerDevices C F m` is nonempty, `f_b = F_m / max_j |Δc_{m,j}|` and
`F_m + x_0 Δc_{m,k} ≥ F_m + f_b Δc_{m,k} = F_m (1 - |Δc_{m,k}| / max_j |Δc_{m,j}|) ≥ 0`. -/
theorem closedForm_validity_eq_ratio {K : ℕ} {C F : Fin K → ℝ} {m : Fin K}
    (hm_mem : m ∈ activeServerDevices F) (hm_min : ∀ k ∈ activeServerDevices F, C m ≤ C k)
    (hF : ∀ k, 0 ≤ F k) (hstrict : (strictLaterServerDevices C F m).Nonempty) :
    let fb := (strictLaterServerDevices C F m).inf' hstrict fun k ↦ -F m / delayDiff C m k
    let cMax := (strictLaterServerDevices C F m).sup' hstrict fun j ↦ |delayDiff C m j|
    0 < cMax ∧ fb = F m / cMax ∧
      (∀ k ∈ activeServerDevices F,
        F m + fb * delayDiff C m k = F m * (1 - |delayDiff C m k| / cMax) ∧
        0 ≤ F m * (1 - |delayDiff C m k| / cMax)) ∧
      ∀ x₀ ≤ fb, ∀ k ∈ activeServerDevices F,
        F m + fb * delayDiff C m k ≤ F m + x₀ * delayDiff C m k := by
  intro fb cMax
  have hFm : 0 < F m := lt_of_le_of_ne (hF m) ((mem_activeServerDevices F m).mp hm_mem).symm
  have ⟨j₀, hj₀⟩ := hstrict
  have hj₀_lt := ((mem_strictLaterServerDevices C F m j₀).mp hj₀).2
  have hcMax_pos : 0 < cMax := (abs_pos.mpr (sub_ne_zero.mpr hj₀_lt.ne)).trans_le
    (Finset.le_sup' (fun j ↦ |delayDiff C m j|) hj₀)
  have hterm_eq : ∀ j ∈ strictLaterServerDevices C F m,
      -F m / delayDiff C m j = F m / |delayDiff C m j| := fun j hj ↦ by
    have hlt := ((mem_strictLaterServerDevices C F m j).mp hj).2
    rw [delayDiff_apply, abs_of_neg (sub_neg.mpr hlt), neg_sub,
      ← neg_sub (C j) (C m), div_neg, neg_div, neg_neg]
  have hfb_eq : fb = F m / cMax := by
    refine le_antisymm ?_ (Finset.le_inf' hstrict _ fun j hj ↦ ?_)
    · obtain ⟨jstar, hjstar_mem, hjstar_eq⟩ :=
        Finset.exists_mem_eq_sup' hstrict fun j ↦ |delayDiff C m j|
      calc fb ≤ -F m / delayDiff C m jstar := Finset.inf'_le _ hjstar_mem
        _ = F m / |delayDiff C m jstar| := hterm_eq jstar hjstar_mem
        _ = F m / cMax := by dsimp only [cMax]; rw [hjstar_eq]
    · have hj_lt := ((mem_strictLaterServerDevices C F m j).mp hj).2
      rw [hterm_eq j hj]
      exact div_le_div_of_nonneg_left hFm.le (abs_pos.mpr (sub_ne_zero.mpr hj_lt.ne))
        (Finset.le_sup' (fun i ↦ |delayDiff C m i|) hj)
  refine ⟨hcMax_pos, hfb_eq, fun k hk ↦ ?_, fun x₀ hx₀ k hk ↦ ?_⟩
  · have hdiff_le : delayDiff C m k ≤ 0 := sub_nonpos.mpr (hm_min k hk)
    have habs : delayDiff C m k = -|delayDiff C m k| := by rw [abs_of_nonpos hdiff_le, neg_neg]
    have hid : F m + fb * delayDiff C m k = F m * (1 - |delayDiff C m k| / cMax) := by
      nth_rw 1 [habs]; rw [hfb_eq]; ring
    have habs_le : |delayDiff C m k| ≤ cMax := by
      rcases (hm_min k hk).eq_or_lt with hEq | hlt
      · simp [delayDiff_apply, hEq, hcMax_pos.le]
      · exact Finset.le_sup' (fun j ↦ |delayDiff C m j|)
          ((mem_strictLaterServerDevices C F m k).mpr ⟨hk, hlt⟩)
    exact ⟨hid, mul_nonneg hFm.le (sub_nonneg.mpr ((div_le_one hcMax_pos).mpr habs_le))⟩
  · exact add_le_add_right (mul_le_mul_of_nonpos_right hx₀ (sub_nonpos.mpr (hm_min k hk))) _

theorem strictMonoOn_closedFormServerSum {K : ℕ} {C F : Fin K → ℝ} {m : Fin K}
    (hm_mem : m ∈ activeServerDevices F) (hm_min : ∀ k ∈ activeServerDevices F, C m ≤ C k)
    (hF : ∀ k, 0 ≤ F k) :
    StrictMonoOn (closedFormServerSum C F m)
      {x : ℝ | 0 ≤ x ∧ (x : WithTop ℝ) < asymptoteBound C F m} := by
  have hFm : 0 < F m := lt_of_le_of_ne (hF m) ((mem_activeServerDevices F m).mp hm_mem).symm
  intro x hx y hy hxy; rw [closedFormServerSum_apply, closedFormServerSum_apply]
  have hsum : ∑ k ∈ (activeServerDevices F).erase m, equalizingFreq C F m x k ≤
      ∑ k ∈ (activeServerDevices F).erase m, equalizingFreq C F m y k := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkF := Finset.mem_of_mem_erase hk
    have hFk : 0 < F k := lt_of_le_of_ne (hF k) ((mem_activeServerDevices F k).mp hkF).symm
    have hxden := closedForm_denom_pos hm_mem hm_min hF hx.2 k hkF
    have hyden := closedForm_denom_pos hm_mem hm_min hF hy.2 k hkF
    have hdiff_pos : 0 < equalizingFreq C F m y k - equalizingFreq C F m x k := by
      rw [equalizingFreq_sub_equalizingFreq C F m k hxden.ne' hyden.ne']
      exact div_pos (mul_pos (mul_pos (sub_pos.mpr hxy) hFk) hFm) (mul_pos hxden hyden)
    linarith
  linarith

private lemma continuousOn_sum_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} {t : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem continuousOn_closedFormServerSum {K : ℕ} {C F : Fin K → ℝ} {m : Fin K}
    (hm_mem : m ∈ activeServerDevices F) (hm_min : ∀ k ∈ activeServerDevices F, C m ≤ C k)
    (hF : ∀ k, 0 ≤ F k) :
    ContinuousOn (closedFormServerSum C F m)
      {x : ℝ | 0 ≤ x ∧ (x : WithTop ℝ) < asymptoteBound C F m} := by
  rw [show closedFormServerSum C F m = fun x ↦
      x + ∑ k ∈ (activeServerDevices F).erase m, equalizingFreq C F m x k from
    funext fun x ↦ closedFormServerSum_apply C F m x]
  refine continuousOn_id.add (continuousOn_sum_finset _ fun k hk ↦ ?_)
  exact (continuousOn_id.mul continuousOn_const).div
    (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
    fun x hx ↦ (closedForm_denom_pos hm_mem hm_min hF hx.2 k (Finset.mem_of_mem_erase hk)).ne'

theorem tendsto_closedFormServerSum_asymptote_of_strictGap {K : ℕ} {C F : Fin K → ℝ} {m : Fin K}
    (hm_mem : m ∈ activeServerDevices F) (hm_min : ∀ k ∈ activeServerDevices F, C m ≤ C k)
    (hF : ∀ k, 0 ≤ F k) (hstrict : (strictLaterServerDevices C F m).Nonempty) :
    let fb := (strictLaterServerDevices C F m).inf' hstrict fun k ↦ -F m / delayDiff C m k
    Tendsto (closedFormServerSum C F m) (𝓝[<] fb) atTop := by
  intro fb
  obtain ⟨kstar, hkstar_mem, hkstar_eq⟩ :=
    Finset.exists_mem_eq_inf' hstrict fun k ↦ -F m / delayDiff C m k
  obtain ⟨hkstar_F, hkstar_lt⟩ := (mem_strictLaterServerDevices C F m kstar).mp hkstar_mem
  have hkne : kstar ≠ m := fun h ↦ (h ▸ hkstar_lt).false
  have hFm : 0 < F m := lt_of_le_of_ne (hF m) ((mem_activeServerDevices F m).mp hm_mem).symm
  have hFkstar := lt_of_le_of_ne (hF kstar) ((mem_activeServerDevices F kstar).mp hkstar_F).symm
  have hfb_pos : 0 < fb := by
    have hlt := asymptoteBound_pos hFm (C := C)
    rw [asymptoteBound_eq_coe C F m hstrict] at hlt; exact WithTop.coe_lt_coe.mp hlt
  have hgk_tend : Tendsto (equalizingFreq C F m · kstar) (𝓝[<] fb) atTop := by
    have hFm_eq : F m = fb * (C kstar - C m) := by
      have hrew : -F m / delayDiff C m kstar = F m / (C kstar - C m) := by
        rw [delayDiff_apply, ← neg_sub (C kstar) (C m), div_neg, neg_div, neg_neg]
      exact ((eq_div_iff (sub_pos.mpr hkstar_lt).ne').mp (hkstar_eq.trans hrew)).symm
    have hnum_tend : Tendsto (fun x ↦ x * F kstar) (𝓝[<] fb) (𝓝 (fb * F kstar)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul tendsto_const_nhds
    have hpos_tend : Tendsto (fun x ↦ (fb - x) * (C kstar - C m)) (𝓝[<] fb) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
      · have heq : Tendsto (fun x ↦ (fb - x) * (C kstar - C m)) (𝓝[<] fb)
            (𝓝 ((fb - fb) * (C kstar - C m))) :=
          ((tendsto_const_nhds (x := fb)).sub
            (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).mul tendsto_const_nhds
        simpa using heq
      · filter_upwards [self_mem_nhdsWithin] with x (hx : x < fb)
        exact mul_pos (sub_pos.mpr hx) (sub_pos.mpr hkstar_lt)
    have hden_tend : Tendsto (fun x ↦ (F m + x * delayDiff C m kstar)⁻¹) (𝓝[<] fb) atTop :=
      (tendsto_inv_nhdsGT_zero.comp hpos_tend).congr fun x ↦ by
        simp only [Function.comp_apply, delayDiff_apply]; congr 1; rw [hFm_eq]; ring
    exact (hnum_tend.pos_mul_atTop (mul_pos hfb_pos hFkstar) hden_tend).congr fun x ↦ by
      simp [equalizingFreq_apply, div_eq_mul_inv]
  refine tendsto_atTop_mono' _ ?_ hgk_tend
  filter_upwards [Ioo_mem_nhdsLT hfb_pos] with x ⟨hx0, hxfb⟩
  have hxb : (x : WithTop ℝ) < asymptoteBound C F m := by
    rw [asymptoteBound_eq_coe C F m hstrict, WithTop.coe_lt_coe]; exact hxfb
  have hle_sum := Finset.single_le_sum (f := equalizingFreq C F m x) (fun k hk ↦ by
    rw [equalizingFreq_apply]; exact div_nonneg (mul_nonneg hx0.le (hF k))
      (closedForm_denom_pos hm_mem hm_min hF hxb k (Finset.mem_of_mem_erase hk)).le)
    (Finset.mem_erase.mpr ⟨hkne, hkstar_F⟩)
  rw [closedFormServerSum_apply]; linarith

theorem closedFormServerSum_of_tie {K : ℕ} {C F : Fin K → ℝ} {m : Fin K}
    (hm_mem : m ∈ activeServerDevices F) (hm_min : ∀ k ∈ activeServerDevices F, C m ≤ C k)
    (htie : strictLaterServerDevices C F m = ∅) (x : ℝ) :
    closedFormServerSum C F m x = (x / F m) * ∑ k ∈ activeServerDevices F, F k := by
  have hall : ∀ k ∈ activeServerDevices F, C k = C m := fun k hk ↦ by
    have hnot : k ∉ strictLaterServerDevices C F m := by simp [htie]
    exact le_antisymm (not_lt.mp fun hlt ↦ hnot ((mem_strictLaterServerDevices C F m k).mpr
      ⟨hk, hlt⟩)) (hm_min k hk)
  have hmF : F m ≠ 0 := (mem_activeServerDevices F m).mp hm_mem
  rw [closedFormServerSum_apply]; nth_rw 1 [← equalizingFreq_self C F x hmF]
  rw [Finset.add_sum_erase (activeServerDevices F) (equalizingFreq C F m x) hm_mem]
  calc ∑ k ∈ activeServerDevices F, equalizingFreq C F m x k
      = ∑ k ∈ activeServerDevices F, (x / F m) * F k := Finset.sum_congr rfl fun k hk ↦ by
          simp only [equalizingFreq_apply, delayDiff_apply, hall k hk, sub_self, mul_zero,
            add_zero]; ring
    _ = (x / F m) * ∑ k ∈ activeServerDevices F, F k := (Finset.mul_sum _ _ _).symm

/-- Lemma 1 (`lem:solFeas`), strict-gap regime: finite `f_b > 0`, unique root `x₀ ∈ (0, f_b)`,
and the `Eq. (9)` validity inequality `0 ≤ F_m + f_b Δc_{m,k}` for `k ∈ ℱ`. -/
theorem lemma1_closedForm_solFeas_of_strictGap {K : ℕ} {C F : Fin K → ℝ} {m : Fin K}
    {fMax : ℝ} (hm_mem : m ∈ activeServerDevices F)
    (hm_min : ∀ k ∈ activeServerDevices F, C m ≤ C k)
    (hF : ∀ k, 0 ≤ F k) (hfMax : 0 < fMax)
    (hstrict : (strictLaterServerDevices C F m).Nonempty) :
    let fb := (strictLaterServerDevices C F m).inf' hstrict fun k ↦ -F m / delayDiff C m k
    0 < fb ∧ (∀ k ∈ activeServerDevices F, 0 ≤ F m + fb * delayDiff C m k) ∧
      ∃! x₀ : ℝ, x₀ ∈ Set.Ioo 0 fb ∧ closedFormServerSum C F m x₀ = fMax := by
  intro fb
  have hFm : 0 < F m := lt_of_le_of_ne (hF m) ((mem_activeServerDevices F m).mp hm_mem).symm
  have hfb_pos : 0 < fb := by
    have hlt := asymptoteBound_pos hFm (C := C)
    rw [asymptoteBound_eq_coe C F m hstrict] at hlt; exact WithTop.coe_lt_coe.mp hlt
  have hval := closedForm_validity_eq_ratio hm_mem hm_min hF hstrict
  have hfb_nn : ∀ k ∈ activeServerDevices F, 0 ≤ F m + fb * delayDiff C m k := fun k hk ↦ by
    rw [(hval.2.2.1 k hk).1]; exact (hval.2.2.1 k hk).2
  obtain ⟨x₁, hx₁_val, hx₁_pos, hx₁_lt⟩ :=
    (((tendsto_closedFormServerSum_asymptote_of_strictGap hm_mem hm_min hF hstrict).eventually
      (eventually_gt_atTop fMax)).and (Ioo_mem_nhdsLT hfb_pos)).exists
  have hcont : ContinuousOn (closedFormServerSum C F m) (Set.Icc 0 x₁) :=
    (continuousOn_closedFormServerSum hm_mem hm_min hF).mono fun x hx ↦ ⟨hx.1, by
      rw [asymptoteBound_eq_coe C F m hstrict, WithTop.coe_lt_coe]; exact hx.2.trans_lt hx₁_lt⟩
  obtain ⟨x₀, ⟨hx₀_pos, hx₀_lt⟩, hx₀_eq⟩ := intermediate_value_Ioo hx₁_pos.le hcont
    (by rw [closedFormServerSum_zero]; exact ⟨hfMax, hx₁_val⟩)
  refine ⟨hfb_pos, hfb_nn, x₀, ⟨⟨hx₀_pos, hx₀_lt.trans hx₁_lt⟩, hx₀_eq⟩,
    fun y ⟨⟨hy_pos, hy_lt⟩, hy_eq⟩ ↦ ?_⟩
  refine (strictMonoOn_closedFormServerSum hm_mem hm_min hF).injOn ⟨hy_pos.le, ?_⟩
    ⟨hx₀_pos.le, ?_⟩ (hy_eq.trans hx₀_eq.symm)
  · rw [asymptoteBound_eq_coe C F m hstrict, WithTop.coe_lt_coe]; exact hy_lt
  · rw [asymptoteBound_eq_coe C F m hstrict, WithTop.coe_lt_coe]; exact hx₀_lt.trans hx₁_lt

/-- Lemma 1 (`lem:solFeas`), tie/singleton regime: `asymptoteBound = ⊤` and explicit unique
positive root `x₀ = fMax * F m / ∑_{k ∈ ℱ} F k`. -/
theorem lemma1_closedForm_solFeas_of_tie {K : ℕ} {C F : Fin K → ℝ} {m : Fin K}
    {fMax : ℝ} (hm_mem : m ∈ activeServerDevices F)
    (hm_min : ∀ k ∈ activeServerDevices F, C m ≤ C k)
    (hF : ∀ k, 0 ≤ F k) (hfMax : 0 < fMax) (htie : strictLaterServerDevices C F m = ∅) :
    asymptoteBound C F m = ⊤ ∧ StrictMono (closedFormServerSum C F m) ∧
      Tendsto (closedFormServerSum C F m) atTop atTop ∧
      (∃! x₀ : ℝ, 0 < x₀ ∧ closedFormServerSum C F m x₀ = fMax) ∧
      closedFormServerSum C F m (fMax * F m / ∑ k ∈ activeServerDevices F, F k) = fMax := by
  have hFm : 0 < F m := lt_of_le_of_ne (hF m) ((mem_activeServerDevices F m).mp hm_mem).symm
  have hsum_pos : 0 < ∑ k ∈ activeServerDevices F, F k :=
    lt_of_lt_of_le hFm (Finset.single_le_sum (fun k _ ↦ hF k) hm_mem)
  have hcoeff_pos : 0 < (∑ k ∈ activeServerDevices F, F k) / F m := div_pos hsum_pos hFm
  have hlin : ∀ x, closedFormServerSum C F m x = x * ((∑ k ∈ activeServerDevices F, F k) / F m) :=
    fun x ↦ by rw [closedFormServerSum_of_tie hm_mem hm_min htie x]; ring
  have hmono : StrictMono (closedFormServerSum C F m) := fun x y hxy ↦ by
    rw [hlin x, hlin y]; exact mul_lt_mul_of_pos_right hxy hcoeff_pos
  let x₀ : ℝ := fMax * F m / ∑ k ∈ activeServerDevices F, F k
  have hx₀_eq : closedFormServerSum C F m x₀ = fMax := by
    rw [hlin x₀]; dsimp [x₀]; field_simp [hFm.ne', hsum_pos.ne']
  refine ⟨asymptoteBound_eq_top C F m htie, hmono,
    (tendsto_id.atTop_mul_const hcoeff_pos).congr fun x ↦ (hlin x).symm,
    ⟨x₀, ⟨div_pos (mul_pos hfMax hFm) hsum_pos, hx₀_eq⟩,
      fun y ⟨_, hy_eq⟩ ↦ hmono.injective (hy_eq.trans hx₀_eq.symm)⟩, hx₀_eq⟩

/-- In the tie/singleton regime (`strictLaterServerDevices C F m = ∅`), `closedFormServerSum` is
linear on all of `ℝ` and therefore has no left-sided vertical asymptote at any finite `fb : ℝ`. -/
theorem not_tendsto_closedFormServerSum_nhdsLT_atTop_of_tie {K : ℕ} {C F : Fin K → ℝ} {m : Fin K}
    (hm_mem : m ∈ activeServerDevices F) (hm_min : ∀ k ∈ activeServerDevices F, C m ≤ C k)
    (hF : ∀ k, 0 ≤ F k) (htie : strictLaterServerDevices C F m = ∅) (fb : ℝ) :
    ¬ Tendsto (closedFormServerSum C F m) (𝓝[<] fb) atTop := by
  have hmono := (lemma1_closedForm_solFeas_of_tie hm_mem hm_min hF zero_lt_one htie).2.1
  intro htend
  obtain ⟨l, hlt, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (htend (eventually_gt_atTop (closedFormServerSum C F m fb + 1)))
  have hlt' : l < fb := hlt
  have hmid_mem : (l + fb) / 2 ∈ Set.Ioo l fb := ⟨by linarith, by linarith⟩
  have hgt : closedFormServerSum C F m fb + 1 < closedFormServerSum C F m ((l + fb) / 2) :=
    hsub hmid_mem
  linarith [hmono hmid_mem.2]

/-- Lemma 1 (`lem:solFeas`), unified over `WithTop ℝ`: unique `x₀ ∈ (0, asymptoteBound C F m)`
solving `closedFormServerSum C F m x₀ = fMax`. -/
theorem lemma1_closedForm_solFeas {K : ℕ} {C F : Fin K → ℝ} {m : Fin K} {fMax : ℝ}
    (hm_mem : m ∈ activeServerDevices F) (hm_min : ∀ k ∈ activeServerDevices F, C m ≤ C k)
    (hF : ∀ k, 0 ≤ F k) (hfMax : 0 < fMax) :
    ∃! x₀ : ℝ, 0 < x₀ ∧ (x₀ : WithTop ℝ) < asymptoteBound C F m ∧
      closedFormServerSum C F m x₀ = fMax := by
  by_cases hstrict : (strictLaterServerDevices C F m).Nonempty
  · obtain ⟨_, _, ⟨x₀, ⟨hx₀, hx₀_eq⟩, huniq⟩⟩ :=
      lemma1_closedForm_solFeas_of_strictGap hm_mem hm_min hF hfMax hstrict
    refine ⟨x₀, ⟨hx₀.1, ?_, hx₀_eq⟩, fun y ⟨hy_pos, hy_lt, hy_eq⟩ ↦ ?_⟩
    · rw [asymptoteBound_eq_coe C F m hstrict, WithTop.coe_lt_coe]; exact hx₀.2
    · rw [asymptoteBound_eq_coe C F m hstrict, WithTop.coe_lt_coe] at hy_lt
      exact huniq y ⟨⟨hy_pos, hy_lt⟩, hy_eq⟩
  · obtain ⟨hbtop, _, _, ⟨x₀, ⟨hx₀_pos, hx₀_eq⟩, huniq⟩, _⟩ :=
      lemma1_closedForm_solFeas_of_tie hm_mem hm_min hF hfMax
        (Finset.not_nonempty_iff_eq_empty.mp hstrict)
    exact ⟨x₀, ⟨hx₀_pos, by rw [hbtop]; exact WithTop.coe_lt_top x₀, hx₀_eq⟩,
      fun y ⟨hy_pos, _, hy_eq⟩ ↦ huniq y ⟨hy_pos, hy_eq⟩⟩

/-- Feasibility and global minimax optimality of `fS* k = equalizingFreq C F m x₀ k`. -/
theorem closedForm_feasible_and_optimal {K : ℕ} {C F : Fin K → ℝ} {m : Fin K} {fMax x₀ : ℝ}
    (hm_mem : m ∈ activeServerDevices F) (hm_min : ∀ k ∈ activeServerDevices F, C m ≤ C k)
    (hF : ∀ k, 0 ≤ F k) (hx₀_pos : 0 < x₀) (hx₀_lt : (x₀ : WithTop ℝ) < asymptoteBound C F m)
    (hx₀_eq : closedFormServerSum C F m x₀ = fMax) :
    let fSstar : Fin K → ℝ := equalizingFreq C F m x₀
    (∀ k, 0 ≤ fSstar k) ∧ (∀ k, k ∈ activeServerDevices F ↔ 0 < fSstar k) ∧
      ∑ k : Fin K, fSstar k = fMax ∧
      (∀ k ∈ activeServerDevices F, C k + F k / fSstar k = C m + F m / x₀) ∧
      ∀ fS : Fin K → ℝ, (∀ k, 0 ≤ fS k) → (∀ k ∈ activeServerDevices F, 0 < fS k) →
        ∑ k : Fin K, fS k ≤ fMax →
        Finset.univ.sup' ⟨m, Finset.mem_univ m⟩ (fun k ↦ C k + F k / fSstar k) ≤
          Finset.univ.sup' ⟨m, Finset.mem_univ m⟩ (fun k ↦ C k + F k / fS k) := by
  intro fSstar
  have hden := closedForm_denom_pos hm_mem hm_min hF hx₀_lt
  have hpos_iff : ∀ k, k ∈ activeServerDevices F ↔ 0 < fSstar k := fun k ↦
    ⟨fun hk ↦ div_pos (mul_pos hx₀_pos
        (lt_of_le_of_ne (hF k) ((mem_activeServerDevices F k).mp hk).symm)) (hden k hk),
     fun hpk ↦ by by_contra hnot; linarith [equalizingFreq_of_not_mem C F m x₀ hnot]⟩
  have hnonneg : ∀ k, 0 ≤ fSstar k := fun k ↦ by
    by_cases hk : k ∈ activeServerDevices F
    · exact ((hpos_iff k).mp hk).le
    · rw [show fSstar k = 0 from equalizingFreq_of_not_mem C F m x₀ hk]
  have hsum : ∑ k : Fin K, fSstar k = fMax :=
    (closedFormServerSum_eq_sum_univ C F hm_mem x₀).symm.trans hx₀_eq
  have hequal : ∀ k ∈ activeServerDevices F, C k + F k / fSstar k = C m + F m / x₀ := fun k hk ↦
    (inferenceDelay_equalizingFreq hx₀_pos.ne' ((mem_activeServerDevices F k).mp hk)
      (hden k hk).ne').2
  refine ⟨hnonneg, hpos_iff, hsum, hequal, fun fS hfS_nn hfS_pos hfS_sum ↦ ?_⟩
  have hsum_active : ∑ k ∈ activeServerDevices F, fS k ≤
      ∑ k ∈ activeServerDevices F, fSstar k := by
    have h1 := Finset.sum_le_univ_sum_of_nonneg hfS_nn (s := activeServerDevices F)
    have h2 : ∑ k ∈ activeServerDevices F, fSstar k = fMax :=
      (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦
        equalizingFreq_of_not_mem C F m x₀ hk).trans hsum
    linarith
  obtain ⟨k₀, hk₀, hle₀⟩ : ∃ k₀ ∈ activeServerDevices F, fS k₀ ≤ fSstar k₀ := by
    by_contra hnone; push Not at hnone
    linarith [Finset.sum_lt_sum (fun k hk ↦ (hnone k hk).le) ⟨m, hm_mem, hnone m hm_mem⟩]
  have hFk₀ : 0 < F k₀ := lt_of_le_of_ne (hF k₀) ((mem_activeServerDevices F k₀).mp hk₀).symm
  have hT_le : C m + F m / x₀ ≤
      Finset.univ.sup' ⟨m, Finset.mem_univ m⟩ (fun k ↦ C k + F k / fS k) := by
    have h1 := (hequal k₀ hk₀).symm
    have h2 := div_le_div_of_nonneg_left hFk₀.le (hfS_pos k₀ hk₀) hle₀
    linarith [Finset.le_sup' (fun k ↦ C k + F k / fS k) (Finset.mem_univ k₀)]
  refine Finset.sup'_le _ _ fun k _ ↦ ?_
  by_cases hk : k ∈ activeServerDevices F
  · rw [hequal k hk]; exact hT_le
  · have hFk : F k = 0 := by simpa using hk
    simpa [hFk] using Finset.le_sup' (fun j ↦ C j + F j / fS j) (Finset.mem_univ k)

private lemma isP2FixedCutOptimal_of_closedForm {K L : ℕ} [NeZero K]
    (devices : Fin K → EdgeDevice L) (B : Fin K → ℝ) {fMax x₀ : ℝ}
    (cut : Fin K → Fin L) {m : Fin K}
    (hm_mem : m ∈ activeServerDevices fun k ↦ serverWorkload (devices k) (cut k))
    (hm_min : ∀ k ∈ activeServerDevices (fun k ↦ serverWorkload (devices k) (cut k)),
      localTxDelay (devices m) (cut m) (B m) ≤ localTxDelay (devices k) (cut k) (B k))
    (hx₀_pos : 0 < x₀)
    (hx₀_lt : (x₀ : WithTop ℝ) < asymptoteBound
      (fun k ↦ localTxDelay (devices k) (cut k) (B k))
      (fun k ↦ serverWorkload (devices k) (cut k)) m)
    (hx₀_eq : closedFormServerSum (fun k ↦ localTxDelay (devices k) (cut k) (B k))
      (fun k ↦ serverWorkload (devices k) (cut k)) m x₀ = fMax) :
    IsP2FixedCutOptimal devices B fMax cut (equalizingFreq
      (fun k ↦ localTxDelay (devices k) (cut k) (B k))
      (fun k ↦ serverWorkload (devices k) (cut k)) m x₀) := by
  let C : Fin K → ℝ := fun k ↦ localTxDelay (devices k) (cut k) (B k)
  let F : Fin K → ℝ := fun k ↦ serverWorkload (devices k) (cut k)
  obtain ⟨hnn, hpos_iff, hsum, _, hopt⟩ := closedForm_feasible_and_optimal hm_mem hm_min
    (fun k ↦ serverWorkload_nonneg (devices k) (cut k)) hx₀_pos hx₀_lt hx₀_eq
  rw [isP2FixedCutOptimal_iff]
  refine ⟨(isP2Feasible_iff _ _ _ _).mpr ⟨(isServerAllocFeasible_iff _ _).mpr ⟨hnn, hsum⟩,
      (isActiveServerPositive_iff _ _ _).mpr fun k hk ↦
        (hpos_iff k).mp ((mem_activeServerDevices F k).mpr hk)⟩,
    fun fS' hfS' ↦ ?_⟩
  rcases (isP2Feasible_iff _ _ _ _).mp hfS' with ⟨hSA', hact'⟩
  rcases (isServerAllocFeasible_iff _ _).mp hSA' with ⟨hnn', hsum'⟩
  rw [isActiveServerPositive_iff] at hact'
  have hobj : ∀ fS : Fin K → ℝ, parallelObjective devices cut B fS =
      Finset.univ.sup' ⟨m, Finset.mem_univ m⟩ fun k ↦ C k + F k / fS k := fun fS ↦ by
    simp only [parallelObjective_apply]; congr 1; funext k
    exact inferenceDelay_eq_localTxDelay_add (devices k) (cut k) (B k) (fS k)
  rw [hobj, hobj]
  exact hopt fS' hnn' (fun k hk ↦ hact' k ((mem_activeServerDevices F k).mp hk)) hsum'.le

/-- Complete closed-form fixed-bandwidth solver for `(P2)` at fixed slicing `cut` and
bandwidth `B` in all cases (`ℱ` nonempty or `ℱ = ∅`). -/
theorem exists_closedForm_p2FixedCutOptimal {K L : ℕ} [NeZero K]
    (devices : Fin K → EdgeDevice L) (B : Fin K → ℝ) {fMax : ℝ} (hfMax : 0 < fMax)
    (cut : Fin K → Fin L) :
    ∃ fSstar, IsP2FixedCutOptimal devices B fMax cut fSstar := by
  let C : Fin K → ℝ := fun k ↦ localTxDelay (devices k) (cut k) (B k)
  let F : Fin K → ℝ := fun k ↦ serverWorkload (devices k) (cut k)
  have hF : ∀ k, 0 ≤ F k := fun k ↦ serverWorkload_nonneg (devices k) (cut k)
  by_cases hne : (activeServerDevices F).Nonempty
  · obtain ⟨m, hm_mem, hm_min⟩ := Finset.exists_min_image (activeServerDevices F) C hne
    obtain ⟨x₀, ⟨hx₀_pos, hx₀_lt, hx₀_eq⟩, _⟩ := lemma1_closedForm_solFeas hm_mem hm_min hF hfMax
    exact ⟨equalizingFreq C F m x₀,
      isP2FixedCutOptimal_of_closedForm devices B cut hm_mem hm_min hx₀_pos hx₀_lt hx₀_eq⟩
  · have hF0 : ∀ k, F k = 0 := fun k ↦ by
      by_contra hne0; exact hne ⟨k, (mem_activeServerDevices F k).mpr hne0⟩
    have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
    refine ⟨fun _ ↦ fMax / K, (isP2FixedCutOptimal_iff _ _ _ _ _).mpr
      ⟨(isP2Feasible_iff _ _ _ _).mpr ⟨(isServerAllocFeasible_iff _ _).mpr
        ⟨fun _ ↦ (div_pos hfMax hK).le, ?_⟩,
        (isActiveServerPositive_iff _ _ _).mpr fun k hk ↦ (hk (hF0 k)).elim⟩, fun fS' _ ↦ ?_⟩⟩
    · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hK.ne']
    · refine le_of_eq ?_; simp only [parallelObjective_apply]; congr 1; funext k
      rw [inferenceDelay_eq_localTxDelay_add, inferenceDelay_eq_localTxDelay_add]
      change C k + F k / (fMax / K) = C k + F k / fS' k; simp [hF0 k]

/-- Global joint optimality attainment for fixed-bandwidth Problem `(P2)` over all slicing
vectors `cut : Fin K → Fin L` and server
frequency allocations `fS : Fin K → ℝ`. -/
theorem exists_isP2Optimal {K L : ℕ} [NeZero K] [NeZero L]
    (devices : Fin K → EdgeDevice L) (B : Fin K → ℝ) {fMax : ℝ} (hfMax : 0 < fMax) :
    ∃ cutStar fSstar, IsP2Optimal devices B fMax cutStar fSstar := by
  choose fS_fn hfS_fn using fun c : Fin K → Fin L ↦
    exists_closedForm_p2FixedCutOptimal devices B hfMax c
  obtain ⟨cutStar, _, hcut_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun c : Fin K → Fin L ↦ parallelObjective devices c B (fS_fn c)
  refine ⟨cutStar, fS_fn cutStar, (isP2Optimal_iff _ _ _ _ _).mpr
    ⟨((isP2FixedCutOptimal_iff _ _ _ _ _).mp (hfS_fn cutStar)).1, fun cut' fS' hfeas' ↦ ?_⟩⟩
  rw [← hcut_eq]
  exact (Finset.inf'_le _ (Finset.mem_univ cut')).trans
    (((isP2FixedCutOptimal_iff _ _ _ _ _).mp (hfS_fn cut')).2 fS' hfeas')

/-- Binary-matrix global optimality attainment for Problem `(P2)`.
-/
theorem exists_isP2Optimal_matrix {K L : ℕ} [NeZero K] [NeZero L]
    (devices : Fin K → EdgeDevice L) (B : Fin K → ℝ) {fMax : ℝ} (hfMax : 0 < fMax) :
    ∃ (aStar : Fin K → Fin L → ℝ) (fSstar : Fin K → ℝ),
      IsSlicingFeasible aStar ∧ IsServerAllocFeasible fMax fSstar ∧
      (∀ k l, aStar k l ≠ 0 → serverWorkload (devices k) l ≠ 0 → 0 < fSstar k) ∧
      ∀ a fS, IsSlicingFeasible a → IsServerAllocFeasible fMax fS →
        (∀ k l, a k l ≠ 0 → serverWorkload (devices k) l ≠ 0 → 0 < fS k) →
        matrixParallelObjective devices aStar B fSstar ≤
          matrixParallelObjective devices a B fS := by
  obtain ⟨cutStar, fSstar, hP2⟩ := exists_isP2Optimal devices B hfMax
  rcases (isP2Optimal_iff _ _ _ _ _).mp hP2 with ⟨hfeas, hopt⟩
  rcases (isP2Feasible_iff _ _ _ _).mp hfeas with ⟨hfSs, hacts⟩
  rw [isActiveServerPositive_iff] at hacts
  refine ⟨oneHotSlicing cutStar, fSstar, isSlicingFeasible_oneHotSlicing cutStar, hfSs,
    fun k l ha hk ↦ ?_, fun a fS ha hfS hact ↦ ?_⟩
  · have hl : l = cutStar k := by by_contra hne; simp [hne] at ha
    exact hacts k (hl ▸ hk)
  · obtain ⟨cut, rfl⟩ := (isSlicingFeasible_iff_exists_oneHotSlicing a).mp ha
    simpa [matrixParallelObjective_oneHotSlicing] using
      hopt cut fS ((isP2Feasible_iff _ _ _ _).mpr
        ⟨hfS, (isActiveServerPositive_iff _ _ _).mpr fun k hk ↦ hact k (cut k) (by simp) hk⟩)

/-- Joint bandwidth-and-frequency optimization `(P1)` achieves delay no larger than fixed-bandwidth
optimization `(P2)` for any feasible bandwidth allocation `B` (`Section IV-A`, `Section V`). -/
theorem p1Optimal_le_p2Optimal {K L : ℕ} [NeZero K]
    (devices : Fin K → EdgeDevice L) {bTot fMax : ℝ} {B : Fin K → ℝ}
    (hB : IsBandwidthFeasible bTot B) {cut1 : Fin K → Fin L} {B1 fS1 : Fin K → ℝ}
    (hopt1 : IsP1Optimal devices bTot fMax cut1 B1 fS1)
    {cut2 : Fin K → Fin L} {fS2 : Fin K → ℝ}
    (hopt2 : IsP2Optimal devices B fMax cut2 fS2) :
    parallelObjective devices cut1 B1 fS1 ≤ parallelObjective devices cut2 B fS2 := by
  rcases (isP1Optimal_iff _ _ _ _ _ _).mp hopt1 with ⟨_, hmin1⟩
  rcases (isP2Optimal_iff _ _ _ _ _).mp hopt2 with ⟨hfeas2, _⟩
  rcases (isP2Feasible_iff _ _ _ _).mp hfeas2 with ⟨hSA2, hact2⟩
  exact hmin1 cut2 B fS2 ((isP1Feasible_iff _ _ _ _ _ _).mpr ⟨hB, hSA2, hact2⟩)

/-- Complexity bound for the two sequence minimums in `Eq. (7)` (`Section IV-C`, `Table III`):
finding $m = \arg\min_{k \in \mathcal{F}} C_k$ and $f_b = \min_{k \in \mathcal{F}, C_m < C_k}
(-F_m / \Delta c_{m,k})$ inspects at most $2 |\mathcal{F}| \le 2 K$ entries. -/
theorem lemma1_sequence_eval_count_le {K : ℕ} (C F : Fin K → ℝ) (m : Fin K) :
    (activeServerDevices F).card + (strictLaterServerDevices C F m).card ≤
      2 * (activeServerDevices F).card ∧ 2 * (activeServerDevices F).card ≤ 2 * K := by
  have hsub : strictLaterServerDevices C F m ⊆ activeServerDevices F := fun k hk ↦
    (mem_strictLaterServerDevices C F m k).mp hk |>.1
  have hc1 := Finset.card_le_card hsub
  have hc2 : (activeServerDevices F).card ≤ K := (Finset.card_le_univ _).trans (by simp)
  exact ⟨by omega, by omega⟩

end ClosedFormFixedBandwidth

/-! ### Totalization-Free Lemma 1 Tie Discrepancy and Asymmetric ENet Example (`Table IV`) -/

section ENetExamples

/-- Totalization-free counterexample on two homogeneous `sampleENetDevice`s (`Table IV`,
`B = (20e6, 20e6)`, `cut = (1, 1)`, `fMax = 100e9`): `(activeServerDevices F).erase 0 = {1}` is
nonempty with `delayDiff C 0 1 = 0` (vanishing denominator in `-F_0 / Δc_{0,1}` of `Eq. (7)`), and
`closedFormServerSum C F 0` does **not** tend to `+∞` as `x → fb⁻` for any finite `fb : ℝ`,
whereas repaired `lemma1_closedForm_solFeas` yields `asymptoteBound C F 0 = ⊤`,
`x₀ = fMax / 2`, and global fixed-cut `(P2)` optimality. -/
theorem erratum_lem1_tie_no_finite_asymptote :
    let devices : Fin 2 → EdgeDevice 3 := fun _ ↦ sampleENetDevice
    let cut : Fin 2 → Fin 3 := fun _ ↦ 1
    let B : Fin 2 → ℝ := fun _ ↦ 20e6
    let fMax : ℝ := 100e9
    let C : Fin 2 → ℝ := fun k ↦ localTxDelay (devices k) (cut k) (B k)
    let F : Fin 2 → ℝ := fun k ↦ serverWorkload (devices k) (cut k)
    (∀ k, (devices k).arch.hasBalancedSampling) ∧
      (0 : Fin 2) ∈ activeServerDevices F ∧
      (∀ k ∈ activeServerDevices F, C 0 ≤ C k) ∧
      (1 : Fin 2) ∈ (activeServerDevices F).erase 0 ∧
      delayDiff C 0 1 = 0 ∧
      (∀ fb : ℝ, ¬ Tendsto (closedFormServerSum C F 0) (𝓝[<] fb) atTop) ∧
      asymptoteBound C F 0 = ⊤ ∧
      (∃! x₀ : ℝ, 0 < x₀ ∧ (x₀ : WithTop ℝ) < asymptoteBound C F 0 ∧
        closedFormServerSum C F 0 x₀ = fMax) ∧
      closedFormServerSum C F 0 (fMax / 2) = fMax ∧
      IsP2FixedCutOptimal devices B fMax cut (equalizingFreq C F 0 (fMax / 2)) := by
  intro devices cut B fMax C F
  have hm_mem : (0 : Fin 2) ∈ activeServerDevices F :=
    (mem_activeServerDevices F 0).mpr sampleENetDevice_remWorkload_one_pos.ne'
  have hm_min : ∀ k ∈ activeServerDevices F, C 0 ≤ C k := fun k _ ↦ by
    fin_cases k <;> exact le_rfl
  have h1mem : (1 : Fin 2) ∈ (activeServerDevices F).erase 0 := Finset.mem_erase.mpr
    ⟨by decide, (mem_activeServerDevices F 1).mpr sampleENetDevice_remWorkload_one_pos.ne'⟩
  have hF : ∀ k, 0 ≤ F k := fun k ↦ serverWorkload_nonneg (devices k) (cut k)
  have hfMax : 0 < fMax := by norm_num [fMax]
  have hdiff01 : delayDiff C 0 1 = 0 := by simp [delayDiff_apply, show C 0 = C 1 from rfl]
  have htie : strictLaterServerDevices C F 0 = ∅ := by
    ext k; fin_cases k <;> simp [show C 0 = C 1 from rfl]
  have hall : activeServerDevices F = Finset.univ := by
    ext k; fin_cases k <;> exact ⟨fun _ ↦ Finset.mem_univ _,
      fun _ ↦ (mem_activeServerDevices F _).mpr sampleENetDevice_remWorkload_one_pos.ne'⟩
  have hsum_F : ∑ k ∈ activeServerDevices F, F k = 2 * F 0 := by
    rw [hall, Fin.sum_univ_two]; exact (two_mul (F 0)).symm
  have htie_thm := lemma1_closedForm_solFeas_of_tie hm_mem hm_min hF hfMax htie
  have hx0_val : fMax * F 0 / ∑ k ∈ activeServerDevices F, F k = fMax / 2 := by
    rw [hsum_F]; field_simp [(mem_activeServerDevices F 0).mp hm_mem]
  have hq_val : closedFormServerSum C F 0 (fMax / 2) = fMax := hx0_val ▸ htie_thm.2.2.2.2
  exact ⟨fun _ ↦ sampleENetDevice_balanced_and_positive.1, hm_mem, hm_min, h1mem, hdiff01,
    not_tendsto_closedFormServerSum_nhdsLT_atTop_of_tie hm_mem hm_min hF htie,
    htie_thm.1, lemma1_closedForm_solFeas hm_mem hm_min hF hfMax, hq_val,
    isP2FixedCutOptimal_of_closedForm devices B cut hm_mem hm_min
      (by norm_num [fMax] : 0 < fMax / 2) (by rw [htie_thm.1]; exact WithTop.coe_lt_top _) hq_val⟩

/-- Asymmetric two-`sampleENetDevice` witness (`B = (10e6, 30e6)`, `cut = (1, 1)`), showing
`C 1 < C 0`, `strictLaterServerDevices C F 1 = {0}`, `0 < f_b < ⊤`, and `(P2)` optimality. -/
theorem sampleENet_asymmetric_lemma1 :
    let devices : Fin 2 → EdgeDevice 3 := fun _ ↦ sampleENetDevice
    let cut : Fin 2 → Fin 3 := fun _ ↦ 1
    let B : Fin 2 → ℝ := ![10e6, 30e6]
    let fMax : ℝ := 100e9
    let C : Fin 2 → ℝ := fun k ↦ localTxDelay (devices k) (cut k) (B k)
    let F : Fin 2 → ℝ := fun k ↦ serverWorkload (devices k) (cut k)
    C 1 < C 0 ∧ strictLaterServerDevices C F 1 = {0} ∧
      (0 : WithTop ℝ) < asymptoteBound C F 1 ∧ asymptoteBound C F 1 < ⊤ ∧
      ∃ x₀ : ℝ, 0 < x₀ ∧ (x₀ : WithTop ℝ) < asymptoteBound C F 1 ∧
        closedFormServerSum C F 1 x₀ = fMax ∧
        IsP2FixedCutOptimal devices B fMax cut (equalizingFreq C F 1 x₀) := by
  intro devices cut B fMax C F
  have hsnr := effectiveSNR_pos sampleENetDevice.wireless
  have hrate_lt : sampleENetDevice.wireless.rate 10e6 < sampleENetDevice.wireless.rate 30e6 := by
    rw [WirelessChannel.rate_def, WirelessChannel.rate_def]
    exact strictMonoOn_shannonRate hsnr (by norm_num) (by norm_num) (by norm_num)
  have hClt : C 1 < C 0 := by
    have hdiv := div_lt_div_of_pos_left (sampleENetDevice_txDataBits_pos 1)
      (by rw [WirelessChannel.rate_def]; exact shannonRate_pos hsnr (by norm_num)) hrate_lt
    simp only [C, localTxDelay_apply, devices, cut, B, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hm_mem : (1 : Fin 2) ∈ activeServerDevices F :=
    (mem_activeServerDevices F 1).mpr sampleENetDevice_remWorkload_one_pos.ne'
  have hm_min : ∀ k ∈ activeServerDevices F, C 1 ≤ C k := fun k _ ↦ by
    fin_cases k
    · exact hClt.le
    · exact le_rfl
  have hstrict_eq : strictLaterServerDevices C F 1 = {0} := by
    ext k; fin_cases k
    · simp [hClt, show F 0 ≠ 0 from sampleENetDevice_remWorkload_one_pos.ne']
    · simp
  obtain ⟨x₀, ⟨hx₀_pos, hx₀_lt, hx₀_eq⟩, _⟩ := lemma1_closedForm_solFeas hm_mem hm_min
    (fun k ↦ serverWorkload_nonneg (devices k) (cut k)) (by norm_num [fMax] : 0 < fMax)
  refine ⟨hClt, hstrict_eq, asymptoteBound_pos sampleENetDevice_remWorkload_one_pos, ?_,
    x₀, hx₀_pos, hx₀_lt, hx₀_eq,
    isP2FixedCutOptimal_of_closedForm devices B cut hm_mem hm_min hx₀_pos hx₀_lt hx₀_eq⟩
  rw [asymptoteBound_eq_coe C F 1 ⟨0, by simp [hstrict_eq]⟩]; exact WithTop.coe_lt_top _

end ENetExamples

end Papers.arxiv_2412_14272
