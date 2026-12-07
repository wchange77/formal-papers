module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Cimatti, Luca Geatti, Nicola
   Gigante, Angelo Montanari, Stefano Tonetta, "Expressiveness of Extended Bounded Response
   LTL", arXiv:2109.08319, https://arxiv.org/abs/2109.08319, DOI:
   https://doi.org/10.4204/EPTCS.346.10. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08319.Expressiveness

import Mathlib.Tactic.Push

/-!
# Bounded-Past Windows and Canonical Forms of `LTLEBR` (`arXiv:2109.08319`, §4.2)

This module formalizes Section 4.2 of `arXiv:2109.08319` (`main.tex:860-963`), including:

1. **Remark 3 (`rem_ltlbp_window`, `main.tex:902-906`)**: truth of any `α : LTLBP AP` with
   temporal depth `D(α) ≤ d` at position `n` depends only on the finite window
   `σ.extract (n - d) (n + 1)` of length at most `d + 1`.
2. **Rigorous inclusion `semCanLTLEBR_subset_semLTLEBR`** (`⟦CanLTLEBR⟧ ⊆ ⟦FlatLTLEBR⟧ ⊆
   ⟦LTLEBR⟧`), proved by unrolling bounded prefixes and forward-shifting `LTLBP` into `LTL_B`.
3. **Public counterexample to the converse of Lemma 1 (`not_semLTLEBR_subset_semCanLTLEBR`)**:
   over any `[Nontrivial AP]`, the nested-release `LTLEBR` formula
   `(p₁ ∧ ¬p₂) R ((¬p₁ ∧ p₂) R (p₁ ∨ p₂))` is not definable in `CanLTLEBR`, refuting
   `⟦LTLEBR⟧ = ⟦CanLTLEBR⟧` (`lem:futureltlebrcanonform`, `main.tex:934-937`).
4. **Sharp Case 1 repairs of Lemma 1**:
   - `semFlatLTLEBR_eq_semCanLTLEBR`: `CanLTLEBR` characterizes exactly the flat-release
     fragment `FlatLTLEBR`.
   - `semLTLEBR_eq_semNestedCanLTLEBR`: `NestedCanLTLEBR` (allowing nested release chains)
     characterizes full `LTLEBR` exactly, supporting the proof of Theorem 3 and Corollary 1.

## Main results

* `rem_ltlbp_window`, `ltlbp_congr_window`
* `semCanLTLEBR_subset_semFlatLTLEBR`, `semCanLTLEBR_subset_semLTLEBR`
* `semFlatLTLEBR_eq_semCanLTLEBR`, `semLTLEBR_eq_semNestedCanLTLEBR`
* `not_semLTLEBR_subset_semCanLTLEBR`, `not_semLTLEBR_eq_semCanLTLEBR`
-/

public section

namespace Papers.arxiv_2109_08319

open Cslib Cslib.ωSequence Cslib.ωLanguage

universe u

variable {AP : Type u}

/-! ### Part 1: Remark 3 (`LTLBP` Bounded-Window Locality, `main.tex:902-906`) -/

private theorem finPastSat_extract_congr {α : LTLP AP} (hα : α.IsPurePast)
    {w₁ w₂ : List (Set AP)} {i : ℕ} (hi₁ : i < w₁.length) (hi₂ : i < w₂.length)
    (heq : ∀ k (hk : k ≤ i), w₁[k]'(lt_of_le_of_lt hk hi₁) = w₂[k]'(lt_of_le_of_lt hk hi₂)) :
    LTLP.finPastSat w₁ i α ↔ LTLP.finPastSat w₂ i α := by
  let ys₀ : ωSequence (Set AP) := ωSequence.const ∅
  rw [LTLP.finPastSat_iff_sat_append hα w₁ ys₀ hi₁,
    LTLP.finPastSat_iff_sat_append hα w₂ ys₀ hi₂]
  refine LTLP.sat_congr_of_isPurePast hα fun k hk => ?_
  rw [ωSequence.get_append_left k w₁ ys₀ (lt_of_le_of_lt hk hi₁),
    ωSequence.get_append_left k w₂ ys₀ (lt_of_le_of_lt hk hi₂)]
  exact heq k hk

/-- **Remark 3 (`main.tex:902-906`)**: for any `α : LTLBP AP`, any `d ≥ α.depth`, and any
position `n : ℕ`, `σ, n ⊨ α` iff the inclusive finite interval `σ.extract (n - d) (n + 1)`
satisfies `α` at its last position `n - (n - d)`. -/
theorem rem_ltlbp_window (α : LTLBP AP) :
    ∀ (σ : ωSequence (Set AP)) (d n : ℕ), α.depth ≤ d →
      (LTLP.sat σ n α.toLTLP ↔
        LTLP.finPastSat (σ.extract (n - d) (n + 1)) (n - (n - d)) α.toLTLP) := by
  let ys₀ : ωSequence (Set AP) := ωSequence.const ∅
  induction α with
  | atom p =>
    intro σ d n _
    have hlt : n - (n - d) < (σ.extract (n - d) (n + 1)).length := by
      rw [ωSequence.length_extract]; omega
    rw [LTLBP.toLTLP_atom, LTLP.finPastSat_iff_sat_append (LTLP.isPurePast_atom p) _ ys₀ hlt,
      LTLP.sat_atom, LTLP.sat_atom, ωSequence.get_append_left _ _ ys₀ hlt,
      ωSequence.get_extract (by omega)]
    rw [show n - d + (n - (n - d)) = n by omega]
  | not α ih =>
    intro σ d n hd
    have hlt : n - (n - d) < (σ.extract (n - d) (n + 1)).length := by
      rw [ωSequence.length_extract]; omega
    rw [LTLBP.toLTLP_not, LTLP.sat_not,
      LTLP.finPastSat_iff_sat_append (LTLP.isPurePast_not α.isPurePast_toLTLP) _ ys₀ hlt,
      LTLP.sat_not, ← LTLP.finPastSat_iff_sat_append α.isPurePast_toLTLP _ ys₀ hlt]
    exact not_congr (ih σ d n (by simpa [LTLBP.depth_not] using hd))
  | or α₁ α₂ ih₁ ih₂ =>
    intro σ d n hd
    rw [LTLBP.depth_or] at hd
    have hlt : n - (n - d) < (σ.extract (n - d) (n + 1)).length := by
      rw [ωSequence.length_extract]; omega
    rw [LTLBP.toLTLP_or, LTLP.sat_or,
      LTLP.finPastSat_iff_sat_append
        (LTLP.isPurePast_or α₁.isPurePast_toLTLP α₂.isPurePast_toLTLP) _ ys₀ hlt,
      LTLP.sat_or,
      ← LTLP.finPastSat_iff_sat_append α₁.isPurePast_toLTLP _ ys₀ hlt,
      ← LTLP.finPastSat_iff_sat_append α₂.isPurePast_toLTLP _ ys₀ hlt]
    exact or_congr (ih₁ σ d n (le_trans (le_max_left _ _) hd))
      (ih₂ σ d n (le_trans (le_max_right _ _) hd))
  | and α₁ α₂ ih₁ ih₂ =>
    intro σ d n hd
    rw [LTLBP.depth_and] at hd
    have hlt : n - (n - d) < (σ.extract (n - d) (n + 1)).length := by
      rw [ωSequence.length_extract]; omega
    rw [LTLBP.toLTLP_and, LTLP.sat_and,
      LTLP.finPastSat_iff_sat_append
        (LTLP.isPurePast_and α₁.isPurePast_toLTLP α₂.isPurePast_toLTLP) _ ys₀ hlt,
      LTLP.sat_and,
      ← LTLP.finPastSat_iff_sat_append α₁.isPurePast_toLTLP _ ys₀ hlt,
      ← LTLP.finPastSat_iff_sat_append α₂.isPurePast_toLTLP _ ys₀ hlt]
    exact and_congr (ih₁ σ d n (le_trans (le_max_left _ _) hd))
      (ih₂ σ d n (le_trans (le_max_right _ _) hd))
  | yesterday α ih =>
    intro σ d n hd
    rw [LTLBP.depth_yesterday] at hd
    have hlt : n - (n - d) < (σ.extract (n - d) (n + 1)).length := by
      rw [ωSequence.length_extract]; omega
    rw [LTLBP.toLTLP_yesterday, LTLP.sat_yesterday,
      LTLP.finPastSat_iff_sat_append (LTLP.isPurePast_yesterday α.isPurePast_toLTLP) _ ys₀ hlt,
      LTLP.sat_yesterday]
    cases n with
    | zero => simp
    | succ m =>
      have hpos : 0 < m + 1 - (m + 1 - d) := by omega
      have hsub : m + 1 - (m + 1 - d) - 1 = m - (m - (d - 1)) := by omega
      have hbase : m + 1 - d = m - (d - 1) := by omega
      simp only [Nat.succ_pos, hpos, true_and, Nat.add_sub_cancel, hsub]
      rw [← LTLP.finPastSat_iff_sat_append α.isPurePast_toLTLP _ ys₀ (by omega),
        ih σ (d - 1) m (by omega)]
      refine finPastSat_extract_congr α.isPurePast_toLTLP
        (by rw [ωSequence.length_extract]; omega) (by rw [ωSequence.length_extract]; omega) ?_
      intro k hk
      rw [ωSequence.get_extract (by omega), ωSequence.get_extract (by omega), hbase]
  | boundedSince a b α₁ α₂ ih₁ ih₂ =>
    intro σ d n hd
    rw [LTLBP.depth_boundedSince] at hd
    have hlt : n - (n - d) < (σ.extract (n - d) (n + 1)).length := by
      rw [ωSequence.length_extract]; omega
    rw [LTLBP.toLTLP_boundedSince,
      LTLP.finPastSat_iff_sat_append
        (isPurePast_boundedSinceToLTLP α₁.isPurePast_toLTLP α₂.isPurePast_toLTLP) _ ys₀ hlt,
      sat_boundedSinceToLTLP, sat_boundedSinceToLTLP]
    refine exists_congr fun i => and_congr_right fun hai => and_congr_right fun hib => ?_
    have hle_iff : i ≤ n ↔ i ≤ n - (n - d) := by omega
    refine and_congr hle_iff (and_congr ?_ ?_)
    · constructor
      · intro h₂
        have hstep := (ih₂ σ (d - i) (n - i) (by omega)).1 h₂
        rw [← LTLP.finPastSat_iff_sat_append α₂.isPurePast_toLTLP _ ys₀ (by omega)]
        have hpos_eq : n - i - (n - i - (d - i)) = n - (n - d) - i := by omega
        have hbase_eq : n - i - (d - i) = n - d := by omega
        rw [hpos_eq] at hstep
        refine (finPastSat_extract_congr α₂.isPurePast_toLTLP
          (by rw [ωSequence.length_extract]; omega) (by rw [ωSequence.length_extract]; omega)
          ?_).1 hstep
        intro k hk
        rw [ωSequence.get_extract (by omega), ωSequence.get_extract (by omega), hbase_eq]
      · intro h₂
        rw [← LTLP.finPastSat_iff_sat_append α₂.isPurePast_toLTLP _ ys₀ (by omega)] at h₂
        rw [ih₂ σ (d - i) (n - i) (by omega)]
        have hpos_eq : n - i - (n - i - (d - i)) = n - (n - d) - i := by omega
        have hbase_eq : n - i - (d - i) = n - d := by omega
        rw [hpos_eq]
        refine (finPastSat_extract_congr α₂.isPurePast_toLTLP
          (by rw [ωSequence.length_extract]; omega) (by rw [ωSequence.length_extract]; omega)
          ?_).2 h₂
        intro k hk
        rw [ωSequence.get_extract (by omega), ωSequence.get_extract (by omega), hbase_eq]
    · refine forall_congr' fun j => imp_congr_right fun hji => ?_
      have hpos_eq : n - j - (n - j - (d - j)) = n - (n - d) - j := by omega
      have hbase_eq : n - j - (d - j) = n - d := by omega
      rw [← LTLP.finPastSat_iff_sat_append α₁.isPurePast_toLTLP _ ys₀ (by omega),
        ih₁ σ (d - j) (n - j) (by omega), hpos_eq]
      refine finPastSat_extract_congr α₁.isPurePast_toLTLP
        (by rw [ωSequence.length_extract]; omega) (by rw [ωSequence.length_extract]; omega) ?_
      intro k hk
      rw [ωSequence.get_extract (by omega), ωSequence.get_extract (by omega), hbase_eq]

/-- Window congruence corollary of Remark 3: if two traces share the same inclusive `d`-window
ending at `n₁` and `n₂` respectively, they agree on every `α : LTLBP AP` of depth `≤ d`. -/
theorem ltlbp_congr_window {α : LTLBP AP} {d n₁ n₂ : ℕ} {σ τ : ωSequence (Set AP)}
    (hd : α.depth ≤ d)
    (heq : σ.extract (n₁ - d) (n₁ + 1) = τ.extract (n₂ - d) (n₂ + 1)) :
    LTLP.sat σ n₁ α.toLTLP ↔ LTLP.sat τ n₂ α.toLTLP := by
  have hlen : n₁ - (n₁ - d) = n₂ - (n₂ - d) := by
    have h := congrArg List.length heq
    simp only [ωSequence.length_extract] at h
    omega
  rw [rem_ltlbp_window α σ d n₁ hd, rem_ltlbp_window α τ d n₂ hd, heq, hlen]

/-! ### Part 2: Rigorous Embedding `CanLTLEBR ⊆ FlatLTLEBR ⊆ LTLEBR` -/

private def bfoBot (p : AP) : BoundedFutureOnly AP := .not (.or (.atom p) (.not (.atom p)))
private def bfoTop (p : AP) : BoundedFutureOnly AP := .or (.atom p) (.not (.atom p))
private def bfoAnd (ψ₁ ψ₂ : BoundedFutureOnly AP) : BoundedFutureOnly AP :=
  .not (.or (.not ψ₁) (.not ψ₂))

private theorem sat_bfoBot (σ : ωSequence (Set AP)) (t : ℕ) (p : AP) :
    LTLP.sat σ t (bfoBot p).toLTLP ↔ False := by
  simp [bfoBot, BoundedFutureOnly.toLTLP_not, BoundedFutureOnly.toLTLP_or,
    BoundedFutureOnly.toLTLP_atom, LTLP.sat_or, em]

private theorem sat_bfoTop (σ : ωSequence (Set AP)) (t : ℕ) (p : AP) :
    LTLP.sat σ t (bfoTop p).toLTLP ↔ True := by
  simp [bfoTop, BoundedFutureOnly.toLTLP_or, BoundedFutureOnly.toLTLP_not,
    BoundedFutureOnly.toLTLP_atom, LTLP.sat_or, em]

private theorem sat_bfoAnd (σ : ωSequence (Set AP)) (t : ℕ) (ψ₁ ψ₂ : BoundedFutureOnly AP) :
    LTLP.sat σ t (bfoAnd ψ₁ ψ₂).toLTLP ↔ LTLP.sat σ t ψ₁.toLTLP ∧ LTLP.sat σ t ψ₂.toLTLP := by
  simp only [bfoAnd, BoundedFutureOnly.toLTLP_not, BoundedFutureOnly.toLTLP_or,
    LTLP.sat_not, LTLP.sat_or]
  tauto

private def bfoBigOr (p : AP) : List (BoundedFutureOnly AP) → BoundedFutureOnly AP
  | [] => bfoBot p
  | [ψ] => ψ
  | ψ :: rest => .or ψ (bfoBigOr p rest)

private def bfoBigAnd (p : AP) : List (BoundedFutureOnly AP) → BoundedFutureOnly AP
  | [] => bfoTop p
  | [ψ] => ψ
  | ψ :: rest => bfoAnd ψ (bfoBigAnd p rest)

private theorem sat_bfoBigOr (σ : ωSequence (Set AP)) (t : ℕ) (p : AP)
    (fs : List (BoundedFutureOnly AP)) :
    LTLP.sat σ t (bfoBigOr p fs).toLTLP ↔ ∃ ψ ∈ fs, LTLP.sat σ t ψ.toLTLP := by
  induction fs with
  | nil => simp [bfoBigOr, sat_bfoBot]
  | cons ψ rest ih =>
    cases rest with
    | nil => simp [bfoBigOr]
    | cons ψ' tail =>
      simp only [bfoBigOr, BoundedFutureOnly.toLTLP_or, LTLP.sat_or, ih, List.mem_cons,
        exists_eq_or_imp]

private theorem sat_bfoBigAnd (σ : ωSequence (Set AP)) (t : ℕ) (p : AP)
    (fs : List (BoundedFutureOnly AP)) :
    LTLP.sat σ t (bfoBigAnd p fs).toLTLP ↔ ∀ ψ ∈ fs, LTLP.sat σ t ψ.toLTLP := by
  induction fs with
  | nil => simp [bfoBigAnd, sat_bfoTop]
  | cons ψ rest ih =>
    cases rest with
    | nil => simp [bfoBigAnd]
    | cons ψ' tail =>
      simp only [bfoBigAnd, sat_bfoAnd, ih, List.mem_cons, forall_eq_or_imp]

private def bfoNextIter : ℕ → BoundedFutureOnly AP → BoundedFutureOnly AP
  | 0, ψ => ψ
  | n + 1, ψ => .next (bfoNextIter n ψ)

private theorem sat_bfoNextIter (σ : ωSequence (Set AP)) (t n : ℕ) (ψ : BoundedFutureOnly AP) :
    LTLP.sat σ t (bfoNextIter n ψ).toLTLP ↔ LTLP.sat σ (t + n) ψ.toLTLP := by
  induction n generalizing t with
  | zero => simp [bfoNextIter]
  | succ n ih =>
    simp only [bfoNextIter, BoundedFutureOnly.toLTLP_next, LTLP.sat_next, ih]
    rw [show t + 1 + n = t + (n + 1) by omega]

private def ltlbpAnyAtom : LTLBP AP → AP
  | .atom p => p
  | .not α => ltlbpAnyAtom α
  | .or α₁ _ => ltlbpAnyAtom α₁
  | .and α₁ _ => ltlbpAnyAtom α₁
  | .yesterday α => ltlbpAnyAtom α
  | .boundedSince _ _ α₁ _ => ltlbpAnyAtom α₁

/-- Forward-shift an `LTLBP` formula by offset `off ≥ α.depth` into `BoundedFutureOnly`:
evaluating `shiftForward off α` at time `t` equals evaluating `α` at time `t + off`. -/
private def ltlbpShiftForward : ℕ → LTLBP AP → BoundedFutureOnly AP
  | off, .atom p => bfoNextIter off (.atom p)
  | off, .not α => .not (ltlbpShiftForward off α)
  | off, .or α₁ α₂ => .or (ltlbpShiftForward off α₁) (ltlbpShiftForward off α₂)
  | off, .and α₁ α₂ => bfoAnd (ltlbpShiftForward off α₁) (ltlbpShiftForward off α₂)
  | off, .yesterday α => ltlbpShiftForward (off - 1) α
  | off, .boundedSince a b α₁ α₂ =>
    let p := ltlbpAnyAtom α₁
    if a ≤ b then
      bfoBigOr p <| (List.range (b + 1 - a)).map fun r =>
        let i := a + r
        bfoAnd (ltlbpShiftForward (off - i) α₂)
          (bfoBigAnd p ((List.range i).map fun j => ltlbpShiftForward (off - j) α₁))
    else bfoBot p

private theorem sat_ltlbpShiftForward (α : LTLBP AP) :
    ∀ (off : ℕ), α.depth ≤ off → ∀ (σ : ωSequence (Set AP)) (t : ℕ),
      LTLP.sat σ t (ltlbpShiftForward off α).toLTLP ↔ LTLP.sat σ (t + off) α.toLTLP := by
  induction α with
  | atom p =>
    intro off _ σ t
    simp [ltlbpShiftForward, sat_bfoNextIter, BoundedFutureOnly.toLTLP_atom, LTLBP.toLTLP_atom]
  | not α ih =>
    intro off hoff σ t
    simp only [ltlbpShiftForward, BoundedFutureOnly.toLTLP_not, LTLBP.toLTLP_not, LTLP.sat_not]
    exact not_congr (ih off (by simpa [LTLBP.depth_not] using hoff) σ t)
  | or α₁ α₂ ih₁ ih₂ =>
    intro off hoff σ t
    rw [LTLBP.depth_or] at hoff
    simp only [ltlbpShiftForward, BoundedFutureOnly.toLTLP_or, LTLBP.toLTLP_or, LTLP.sat_or]
    exact or_congr (ih₁ off (le_trans (le_max_left _ _) hoff) σ t)
      (ih₂ off (le_trans (le_max_right _ _) hoff) σ t)
  | and α₁ α₂ ih₁ ih₂ =>
    intro off hoff σ t
    rw [LTLBP.depth_and] at hoff
    simp only [ltlbpShiftForward, sat_bfoAnd, LTLBP.toLTLP_and, LTLP.sat_and]
    exact and_congr (ih₁ off (le_trans (le_max_left _ _) hoff) σ t)
      (ih₂ off (le_trans (le_max_right _ _) hoff) σ t)
  | yesterday α ih =>
    intro off hoff σ t
    rw [LTLBP.depth_yesterday] at hoff
    simp only [ltlbpShiftForward, LTLBP.toLTLP_yesterday, LTLP.sat_yesterday]
    rw [ih (off - 1) (by omega) σ t, show t + (off - 1) = t + off - 1 by omega]
    simp [show 0 < t + off by omega]
  | boundedSince a b α₁ α₂ ih₁ ih₂ =>
    intro off hoff σ t
    rw [LTLBP.depth_boundedSince] at hoff
    rw [LTLBP.toLTLP_boundedSince, sat_boundedSinceToLTLP]
    dsimp only [ltlbpShiftForward]
    split_ifs with hab
    · rw [sat_bfoBigOr]
      constructor
      · rintro ⟨ψ, hψ, hsat⟩
        rw [List.mem_map] at hψ
        obtain ⟨r, hr, rfl⟩ := hψ
        rw [List.mem_range] at hr
        simp only [sat_bfoAnd, sat_bfoBigAnd, List.mem_map, List.mem_range,
          forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hsat
        refine ⟨a + r, by omega, by omega, by omega, ?_, fun j hj => ?_⟩
        · rw [ih₂ (off - (a + r)) (by omega) σ t,
            show t + (off - (a + r)) = t + off - (a + r) by omega] at hsat
          exact hsat.1
        · have h1 := hsat.2 j hj
          rw [ih₁ (off - j) (by omega) σ t, show t + (off - j) = t + off - j by omega] at h1
          exact h1
      · rintro ⟨i, hai, hib, _, h₂, h₁⟩
        refine ⟨_, List.mem_map.2 ⟨i - a, List.mem_range.2 (by omega), rfl⟩, ?_⟩
        simp only [sat_bfoAnd, sat_bfoBigAnd, List.mem_map, List.mem_range,
          forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        have hi_eq : a + (i - a) = i := by omega
        refine ⟨?_, fun j hj => ?_⟩
        · rw [hi_eq, ih₂ (off - i) (by omega) σ t, show t + (off - i) = t + off - i by omega]
          exact h₂
        · rw [ih₁ (off - j) (by omega) σ t, show t + (off - j) = t + off - j by omega]
          exact h₁ j (by omega)
    · rw [sat_bfoBot]
      simp only [false_iff, not_exists, not_and]
      intro i hai hib; omega

/-- Evaluate an `LTLBP` formula at fixed concrete time `k` as a `BoundedFutureOnly` formula
at time `0`. -/
private def ltlbpEvalAt : ℕ → LTLBP AP → BoundedFutureOnly AP
  | k, .atom p => bfoNextIter k (.atom p)
  | k, .not α => .not (ltlbpEvalAt k α)
  | k, .or α₁ α₂ => .or (ltlbpEvalAt k α₁) (ltlbpEvalAt k α₂)
  | k, .and α₁ α₂ => bfoAnd (ltlbpEvalAt k α₁) (ltlbpEvalAt k α₂)
  | k, .yesterday α => if 0 < k then ltlbpEvalAt (k - 1) α else bfoBot (ltlbpAnyAtom α)
  | k, .boundedSince a b α₁ α₂ =>
    let p := ltlbpAnyAtom α₁
    let hi := min b k
    if a ≤ hi then
      bfoBigOr p <| (List.range (hi + 1 - a)).map fun r =>
        let i := a + r
        bfoAnd (ltlbpEvalAt (k - i) α₂)
          (bfoBigAnd p ((List.range i).map fun j => ltlbpEvalAt (k - j) α₁))
    else bfoBot p

private theorem sat_ltlbpEvalAt (α : LTLBP AP) :
    ∀ (k : ℕ) (σ : ωSequence (Set AP)),
      LTLP.sat σ 0 (ltlbpEvalAt k α).toLTLP ↔ LTLP.sat σ k α.toLTLP := by
  induction α with
  | atom p =>
    intro k σ
    simp [ltlbpEvalAt, sat_bfoNextIter, BoundedFutureOnly.toLTLP_atom, LTLBP.toLTLP_atom]
  | not α ih =>
    intro k σ
    simp only [ltlbpEvalAt, BoundedFutureOnly.toLTLP_not, LTLBP.toLTLP_not, LTLP.sat_not]
    exact not_congr (ih k σ)
  | or α₁ α₂ ih₁ ih₂ =>
    intro k σ
    simp only [ltlbpEvalAt, BoundedFutureOnly.toLTLP_or, LTLBP.toLTLP_or, LTLP.sat_or]
    exact or_congr (ih₁ k σ) (ih₂ k σ)
  | and α₁ α₂ ih₁ ih₂ =>
    intro k σ
    simp only [ltlbpEvalAt, sat_bfoAnd, LTLBP.toLTLP_and, LTLP.sat_and]
    exact and_congr (ih₁ k σ) (ih₂ k σ)
  | yesterday α ih =>
    intro k σ
    rw [LTLBP.toLTLP_yesterday, LTLP.sat_yesterday]
    dsimp only [ltlbpEvalAt]
    split_ifs with hk
    · simp [hk, ih (k - 1) σ]
    · simp [hk, sat_bfoBot]
  | boundedSince a b α₁ α₂ ih₁ ih₂ =>
    intro k σ
    rw [LTLBP.toLTLP_boundedSince, sat_boundedSinceToLTLP]
    dsimp only [ltlbpEvalAt]
    split_ifs with hab
    · rw [sat_bfoBigOr]
      constructor
      · rintro ⟨ψ, hψ, hsat⟩
        rw [List.mem_map] at hψ
        obtain ⟨r, hr, rfl⟩ := hψ
        rw [List.mem_range] at hr
        simp only [sat_bfoAnd, sat_bfoBigAnd, List.mem_map, List.mem_range,
          forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hsat
        refine ⟨a + r, by omega, by omega, by omega, (ih₂ _ σ).1 hsat.1, fun j hj =>
          (ih₁ _ σ).1 (hsat.2 j hj)⟩
      · rintro ⟨i, hai, hib, hik, h₂, h₁⟩
        refine ⟨_, List.mem_map.2 ⟨i - a, List.mem_range.2 (by omega), rfl⟩, ?_⟩
        simp only [sat_bfoAnd, sat_bfoBigAnd, List.mem_map, List.mem_range,
          forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        have hi_eq : a + (i - a) = i := by omega
        exact ⟨by rw [hi_eq]; exact (ih₂ _ σ).2 h₂,
          fun j hj => (ih₁ _ σ).2 (h₁ j (by omega))⟩
    · rw [sat_bfoBot]
      simp only [false_iff, not_exists, not_and]
      intro i hai hib hik; omega

private def flatNextIter : ℕ → FlatFutureOnly AP → FlatFutureOnly AP
  | 0, φ => φ
  | n + 1, φ => .next (flatNextIter n φ)

private theorem sat_flatNextIter (σ : ωSequence (Set AP)) (t n : ℕ) (φ : FlatFutureOnly AP) :
    LTLP.sat σ t (flatNextIter n φ).toFutureOnly.toLTLP ↔
      LTLP.sat σ (t + n) φ.toFutureOnly.toLTLP := by
  induction n generalizing t with
  | zero => simp [flatNextIter]
  | succ n ih =>
    simp only [flatNextIter, FlatFutureOnly.toFutureOnly_next, FutureOnly.toLTLP_next,
      LTLP.sat_next, ih]
    rw [show t + 1 + n = t + (n + 1) by omega]

private def unrollReleaseFlat (α β : LTLBP AP) : ℕ → ℕ → FlatLTLEBR AP
  | 0, k =>
    let d := max α.depth β.depth
    .future (flatNextIter (k - d) (.release (ltlbpShiftForward d α) (ltlbpShiftForward d β)))
  | n + 1, k =>
    .and (.future (.bounded (ltlbpEvalAt k β)))
      (.or (.future (.bounded (ltlbpEvalAt k α))) (unrollReleaseFlat α β n (k + 1)))

private theorem sat_unrollReleaseFlat (α β : LTLBP AP) (σ : ωSequence (Set AP)) :
    ∀ (n k : ℕ), max α.depth β.depth ≤ k + n →
      (LTLP.sat σ 0 (unrollReleaseFlat α β n k).toLTLEBR.toLTLP ↔
        LTLP.sat σ k (.release α.toLTLP β.toLTLP)) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    let d := max α.depth β.depth
    have hd : d ≤ k := by omega
    simp only [unrollReleaseFlat, FlatLTLEBR.toLTLEBR_future, LTLEBR.toLTLP_future,
      sat_flatNextIter, Nat.zero_add, FlatFutureOnly.toFutureOnly_release,
      FutureOnly.toLTLP_release, FutureOnly.toLTLP_bounded, LTLP.sat_release_iff_forall]
    constructor
    · intro h j hkj
      rcases h (j - d) (by omega) with h2 | ⟨s, hks, hsj, h1⟩
      · left
        have := (sat_ltlbpShiftForward β d (le_max_right _ _) σ (j - d)).1 h2
        rwa [show j - d + d = j by omega] at this
      · right
        refine ⟨s + d, by omega, by omega, ?_⟩
        exact (sat_ltlbpShiftForward α d (le_max_left _ _) σ s).1 h1
    · intro h j hkj
      rcases h (j + d) (by omega) with h2 | ⟨s, hks, hsj, h1⟩
      · exact Or.inl ((sat_ltlbpShiftForward β d (le_max_right _ _) σ j).2 h2)
      · refine Or.inr ⟨s - d, by omega, by omega, ?_⟩
        have h1' : LTLP.sat σ (s - d + d) α.toLTLP := by rwa [show s - d + d = s by omega]
        exact (sat_ltlbpShiftForward α d (le_max_left _ _) σ (s - d)).2 h1'
  | succ n ih =>
    intro k hk
    simp only [unrollReleaseFlat, FlatLTLEBR.toLTLEBR_and, FlatLTLEBR.toLTLEBR_or,
      FlatLTLEBR.toLTLEBR_future, LTLEBR.toLTLP_and, LTLEBR.toLTLP_or, LTLEBR.toLTLP_future,
      FlatFutureOnly.toFutureOnly_bounded, FutureOnly.toLTLP_bounded,
      LTLP.sat_and, LTLP.sat_or, sat_ltlbpEvalAt, ih (k + 1) (by omega),
      LTLP.sat_release_iff_forall]
    constructor
    · rintro ⟨hβk, hαk | hnext⟩ j hkj
      · rcases eq_or_lt_of_le hkj with rfl | hlt
        · exact Or.inl hβk
        · exact Or.inr ⟨k, le_rfl, hlt, hαk⟩
      · rcases eq_or_lt_of_le hkj with rfl | hlt
        · exact Or.inl hβk
        · rcases hnext j (by omega) with h2 | ⟨s, hs1, hs2, h1⟩
          · exact Or.inl h2
          · exact Or.inr ⟨s, by omega, hs2, h1⟩
    · intro h
      refine ⟨?_, ?_⟩
      · rcases h k le_rfl with h2 | ⟨s, hs1, hs2, _⟩
        · exact h2
        · omega
      · by_cases hαk : LTLP.sat σ k α.toLTLP
        · exact Or.inl hαk
        · right
          intro j hkj
          rcases h j (by omega) with h2 | ⟨s, hs1, hs2, h1⟩
          · exact Or.inl h2
          · rcases eq_or_lt_of_le hs1 with rfl | hlt
            · exact absurd h1 hαk
            · exact Or.inr ⟨s, by omega, hs2, h1⟩

private def unrollGloballyFlat (α : LTLBP AP) : ℕ → ℕ → FlatLTLEBR AP
  | 0, k =>
    let d := α.depth
    .future (flatNextIter (k - d) (.globally (.bounded (ltlbpShiftForward d α))))
  | n + 1, k =>
    .and (.future (.bounded (ltlbpEvalAt k α))) (unrollGloballyFlat α n (k + 1))

private theorem sat_unrollGloballyFlat (α : LTLBP AP) (σ : ωSequence (Set AP)) :
    ∀ (n k : ℕ), α.depth ≤ k + n →
      (LTLP.sat σ 0 (unrollGloballyFlat α n k).toLTLEBR.toLTLP ↔
        LTLP.sat σ k (.globally α.toLTLP)) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    let d := α.depth
    have hd : d ≤ k := by omega
    simp only [unrollGloballyFlat, FlatLTLEBR.toLTLEBR_future, LTLEBR.toLTLP_future,
      sat_flatNextIter, Nat.zero_add, FlatFutureOnly.toFutureOnly_globally,
      FlatFutureOnly.toFutureOnly_bounded, FutureOnly.toLTLP_globally,
      FutureOnly.toLTLP_bounded, LTLP.sat_globally]
    constructor
    · intro h j hkj
      have := (sat_ltlbpShiftForward α d le_rfl σ (j - d)).1 (h (j - d) (by omega))
      rwa [show j - d + d = j by omega] at this
    · intro h j hkj
      exact (sat_ltlbpShiftForward α d le_rfl σ j).2 (h (j + d) (by omega))
  | succ n ih =>
    intro k hk
    simp only [unrollGloballyFlat, FlatLTLEBR.toLTLEBR_and, FlatLTLEBR.toLTLEBR_future,
      LTLEBR.toLTLP_and, LTLEBR.toLTLP_future, FlatFutureOnly.toFutureOnly_bounded,
      FutureOnly.toLTLP_bounded, LTLP.sat_and, sat_ltlbpEvalAt, ih (k + 1) (by omega),
      LTLP.sat_globally]
    constructor
    · rintro ⟨hk0, hnext⟩ j hkj
      rcases eq_or_lt_of_le hkj with rfl | hlt
      · exact hk0
      · exact hnext j (by omega)
    · intro h
      exact ⟨h k le_rfl, fun j hj => h j (by omega)⟩

/-- Rigorous translation `CanLTLEBR → FlatLTLEBR` (unrolling prefixes up to temporal depth
and forward-shifting `LTLBP` into `LTL_B`). -/
def CanLTLEBR.toFlatLTLEBR : CanLTLEBR AP → FlatLTLEBR AP
  | .past k α => .future (.bounded (ltlbpEvalAt k α))
  | .globally k α => unrollGloballyFlat α (α.depth - k) k
  | .release k α β => unrollReleaseFlat α β (max α.depth β.depth - k) k
  | .and φ₁ φ₂ => .and φ₁.toFlatLTLEBR φ₂.toFlatLTLEBR
  | .or φ₁ φ₂ => .or φ₁.toFlatLTLEBR φ₂.toFlatLTLEBR

theorem CanLTLEBR.lang_toFlatLTLEBR (φ : CanLTLEBR AP) :
    φ.toFlatLTLEBR.lang = φ.lang := by
  apply ωLanguage.mem_ext
  intro σ
  rw [FlatLTLEBR.mem_lang_iff, LTLEBR.mem_lang_iff, CanLTLEBR.mem_lang_iff,
    LTLP.models_iff, LTLP.models_iff]
  induction φ with
  | past k α =>
    simp [toFlatLTLEBR, FlatLTLEBR.toLTLEBR_future, LTLEBR.toLTLP_future,
      FlatFutureOnly.toFutureOnly_bounded, FutureOnly.toLTLP_bounded,
      CanLTLEBR.toLTLP_past, sat_ltlbpEvalAt]
  | globally k α =>
    simp only [toFlatLTLEBR, CanLTLEBR.toLTLP_globally, LTLP.sat_nextIter, Nat.zero_add]
    exact sat_unrollGloballyFlat α σ (α.depth - k) k (by omega)
  | release k α β =>
    simp only [toFlatLTLEBR, CanLTLEBR.toLTLP_release, LTLP.sat_nextIter, Nat.zero_add]
    exact sat_unrollReleaseFlat α β σ (max α.depth β.depth - k) k (by omega)
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [toFlatLTLEBR, FlatLTLEBR.toLTLEBR_and, LTLEBR.toLTLP_and,
      CanLTLEBR.toLTLP_and, LTLP.sat_and, ih₁, ih₂]
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [toFlatLTLEBR, FlatLTLEBR.toLTLEBR_or, LTLEBR.toLTLP_or,
      CanLTLEBR.toLTLP_or, LTLP.sat_or, ih₁, ih₂]

/-- `⟦CanLTLEBR⟧ ⊆ ⟦FlatLTLEBR⟧`. -/
theorem semCanLTLEBR_subset_semFlatLTLEBR : semCanLTLEBR AP ⊆ semFlatLTLEBR AP := by
  intro L hL
  rw [mem_semCanLTLEBR_iff] at hL
  rw [mem_semFlatLTLEBR_iff]
  obtain ⟨φ, rfl⟩ := hL
  exact ⟨φ.toFlatLTLEBR, φ.lang_toFlatLTLEBR.symm⟩

/-- `⟦FlatLTLEBR⟧ ⊆ ⟦LTLEBR⟧`. -/
theorem semFlatLTLEBR_subset_semLTLEBR : semFlatLTLEBR AP ⊆ semLTLEBR AP := by
  intro L hL
  rw [mem_semFlatLTLEBR_iff] at hL
  rw [mem_semLTLEBR_iff]
  obtain ⟨χ, rfl⟩ := hL
  refine ⟨χ.toLTLEBR, ωLanguage.mem_ext fun σ => ?_⟩
  rw [FlatLTLEBR.mem_lang_iff, LTLEBR.mem_lang_iff]

/-- Rigorous proof of the sound direction of Lemma 1 (`lem:futureltlebrcanonform`):
`⟦CanLTLEBR⟧ ⊆ ⟦LTLEBR⟧`. -/
theorem semCanLTLEBR_subset_semLTLEBR : semCanLTLEBR AP ⊆ semLTLEBR AP :=
  semCanLTLEBR_subset_semFlatLTLEBR.trans semFlatLTLEBR_subset_semLTLEBR

/-! ### Part 3: Pastification and Sharp Repairs of Lemma 1 -/

/-- Future lookahead bound `L(ψ)` of a `BoundedFutureOnly` formula. -/
def BoundedFutureOnly.lookahead : BoundedFutureOnly AP → ℕ
  | .atom _ => 0
  | .not ψ => ψ.lookahead
  | .or ψ₁ ψ₂ => max ψ₁.lookahead ψ₂.lookahead
  | .next ψ => 1 + ψ.lookahead
  | .boundedUntil _ b ψ₁ ψ₂ => b + max ψ₁.lookahead ψ₂.lookahead

private def bfoAnyAtom : BoundedFutureOnly AP → AP
  | .atom p => p
  | .not ψ => bfoAnyAtom ψ
  | .or ψ₁ _ => bfoAnyAtom ψ₁
  | .next ψ => bfoAnyAtom ψ
  | .boundedUntil _ _ ψ₁ _ => bfoAnyAtom ψ₁

private def ltlbpBot (p : AP) : LTLBP AP := .not (.or (.atom p) (.not (.atom p)))
private def ltlbpTop (p : AP) : LTLBP AP := .or (.atom p) (.not (.atom p))

private theorem sat_ltlbpBot (σ : ωSequence (Set AP)) (t : ℕ) (p : AP) :
    LTLP.sat σ t (ltlbpBot p).toLTLP ↔ False := by
  simp [ltlbpBot, LTLBP.toLTLP_not, LTLBP.toLTLP_or, LTLBP.toLTLP_atom, LTLP.sat_or, em]

private theorem sat_ltlbpTop (σ : ωSequence (Set AP)) (t : ℕ) (p : AP) :
    LTLP.sat σ t (ltlbpTop p).toLTLP ↔ True := by
  simp [ltlbpTop, LTLBP.toLTLP_or, LTLBP.toLTLP_not, LTLBP.toLTLP_atom, LTLP.sat_or, em]

private def ltlbpBigOr (p : AP) : List (LTLBP AP) → LTLBP AP
  | [] => ltlbpBot p
  | [α] => α
  | α :: rest => .or α (ltlbpBigOr p rest)

private def ltlbpBigAnd (p : AP) : List (LTLBP AP) → LTLBP AP
  | [] => ltlbpTop p
  | [α] => α
  | α :: rest => .and α (ltlbpBigAnd p rest)

private theorem sat_ltlbpBigOr (σ : ωSequence (Set AP)) (t : ℕ) (p : AP) (fs : List (LTLBP AP)) :
    LTLP.sat σ t (ltlbpBigOr p fs).toLTLP ↔ ∃ α ∈ fs, LTLP.sat σ t α.toLTLP := by
  induction fs with
  | nil => simp [ltlbpBigOr, sat_ltlbpBot]
  | cons α rest ih =>
    cases rest with
    | nil => simp [ltlbpBigOr]
    | cons α' tail =>
      simp only [ltlbpBigOr, LTLBP.toLTLP_or, LTLP.sat_or, ih, List.mem_cons, exists_eq_or_imp]

private theorem sat_ltlbpBigAnd (σ : ωSequence (Set AP)) (t : ℕ) (p : AP) (fs : List (LTLBP AP)) :
    LTLP.sat σ t (ltlbpBigAnd p fs).toLTLP ↔ ∀ α ∈ fs, LTLP.sat σ t α.toLTLP := by
  induction fs with
  | nil => simp [ltlbpBigAnd, sat_ltlbpTop]
  | cons α rest ih =>
    cases rest with
    | nil => simp [ltlbpBigAnd]
    | cons α' tail =>
      simp only [ltlbpBigAnd, LTLBP.toLTLP_and, LTLP.sat_and, ih, List.mem_cons, forall_eq_or_imp]

/-- Pastify a `BoundedFutureOnly` formula by offset `off ≥ ψ.lookahead` into `LTLBP`:
evaluating `pastify off ψ` at time `t + off` equals evaluating `ψ` at time `t`. -/
private def pastify : ℕ → BoundedFutureOnly AP → LTLBP AP
  | off, .atom p => LTLBP.yesterdayIter off (.atom p)
  | off, .not ψ => .not (pastify off ψ)
  | off, .or ψ₁ ψ₂ => .or (pastify off ψ₁) (pastify off ψ₂)
  | off, .next ψ => pastify (off - 1) ψ
  | off, .boundedUntil a b ψ₁ ψ₂ =>
    let p := bfoAnyAtom ψ₁
    if a ≤ b then
      ltlbpBigOr p <| (List.range (b + 1 - a)).map fun r =>
        let i := a + r
        .and (pastify (off - i) ψ₂)
          (ltlbpBigAnd p ((List.range i).map fun j => pastify (off - j) ψ₁))
    else ltlbpBot p

private theorem sat_pastify (ψ : BoundedFutureOnly AP) :
    ∀ (off : ℕ), ψ.lookahead ≤ off → ∀ (σ : ωSequence (Set AP)) (t : ℕ),
      LTLP.sat σ (t + off) (pastify off ψ).toLTLP ↔ LTLP.sat σ t ψ.toLTLP := by
  induction ψ with
  | atom p =>
    intro off _ σ t
    simp [pastify, LTLBP.toLTLP_yesterdayIter, LTLP.sat_yesterdayIter,
      LTLBP.toLTLP_atom, BoundedFutureOnly.toLTLP_atom]
  | not ψ ih =>
    intro off hoff σ t
    simp only [pastify, LTLBP.toLTLP_not, BoundedFutureOnly.toLTLP_not, LTLP.sat_not]
    exact not_congr (ih off (by simpa [BoundedFutureOnly.lookahead] using hoff) σ t)
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro off hoff σ t
    simp only [BoundedFutureOnly.lookahead] at hoff
    simp only [pastify, LTLBP.toLTLP_or, BoundedFutureOnly.toLTLP_or, LTLP.sat_or]
    exact or_congr (ih₁ off (le_trans (le_max_left _ _) hoff) σ t)
      (ih₂ off (le_trans (le_max_right _ _) hoff) σ t)
  | next ψ ih =>
    intro off hoff σ t
    simp only [BoundedFutureOnly.lookahead] at hoff
    rw [BoundedFutureOnly.toLTLP_next, LTLP.sat_next]
    dsimp only [pastify]
    rw [show t + off = (t + 1) + (off - 1) by omega]
    exact ih (off - 1) (by omega) σ (t + 1)
  | boundedUntil a b ψ₁ ψ₂ ih₁ ih₂ =>
    intro off hoff σ t
    simp only [BoundedFutureOnly.lookahead] at hoff
    rw [BoundedFutureOnly.toLTLP_boundedUntil, sat_boundedUntilToLTLP]
    dsimp only [pastify]
    split_ifs with hab
    · rw [sat_ltlbpBigOr]
      constructor
      · rintro ⟨α, hα, hsat⟩
        rw [List.mem_map] at hα
        obtain ⟨r, hr, rfl⟩ := hα
        rw [List.mem_range] at hr
        simp only [LTLBP.toLTLP_and, LTLP.sat_and, sat_ltlbpBigAnd, List.mem_map, List.mem_range,
          forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hsat
        refine ⟨a + r, by omega, by omega, ?_, fun j hj => ?_⟩
        · have h2 := hsat.1
          rw [show t + off = (t + (a + r)) + (off - (a + r)) by omega] at h2
          exact (ih₂ (off - (a + r)) (by omega) σ (t + (a + r))).1 h2
        · have h1 := hsat.2 j hj
          rw [show t + off = (t + j) + (off - j) by omega] at h1
          exact (ih₁ (off - j) (by omega) σ (t + j)).1 h1
      · rintro ⟨i, hai, hib, h₂, h₁⟩
        refine ⟨_, List.mem_map.2 ⟨i - a, List.mem_range.2 (by omega), rfl⟩, ?_⟩
        simp only [LTLBP.toLTLP_and, LTLP.sat_and, sat_ltlbpBigAnd, List.mem_map, List.mem_range,
          forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        have hi_eq : a + (i - a) = i := by omega
        refine ⟨?_, fun j hj => ?_⟩
        · rw [hi_eq, show t + off = (t + i) + (off - i) by omega]
          exact (ih₂ (off - i) (by omega) σ (t + i)).2 h₂
        · rw [show t + off = (t + j) + (off - j) by omega]
          exact (ih₁ (off - j) (by omega) σ (t + j)).2 (h₁ j (by omega))
    · rw [sat_ltlbpBot]
      simp only [false_iff, not_exists, not_and]
      intro i hai hib; omega

private def canShift (k : ℕ) : CanLTLEBR AP → CanLTLEBR AP
  | .past r α => .past (k + r) α
  | .globally r α => .globally (k + r) α
  | .release r α β => .release (k + r) α β
  | .and φ₁ φ₂ => .and (canShift k φ₁) (canShift k φ₂)
  | .or φ₁ φ₂ => .or (canShift k φ₁) (canShift k φ₂)

private theorem sat_canShift (φ : CanLTLEBR AP) (σ : ωSequence (Set AP)) (t k : ℕ) :
    LTLP.sat σ t (canShift k φ).toLTLP ↔ LTLP.sat σ (t + k) φ.toLTLP := by
  induction φ with
  | past r α =>
    simp [canShift, CanLTLEBR.toLTLP_past, Nat.add_assoc]
  | globally r α =>
    simp [canShift, CanLTLEBR.toLTLP_globally, Nat.add_assoc]
  | release r α β =>
    simp [canShift, CanLTLEBR.toLTLP_release, Nat.add_assoc]
  | and _ _ ih₁ ih₂ =>
    simp [canShift, CanLTLEBR.toLTLP_and, LTLP.sat_and, ih₁, ih₂]
  | or _ _ ih₁ ih₂ =>
    simp [canShift, CanLTLEBR.toLTLP_or, LTLP.sat_or, ih₁, ih₂]

private def flatGlobally : FlatFutureOnly AP → CanLTLEBR AP
  | .bounded ψ => .globally ψ.lookahead (pastify ψ.lookahead ψ)
  | .and φ₁ φ₂ => .and (flatGlobally φ₁) (flatGlobally φ₂)
  | .next φ => canShift 1 (flatGlobally φ)
  | .globally φ => flatGlobally φ
  | .release _ ψ₂ => .globally ψ₂.lookahead (pastify ψ₂.lookahead ψ₂)

private theorem sat_flatGlobally (φ : FlatFutureOnly AP) (σ : ωSequence (Set AP)) :
    ∀ t : ℕ, LTLP.sat σ t (flatGlobally φ).toLTLP ↔
      LTLP.sat σ t (.globally φ.toFutureOnly.toLTLP) := by
  induction φ with
  | bounded ψ =>
    intro t
    simp only [flatGlobally, CanLTLEBR.toLTLP_globally, LTLP.sat_nextIter, LTLP.sat_globally,
      FlatFutureOnly.toFutureOnly_bounded, FutureOnly.toLTLP_bounded]
    constructor
    · intro h j htj
      have := h (j + ψ.lookahead) (by omega)
      exact (sat_pastify ψ ψ.lookahead le_rfl σ j).1 this
    · intro h j htj
      have h1 := h (j - ψ.lookahead) (by omega)
      have h2 := (sat_pastify ψ ψ.lookahead le_rfl σ (j - ψ.lookahead)).2 h1
      rwa [show j - ψ.lookahead + ψ.lookahead = j by omega] at h2
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro t
    simp only [flatGlobally, CanLTLEBR.toLTLP_and, LTLP.sat_and, ih₁, ih₂,
      FlatFutureOnly.toFutureOnly_and, FutureOnly.toLTLP_and, LTLP.sat_globally]
    exact ⟨fun ⟨h1, h2⟩ j hj => ⟨h1 j hj, h2 j hj⟩,
      fun h => ⟨fun j hj => (h j hj).1, fun j hj => (h j hj).2⟩⟩
  | next φ ih =>
    intro t
    rw [flatGlobally, sat_canShift, ih (t + 1)]
    simp only [FlatFutureOnly.toFutureOnly_next, FutureOnly.toLTLP_next,
      LTLP.sat_globally, LTLP.sat_next]
    exact ⟨fun h j htj => h (j + 1) (by omega), fun h j htj => by
      have := h (j - 1) (by omega); rwa [show j - 1 + 1 = j by omega] at this⟩
  | globally φ ih =>
    intro t
    rw [flatGlobally, ih t]
    simp only [FlatFutureOnly.toFutureOnly_globally, FutureOnly.toLTLP_globally,
      LTLP.sat_globally]
    exact ⟨fun h j htj m hjm => h m (le_trans htj hjm), fun h j htj => h j htj j le_rfl⟩
  | release ψ₁ ψ₂ =>
    intro t
    simp only [flatGlobally, CanLTLEBR.toLTLP_globally, LTLP.sat_nextIter, LTLP.sat_globally,
      FlatFutureOnly.toFutureOnly_release, FutureOnly.toLTLP_release,
      FutureOnly.toLTLP_bounded, LTLP.sat_release_iff_forall]
    constructor
    · intro h j htj m hjm
      left
      have h1 := h (m + ψ₂.lookahead) (by omega)
      exact (sat_pastify ψ₂ ψ₂.lookahead le_rfl σ m).1 h1
    · intro h j htj
      have h1 := h (j - ψ₂.lookahead) (by omega) (j - ψ₂.lookahead) le_rfl
      rcases h1 with h2 | ⟨s, hs1, hs2, _⟩
      · have h3 := (sat_pastify ψ₂ ψ₂.lookahead le_rfl σ (j - ψ₂.lookahead)).2 h2
        rwa [show j - ψ₂.lookahead + ψ₂.lookahead = j by omega] at h3
      · omega

private def flatFutureToCan : FlatFutureOnly AP → CanLTLEBR AP
  | .bounded ψ => .past ψ.lookahead (pastify ψ.lookahead ψ)
  | .and φ₁ φ₂ => .and (flatFutureToCan φ₁) (flatFutureToCan φ₂)
  | .next φ => canShift 1 (flatFutureToCan φ)
  | .globally φ => flatGlobally φ
  | .release ψ₁ ψ₂ =>
    let d := max ψ₁.lookahead ψ₂.lookahead
    .release d (pastify d ψ₁) (pastify d ψ₂)

private theorem sat_flatFutureToCan (φ : FlatFutureOnly AP) (σ : ωSequence (Set AP)) :
    ∀ t : ℕ, LTLP.sat σ t (flatFutureToCan φ).toLTLP ↔
      LTLP.sat σ t φ.toFutureOnly.toLTLP := by
  induction φ with
  | bounded ψ =>
    intro t
    simp only [flatFutureToCan, CanLTLEBR.toLTLP_past, LTLP.sat_nextIter,
      FlatFutureOnly.toFutureOnly_bounded, FutureOnly.toLTLP_bounded]
    exact sat_pastify ψ ψ.lookahead le_rfl σ t
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro t
    simp only [flatFutureToCan, CanLTLEBR.toLTLP_and, LTLP.sat_and, ih₁, ih₂,
      FlatFutureOnly.toFutureOnly_and, FutureOnly.toLTLP_and]
  | next φ ih =>
    intro t
    rw [flatFutureToCan, sat_canShift, ih (t + 1), FlatFutureOnly.toFutureOnly_next,
      FutureOnly.toLTLP_next, LTLP.sat_next]
  | globally φ =>
    intro t
    rw [flatFutureToCan, sat_flatGlobally, FlatFutureOnly.toFutureOnly_globally,
      FutureOnly.toLTLP_globally]
  | release ψ₁ ψ₂ =>
    intro t
    let d := max ψ₁.lookahead ψ₂.lookahead
    simp only [flatFutureToCan, CanLTLEBR.toLTLP_release, LTLP.sat_nextIter,
      FlatFutureOnly.toFutureOnly_release, FutureOnly.toLTLP_release,
      FutureOnly.toLTLP_bounded, LTLP.sat_release_iff_forall]
    constructor
    · intro h j htj
      rcases h (j + d) (by omega) with h2 | ⟨s, hts, hsj, h1⟩
      · exact Or.inl ((sat_pastify ψ₂ d (le_max_right _ _) σ j).1 h2)
      · refine Or.inr ⟨s - d, by omega, by omega, ?_⟩
        have h1' : LTLP.sat σ (s - d + d) (pastify d ψ₁).toLTLP := by
          rwa [show s - d + d = s by omega]
        exact (sat_pastify ψ₁ d (le_max_left _ _) σ (s - d)).1 h1'
    · intro h j htj
      rcases h (j - d) (by omega) with h2 | ⟨s, hts, hsj, h1⟩
      · left
        have h2' := (sat_pastify ψ₂ d (le_max_right _ _) σ (j - d)).2 h2
        rwa [show j - d + d = j by omega] at h2'
      · exact Or.inr ⟨s + d, by omega, by omega,
          (sat_pastify ψ₁ d (le_max_left _ _) σ s).2 h1⟩

private def flatToCan : FlatLTLEBR AP → CanLTLEBR AP
  | .future φ => flatFutureToCan φ
  | .or χ₁ χ₂ => .or (flatToCan χ₁) (flatToCan χ₂)
  | .and χ₁ χ₂ => .and (flatToCan χ₁) (flatToCan χ₂)

/-- **Case 1 sharp repair of Lemma 1 (flat-release characterization)**: `CanLTLEBR` has the exact
same expressive power as the flat-release fragment `FlatLTLEBR`. -/
theorem semFlatLTLEBR_eq_semCanLTLEBR : semFlatLTLEBR AP = semCanLTLEBR AP := by
  refine Set.Subset.antisymm ?_ semCanLTLEBR_subset_semFlatLTLEBR
  intro L hL
  rw [mem_semFlatLTLEBR_iff] at hL
  rw [mem_semCanLTLEBR_iff]
  obtain ⟨χ, rfl⟩ := hL
  refine ⟨flatToCan χ, ωLanguage.mem_ext fun σ => ?_⟩
  rw [FlatLTLEBR.mem_lang_iff, LTLEBR.mem_lang_iff, CanLTLEBR.mem_lang_iff,
    LTLP.models_iff, LTLP.models_iff]
  induction χ with
  | future φ =>
    rw [flatToCan, FlatLTLEBR.toLTLEBR_future, LTLEBR.toLTLP_future]
    exact (sat_flatFutureToCan φ σ 0).symm
  | or _ _ ih₁ ih₂ =>
    simp only [flatToCan, FlatLTLEBR.toLTLEBR_or, LTLEBR.toLTLP_or, CanLTLEBR.toLTLP_or,
      LTLP.sat_or, ih₁, ih₂]
  | and _ _ ih₁ ih₂ =>
    simp only [flatToCan, FlatLTLEBR.toLTLEBR_and, LTLEBR.toLTLP_and, CanLTLEBR.toLTLP_and,
      LTLP.sat_and, ih₁, ih₂]

/-! #### Exact Nested Canonical Form for Full `LTLEBR` (`semLTLEBR = semNestedCanLTLEBR`) -/

private def nestedShift (k : ℕ) : NestedCanLTLEBR AP → NestedCanLTLEBR AP
  | .bounded r ψ => .bounded (k + r) ψ
  | .globally r ψ => .globally (k + r) ψ
  | .chain r c => .chain (k + r) c
  | .and φ₁ φ₂ => .and (nestedShift k φ₁) (nestedShift k φ₂)
  | .or φ₁ φ₂ => .or (nestedShift k φ₁) (nestedShift k φ₂)

private theorem sat_nestedShift (φ : NestedCanLTLEBR AP) (σ : ωSequence (Set AP)) (t k : ℕ) :
    LTLP.sat σ t (nestedShift k φ).toLTLEBR.toLTLP ↔
      LTLP.sat σ (t + k) φ.toLTLEBR.toLTLP := by
  induction φ with
  | bounded r ψ =>
    simp [nestedShift, NestedCanLTLEBR.toLTLEBR_bounded, LTLEBR.toLTLP_future, Nat.add_assoc]
  | globally r ψ =>
    simp [nestedShift, NestedCanLTLEBR.toLTLEBR_globally, LTLEBR.toLTLP_future, Nat.add_assoc]
  | chain r c =>
    simp [nestedShift, NestedCanLTLEBR.toLTLEBR_chain, LTLEBR.toLTLP_future, Nat.add_assoc]
  | and _ _ ih₁ ih₂ =>
    simp [nestedShift, NestedCanLTLEBR.toLTLEBR_and, LTLEBR.toLTLP_and, LTLP.sat_and, ih₁, ih₂]
  | or _ _ ih₁ ih₂ =>
    simp [nestedShift, NestedCanLTLEBR.toLTLEBR_or, LTLEBR.toLTLP_or, LTLP.sat_or, ih₁, ih₂]

private def nestedGlobally : FutureOnly AP → NestedCanLTLEBR AP
  | .bounded ψ => .globally 0 ψ
  | .and φ₁ φ₂ => .and (nestedGlobally φ₁) (nestedGlobally φ₂)
  | .next φ => nestedShift 1 (nestedGlobally φ)
  | .globally φ => nestedGlobally φ
  | .release _ φ => nestedGlobally φ

private theorem sat_nestedGlobally (φ : FutureOnly AP) (σ : ωSequence (Set AP)) :
    ∀ t : ℕ, LTLP.sat σ t (nestedGlobally φ).toLTLEBR.toLTLP ↔
      LTLP.sat σ t (.globally φ.toLTLP) := by
  induction φ with
  | bounded ψ =>
    intro t
    simp [nestedGlobally, NestedCanLTLEBR.toLTLEBR_globally, LTLEBR.toLTLP_future,
      FutureOnly.toLTLP_globally, FutureOnly.toLTLP_bounded]
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro t
    simp only [nestedGlobally, NestedCanLTLEBR.toLTLEBR_and, LTLEBR.toLTLP_and,
      FutureOnly.toLTLP_and, LTLP.sat_and, LTLP.sat_globally, ih₁, ih₂]
    exact ⟨fun ⟨h1, h2⟩ j hj => ⟨h1 j hj, h2 j hj⟩,
      fun h => ⟨fun j hj => (h j hj).1, fun j hj => (h j hj).2⟩⟩
  | next φ ih =>
    intro t
    rw [nestedGlobally, sat_nestedShift, ih (t + 1)]
    simp only [FutureOnly.toLTLP_next, LTLP.sat_globally, LTLP.sat_next]
    exact ⟨fun h j hj => h (j + 1) (by omega), fun h j hj => by
      have := h (j - 1) (by omega); rwa [show j - 1 + 1 = j by omega] at this⟩
  | globally φ ih =>
    intro t
    rw [nestedGlobally, ih t]
    simp only [FutureOnly.toLTLP_globally, LTLP.sat_globally]
    exact ⟨fun h j hj m hm => h m (le_trans hj hm), fun h j hj => h j hj j le_rfl⟩
  | release ψ φ ih =>
    intro t
    rw [nestedGlobally, ih t]
    simp only [FutureOnly.toLTLP_release, LTLP.sat_globally, LTLP.sat_release_iff_forall]
    constructor
    · intro h j hj m hm; exact Or.inl (h m (le_trans hj hm))
    · intro h j hj
      rcases h j hj j le_rfl with h2 | ⟨s, hs1, hs2, _⟩
      · exact h2
      · omega

/-- Prepend a release `ψ R _` onto a `NestedCanLTLEBR` formula built from `bounded`/`globally`/
`chain`/`and` (since `ψ R (A ∧ B) ≡ (ψ R A) ∧ (ψ R B)` and `ψ R (X^k G β) ≡ X^k G β`). -/
private def nestedRelease (ψ : BoundedFutureOnly AP) : NestedCanLTLEBR AP → NestedCanLTLEBR AP
  | .bounded r β => .chain 0 (.cons ψ r (.base β))
  | .globally r β => .globally r β
  | .chain r c => .chain 0 (.cons ψ r c)
  | .and φ₁ φ₂ => .and (nestedRelease ψ φ₁) (nestedRelease ψ φ₂)
  | .or φ₁ φ₂ => .or (nestedRelease ψ φ₁) (nestedRelease ψ φ₂)

/-- Predicate asserting a `NestedCanLTLEBR` formula has no `or` (for `FutureOnly`). -/
private def NestedCanLTLEBR.IsConjunctive : NestedCanLTLEBR AP → Prop
  | .bounded _ _ | .globally _ _ | .chain _ _ => True
  | .and φ₁ φ₂ => φ₁.IsConjunctive ∧ φ₂.IsConjunctive
  | .or _ _ => False

private theorem isConjunctive_nestedShift (k : ℕ) {φ : NestedCanLTLEBR AP}
    (h : φ.IsConjunctive) : (nestedShift k φ).IsConjunctive := by
  induction φ with
  | bounded _ _ | globally _ _ | chain _ _ => trivial
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or _ _ => exact False.elim h

private theorem isConjunctive_nestedGlobally (φ : FutureOnly AP) :
    (nestedGlobally φ).IsConjunctive := by
  induction φ with
  | bounded _ => trivial
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | next _ ih => exact isConjunctive_nestedShift 1 ih
  | globally _ ih => exact ih
  | release _ _ ih => exact ih

private theorem isConjunctive_nestedRelease (ψ : BoundedFutureOnly AP) {φ : NestedCanLTLEBR AP}
    (h : φ.IsConjunctive) : (nestedRelease ψ φ).IsConjunctive := by
  induction φ with
  | bounded _ _ | globally _ _ | chain _ _ => trivial
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or _ _ => exact False.elim h

private theorem sat_nestedRelease (ψ : BoundedFutureOnly AP) {φ : NestedCanLTLEBR AP}
    (h : φ.IsConjunctive) (σ : ωSequence (Set AP)) (t : ℕ) :
    LTLP.sat σ t (nestedRelease ψ φ).toLTLEBR.toLTLP ↔
      LTLP.sat σ t (.release ψ.toLTLP φ.toLTLEBR.toLTLP) := by
  induction φ with
  | bounded r β =>
    simp [nestedRelease, NestedCanLTLEBR.toLTLEBR_chain, NestedCanLTLEBR.toLTLEBR_bounded,
      LTLEBR.toLTLP_future, ReleaseChain.toFutureOnly_cons, ReleaseChain.toFutureOnly_base,
      FutureOnly.toLTLP_release]
  | globally r β =>
    simp only [nestedRelease, NestedCanLTLEBR.toLTLEBR_globally, LTLEBR.toLTLP_future,
      FutureOnly.sat_nextIter, FutureOnly.toLTLP_globally, FutureOnly.toLTLP_bounded,
      LTLP.sat_globally, LTLP.sat_release_iff_forall]
    constructor
    · intro hg j htj
      exact Or.inl fun m hm => hg m (by omega)
    · intro hrel m hm
      rcases hrel t le_rfl with hg | ⟨s, hs1, hs2, _⟩
      · exact hg m hm
      · omega
  | chain r c =>
    simp [nestedRelease, NestedCanLTLEBR.toLTLEBR_chain, LTLEBR.toLTLP_future,
      ReleaseChain.toFutureOnly_cons, FutureOnly.toLTLP_release]
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [nestedRelease, NestedCanLTLEBR.toLTLEBR_and, LTLEBR.toLTLP_and, LTLP.sat_and,
      ih₁ h.1, ih₂ h.2, LTLP.sat_release_iff_forall]
    constructor
    · rintro ⟨h1, h2⟩ j htj
      rcases h1 j htj with ha | hex
      · rcases h2 j htj with hb | hex2
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inr hex2
      · exact Or.inr hex
    · intro hrel
      refine ⟨fun j htj => ?_, fun j htj => ?_⟩
      · rcases hrel j htj with ⟨ha, _⟩ | hex
        · exact Or.inl ha
        · exact Or.inr hex
      · rcases hrel j htj with ⟨_, hb⟩ | hex
        · exact Or.inl hb
        · exact Or.inr hex
  | or _ _ => exact False.elim h

private def futureOnlyToNested : FutureOnly AP → NestedCanLTLEBR AP
  | .bounded ψ => .bounded 0 ψ
  | .and φ₁ φ₂ => .and (futureOnlyToNested φ₁) (futureOnlyToNested φ₂)
  | .next φ => nestedShift 1 (futureOnlyToNested φ)
  | .globally φ => nestedGlobally φ
  | .release ψ φ => nestedRelease ψ (futureOnlyToNested φ)

private theorem isConjunctive_futureOnlyToNested (φ : FutureOnly AP) :
    (futureOnlyToNested φ).IsConjunctive := by
  induction φ with
  | bounded _ => trivial
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | next _ ih => exact isConjunctive_nestedShift 1 ih
  | globally φ => exact isConjunctive_nestedGlobally φ
  | release ψ _ ih => exact isConjunctive_nestedRelease ψ ih

private theorem sat_futureOnlyToNested (φ : FutureOnly AP) (σ : ωSequence (Set AP)) :
    ∀ t : ℕ, LTLP.sat σ t (futureOnlyToNested φ).toLTLEBR.toLTLP ↔
      LTLP.sat σ t φ.toLTLP := by
  induction φ with
  | bounded ψ =>
    intro t
    simp [futureOnlyToNested, NestedCanLTLEBR.toLTLEBR_bounded, LTLEBR.toLTLP_future]
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro t
    simp [futureOnlyToNested, NestedCanLTLEBR.toLTLEBR_and, LTLEBR.toLTLP_and,
      FutureOnly.toLTLP_and, LTLP.sat_and, ih₁, ih₂]
  | next φ ih =>
    intro t
    rw [futureOnlyToNested, sat_nestedShift, ih (t + 1), FutureOnly.toLTLP_next, LTLP.sat_next]
  | globally φ =>
    intro t
    rw [futureOnlyToNested, sat_nestedGlobally, FutureOnly.toLTLP_globally]
  | release ψ φ ih =>
    intro t
    rw [futureOnlyToNested, sat_nestedRelease ψ (isConjunctive_futureOnlyToNested φ),
      FutureOnly.toLTLP_release, LTLP.sat_release_iff_forall, LTLP.sat_release_iff_forall]
    exact forall_congr' fun j => imp_congr_right fun _ => or_congr_left (ih j)

/-- Exact canonicalization `LTLEBR → NestedCanLTLEBR`. -/
def LTLEBR.toNestedCan : LTLEBR AP → NestedCanLTLEBR AP
  | .future φ => futureOnlyToNested φ
  | .or χ₁ χ₂ => .or χ₁.toNestedCan χ₂.toNestedCan
  | .and χ₁ χ₂ => .and χ₁.toNestedCan χ₂.toNestedCan

theorem LTLEBR.lang_toNestedCan (χ : LTLEBR AP) : χ.toNestedCan.lang = χ.lang := by
  apply ωLanguage.mem_ext
  intro σ
  rw [NestedCanLTLEBR.mem_lang_iff, LTLEBR.mem_lang_iff, LTLEBR.mem_lang_iff,
    LTLP.models_iff, LTLP.models_iff]
  induction χ with
  | future φ =>
    rw [toNestedCan, LTLEBR.toLTLP_future]
    exact sat_futureOnlyToNested φ σ 0
  | or _ _ ih₁ ih₂ =>
    simp [toNestedCan, NestedCanLTLEBR.toLTLEBR_or, LTLEBR.toLTLP_or, LTLP.sat_or, ih₁, ih₂]
  | and _ _ ih₁ ih₂ =>
    simp [toNestedCan, NestedCanLTLEBR.toLTLEBR_and, LTLEBR.toLTLP_and, LTLP.sat_and, ih₁, ih₂]

/-- **Case 1 sharp repair of Lemma 1 (full `LTLEBR` characterization)**: `NestedCanLTLEBR` has
the exact same expressive power as full `LTLEBR` (`⟦LTLEBR⟧ = ⟦NestedCanLTLEBR⟧`). -/
theorem semLTLEBR_eq_semNestedCanLTLEBR : semLTLEBR AP = semNestedCanLTLEBR AP := by
  ext L
  rw [mem_semLTLEBR_iff, mem_semNestedCanLTLEBR_iff]
  constructor
  · rintro ⟨χ, rfl⟩
    exact ⟨χ.toNestedCan, χ.lang_toNestedCan.symm⟩
  · rintro ⟨φ, rfl⟩
    refine ⟨φ.toLTLEBR, ωLanguage.mem_ext fun σ => ?_⟩
    rw [NestedCanLTLEBR.mem_lang_iff, LTLEBR.mem_lang_iff]

/-! ### Part 4: Public Counterexample to Literal Lemma 1 (`main.tex:934-937`) -/

/-- Nested-release `LTLEBR` witness formula `(p₁ ∧ ¬p₂) R ((¬p₁ ∧ p₂) R (p₁ ∨ p₂))`. -/
def nestedReleaseWitness (p₁ p₂ : AP) : LTLEBR AP :=
  .future (.release (bfoAnd (.atom p₁) (.not (.atom p₂)))
    (.release (bfoAnd (.not (.atom p₁)) (.atom p₂)) (.bounded (.or (.atom p₁) (.atom p₂)))))

private def lemma1TraceNO (p₁ p₂ : AP) (i j ℓ : ℕ) : ωSequence (Set AP) :=
  ωSequence.mk fun t =>
    if t = i then {p₂}
    else if t = j then {p₁}
    else if t < ℓ then {p₁, p₂}
    else ∅

private def lemma1TraceYES (p₁ p₂ : AP) (i j k ℓ : ℕ) : ωSequence (Set AP) :=
  ωSequence.mk fun t =>
    if t = i ∨ t = k then {p₂}
    else if t = j then {p₁}
    else if t < ℓ then {p₁, p₂}
    else ∅

private theorem sat_nestedReleaseWitness_YES {p₁ p₂ : AP} (hne : p₁ ≠ p₂)
    {i j k ℓ : ℕ} (hij : i < j) (hjk : j < k) (hkℓ : k < ℓ) :
    lemma1TraceYES p₁ p₂ i j k ℓ ∈ (nestedReleaseWitness p₁ p₂).lang := by
  rw [LTLEBR.mem_lang_iff, LTLP.models_iff]
  simp only [nestedReleaseWitness, LTLEBR.toLTLP_future, FutureOnly.toLTLP_release,
    FutureOnly.toLTLP_bounded, BoundedFutureOnly.toLTLP_or, BoundedFutureOnly.toLTLP_not,
    BoundedFutureOnly.toLTLP_atom, LTLP.sat_release_iff_forall, sat_bfoAnd, LTLP.sat_not,
    LTLP.sat_or, LTLP.sat_atom]
  intro t _
  by_cases htj : j < t
  · right
    refine ⟨j, Nat.zero_le j, htj, ?_⟩
    have hneq1 : ¬ (j = i ∨ j = k) := by omega
    simp [lemma1TraceYES, hneq1, Ne.symm hne]
  · left
    intro m htm
    by_cases hmℓ : m < ℓ
    · left
      dsimp only [lemma1TraceYES, ωSequence.get_fun]
      split_ifs with h1 h2
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inl (Or.inl rfl)
    · right
      refine ⟨k, by omega, by omega, ?_⟩
      simp [lemma1TraceYES, hne]

private theorem not_sat_nestedReleaseWitness_NO {p₁ p₂ : AP} (hne : p₁ ≠ p₂)
    {i j ℓ : ℕ} (hij : i < j) (hjℓ : j < ℓ) :
    lemma1TraceNO p₁ p₂ i j ℓ ∉ (nestedReleaseWitness p₁ p₂).lang := by
  rw [LTLEBR.mem_lang_iff, LTLP.models_iff]
  simp only [nestedReleaseWitness, LTLEBR.toLTLP_future, FutureOnly.toLTLP_release,
    FutureOnly.toLTLP_bounded, BoundedFutureOnly.toLTLP_or, BoundedFutureOnly.toLTLP_not,
    BoundedFutureOnly.toLTLP_atom, LTLP.sat_release_iff_forall, sat_bfoAnd, LTLP.sat_not,
    LTLP.sat_or, LTLP.sat_atom]
  intro h
  rcases h j (Nat.zero_le j) with hrel | ⟨s, _, hsj, hs1, hs2⟩
  · rcases hrel ℓ (le_of_lt hjℓ) with hC | ⟨s, hjs, hsℓ, hs1, hs2⟩
    · have hne1 : ℓ ≠ i := by omega
      have hne2 : ℓ ≠ j := by omega
      simp [lemma1TraceNO, hne1, hne2] at hC
    · have hne1 : s ≠ i := by omega
      dsimp only [lemma1TraceNO, ωSequence.get_fun] at hs1 hs2
      rw [ite_eq_right_iff.2 fun h => absurd h hne1] at hs1 hs2
      split_ifs at hs1 hs2 with hsj'
      · exact absurd hs2 (by simp [hne.symm])
      · exact hs1 (Or.inl rfl)
  · have hne2 : s ≠ j := by omega
    have hslt : s < ℓ := lt_trans hsj hjℓ
    dsimp only [lemma1TraceNO, ωSequence.get_fun] at hs1 hs2
    split_ifs at hs1 hs2 with hsi
    · exact absurd hs1 (by simp [hne])
    · exact hs2 (Or.inr rfl)

private theorem canLTLEBR_indistinguishable_lemma1 {p₁ p₂ : AP} (ψ : CanLTLEBR AP) :
    let m := ψ.nextDepth
    let d := ψ.pastDepth
    let i := m + d + 2
    let j := i + d + 2
    let k := j + d + 2
    let ℓ := k + d + 2
    lemma1TraceNO p₁ p₂ i j ℓ ∈ ψ.lang ↔ lemma1TraceYES p₁ p₂ i j k ℓ ∈ ψ.lang := by
  intro m d i j k ℓ
  set σN := lemma1TraceNO p₁ p₂ i j ℓ
  set σY := lemma1TraceYES p₁ p₂ i j k ℓ
  have hpref : ∀ t < k, σN t = σY t := by
    intro t ht
    dsimp only [σN, σY, lemma1TraceNO, lemma1TraceYES, ωSequence.get_fun]
    have htk : t ≠ k := by omega
    by_cases hti : t = i <;> simp [hti, htk]
  have hsuff : ∀ t, k < t → σN t = σY t := by
    intro t ht
    dsimp only [σN, σY, lemma1TraceNO, lemma1TraceYES, ωSequence.get_fun]
    have hti : t ≠ i := by omega
    have htk : t ≠ k := by omega
    simp [hti, htk]
  have hwin_lt : ∀ n, n < k → σN.extract (n - d) (n + 1) = σY.extract (n - d) (n + 1) := by
    intro n hn
    apply List.ext_getElem (by simp [ωSequence.length_extract])
    intro t h1 h2
    rw [ωSequence.length_extract] at h1
    rw [ωSequence.get_extract (by omega), ωSequence.get_extract (by omega)]
    exact hpref _ (by omega)
  have hwin_gt : ∀ n, k + d < n → σN.extract (n - d) (n + 1) = σY.extract (n - d) (n + 1) := by
    intro n hn
    apply List.ext_getElem (by simp [ωSequence.length_extract])
    intro t h1 h2
    rw [ωSequence.length_extract] at h1
    rw [ωSequence.get_extract (by omega), ωSequence.get_extract (by omega)]
    exact hsuff _ (by omega)
  have hwin_mid_Y : ∀ n, k ≤ n → n ≤ k + d →
      σY.extract (n - d) (n + 1) = σN.extract ((n - k + i) - d) ((n - k + i) + 1) := by
    intro n hn1 hn2
    apply List.ext_getElem (by simp only [ωSequence.length_extract]; omega)
    intro t h1 h2
    rw [ωSequence.length_extract] at h1
    rw [ωSequence.get_extract (by omega), ωSequence.get_extract (by omega)]
    dsimp only [σN, σY, lemma1TraceNO, lemma1TraceYES, ωSequence.get_fun]
    have h1lt : n - d + t < ℓ := by omega
    have h2lt : n - k + i - d + t < ℓ := by omega
    have h1ni : n - d + t ≠ i := by omega
    have h1nj : n - d + t ≠ j := by omega
    have h2nj : n - k + i - d + t ≠ j := by omega
    have hiff : n - d + t = k ↔ n - k + i - d + t = i := by omega
    by_cases htk : n - d + t = k
    · have hti : n - k + i - d + t = i := hiff.1 htk
      simp [htk, hti]
    · have hti : n - k + i - d + t ≠ i := fun h => htk (hiff.2 h)
      simp [h1ni, htk, h1nj, h1lt, hti, h2nj, h2lt]
  have hwin_mid_N : ∀ n, k ≤ n → n ≤ k + d →
      σN.extract (n - d) (n + 1) = σY.extract ((i - 1) - d) ((i - 1) + 1) := by
    intro n hn1 hn2
    apply List.ext_getElem (by simp only [ωSequence.length_extract]; omega)
    intro t h1 h2
    rw [ωSequence.length_extract] at h1
    rw [ωSequence.get_extract (by omega), ωSequence.get_extract (by omega)]
    dsimp only [σN, σY, lemma1TraceNO, lemma1TraceYES, ωSequence.get_fun]
    have h1a : n - d + t ≠ i := by omega
    have h1b : n - d + t ≠ j := by omega
    have h1c : n - d + t < ℓ := by omega
    have h2a : i - 1 - d + t ≠ i := by omega
    have h2b : i - 1 - d + t ≠ k := by omega
    have h2c : i - 1 - d + t ≠ j := by omega
    have h2d : i - 1 - d + t < ℓ := by omega
    simp [h1a, h1b, h1c, h2a, h2b, h2c, h2d]
  have hmain : ∀ χ : CanLTLEBR AP, χ.nextDepth ≤ m → χ.pastDepth ≤ d →
      (σN ∈ χ.lang ↔ σY ∈ χ.lang) := by
    intro χ hm hd
    rw [CanLTLEBR.mem_lang_iff, CanLTLEBR.mem_lang_iff, LTLP.models_iff, LTLP.models_iff]
    induction χ with
    | past r α =>
      simp only [CanLTLEBR.nextDepth_past, CanLTLEBR.pastDepth_past] at hm hd
      simp only [CanLTLEBR.toLTLP_past, LTLP.sat_nextIter, Nat.zero_add]
      exact ltlbp_congr_window hd (hwin_lt r (by omega))
    | globally r α =>
      simp only [CanLTLEBR.nextDepth_globally, CanLTLEBR.pastDepth_globally] at hm hd
      simp only [CanLTLEBR.toLTLP_globally, LTLP.sat_nextIter, Nat.zero_add, LTLP.sat_globally]
      constructor
      · intro h n hn
        by_cases h1 : n < k
        · exact (ltlbp_congr_window hd (hwin_lt n h1)).1 (h n hn)
        · by_cases h2 : n ≤ k + d
          · exact (ltlbp_congr_window hd (hwin_mid_Y n (by omega) h2)).2 (h (n - k + i) (by omega))
          · exact (ltlbp_congr_window hd (hwin_gt n (by omega))).1 (h n hn)
      · intro h n hn
        by_cases h1 : n < k
        · exact (ltlbp_congr_window hd (hwin_lt n h1)).2 (h n hn)
        · by_cases h2 : n ≤ k + d
          · exact (ltlbp_congr_window hd (hwin_mid_N n (by omega) h2)).2 (h (i - 1) (by omega))
          · exact (ltlbp_congr_window hd (hwin_gt n (by omega))).2 (h n hn)
    | release r α β =>
      simp only [CanLTLEBR.nextDepth_release, CanLTLEBR.pastDepth_release] at hm hd
      have hdα : α.depth ≤ d := le_trans (le_max_left _ _) hd
      have hdβ : β.depth ≤ d := le_trans (le_max_right _ _) hd
      simp only [CanLTLEBR.toLTLP_release, LTLP.sat_nextIter, Nat.zero_add, LTLP.sat_release]
      constructor
      · rintro (hG | ⟨n, hrn, hαn, hβ⟩)
        · left
          intro n hn
          by_cases h1 : n < k
          · exact (ltlbp_congr_window hdβ (hwin_lt n h1)).1 (hG n hn)
          · by_cases h2 : n ≤ k + d
            · exact (ltlbp_congr_window hdβ (hwin_mid_Y n (by omega) h2)).2
                (hG (n - k + i) (by omega))
            · exact (ltlbp_congr_window hdβ (hwin_gt n (by omega))).1 (hG n hn)
        · right
          by_cases h1 : n < k
          · exact ⟨n, hrn, (ltlbp_congr_window hdα (hwin_lt n h1)).1 hαn,
              fun t ht1 ht2 => (ltlbp_congr_window hdβ (hwin_lt t (by omega))).1 (hβ t ht1 ht2)⟩
          · by_cases h2 : n ≤ k + d
            · refine ⟨i - 1, by omega,
                (ltlbp_congr_window hdα (hwin_mid_N n (by omega) h2)).1 hαn, fun t ht1 ht2 => ?_⟩
              exact (ltlbp_congr_window hdβ (hwin_lt t (by omega))).1 (hβ t ht1 (by omega))
            · refine ⟨n, hrn, (ltlbp_congr_window hdα (hwin_gt n (by omega))).1 hαn,
                fun t ht1 ht2 => ?_⟩
              by_cases ht_k : t < k
              · exact (ltlbp_congr_window hdβ (hwin_lt t ht_k)).1 (hβ t ht1 ht2)
              · by_cases ht_kd : t ≤ k + d
                · exact (ltlbp_congr_window hdβ (hwin_mid_Y t (by omega) ht_kd)).2
                    (hβ (t - k + i) (by omega) (by omega))
                · exact (ltlbp_congr_window hdβ (hwin_gt t (by omega))).1 (hβ t ht1 ht2)
      · rintro (hG | ⟨n, hrn, hαn, hβ⟩)
        · left
          intro n hn
          by_cases h1 : n < k
          · exact (ltlbp_congr_window hdβ (hwin_lt n h1)).2 (hG n hn)
          · by_cases h2 : n ≤ k + d
            · exact (ltlbp_congr_window hdβ (hwin_mid_N n (by omega) h2)).2 (hG (i - 1) (by omega))
            · exact (ltlbp_congr_window hdβ (hwin_gt n (by omega))).2 (hG n hn)
        · right
          by_cases h1 : n < k
          · exact ⟨n, hrn, (ltlbp_congr_window hdα (hwin_lt n h1)).2 hαn,
              fun t ht1 ht2 => (ltlbp_congr_window hdβ (hwin_lt t (by omega))).2 (hβ t ht1 ht2)⟩
          · by_cases h2 : n ≤ k + d
            · refine ⟨n - k + i, by omega,
                (ltlbp_congr_window hdα (hwin_mid_Y n (by omega) h2)).1 hαn, fun t ht1 ht2 => ?_⟩
              exact (ltlbp_congr_window hdβ (hwin_lt t (by omega))).2 (hβ t ht1 (by omega))
            · refine ⟨n, hrn, (ltlbp_congr_window hdα (hwin_gt n (by omega))).2 hαn,
                fun t ht1 ht2 => ?_⟩
              by_cases ht_k : t < k
              · exact (ltlbp_congr_window hdβ (hwin_lt t ht_k)).2 (hβ t ht1 ht2)
              · by_cases ht_kd : t ≤ k + d
                · exact (ltlbp_congr_window hdβ (hwin_mid_N t (by omega) ht_kd)).2
                    (hβ (i - 1) (by omega) (by omega))
                · exact (ltlbp_congr_window hdβ (hwin_gt t (by omega))).2 (hβ t ht1 ht2)
    | and φ₁ φ₂ ih₁ ih₂ =>
      simp only [CanLTLEBR.nextDepth_and, CanLTLEBR.pastDepth_and] at hm hd
      simp only [CanLTLEBR.toLTLP_and, LTLP.sat_and]
      exact and_congr (ih₁ (le_trans (le_max_left _ _) hm) (le_trans (le_max_left _ _) hd))
        (ih₂ (le_trans (le_max_right _ _) hm) (le_trans (le_max_right _ _) hd))
    | or φ₁ φ₂ ih₁ ih₂ =>
      simp only [CanLTLEBR.nextDepth_or, CanLTLEBR.pastDepth_or] at hm hd
      simp only [CanLTLEBR.toLTLP_or, LTLP.sat_or]
      exact or_congr (ih₁ (le_trans (le_max_left _ _) hm) (le_trans (le_max_left _ _) hd))
        (ih₂ (le_trans (le_max_right _ _) hm) (le_trans (le_max_right _ _) hd))
  exact hmain ψ le_rfl le_rfl

/-- **Public counterexample to the converse of Lemma 1 (`lem:futureltlebrcanonform`,
`main.tex:934-937`)**: whenever `|AP| ≥ 2` (`[Nontrivial AP]`), the nested-release `LTLEBR`
formula `(p₁ ∧ ¬p₂) R ((¬p₁ ∧ p₂) R (p₁ ∨ p₂))` is not definable in `CanLTLEBR`. -/
theorem not_semLTLEBR_subset_semCanLTLEBR [Nontrivial AP] :
    ¬ semLTLEBR AP ⊆ semCanLTLEBR AP := by
  obtain ⟨p₁, p₂, hne⟩ := ‹Nontrivial AP›
  intro hsub
  have hmem : (nestedReleaseWitness p₁ p₂).lang ∈ semCanLTLEBR AP :=
    hsub ((mem_semLTLEBR_iff _).2 ⟨nestedReleaseWitness p₁ p₂, rfl⟩)
  rw [mem_semCanLTLEBR_iff] at hmem
  obtain ⟨ψ, hψ⟩ := hmem
  let m := ψ.nextDepth
  let d := ψ.pastDepth
  let i := m + d + 2
  let j := i + d + 2
  let k := j + d + 2
  let ℓ := k + d + 2
  have hind := canLTLEBR_indistinguishable_lemma1 (p₁ := p₁) (p₂ := p₂) ψ
  rw [← hψ] at hind
  have hyes : lemma1TraceYES p₁ p₂ i j k ℓ ∈ (nestedReleaseWitness p₁ p₂).lang :=
    sat_nestedReleaseWitness_YES hne (by omega) (by omega) (by omega)
  have hno : lemma1TraceNO p₁ p₂ i j ℓ ∉ (nestedReleaseWitness p₁ p₂).lang :=
    not_sat_nestedReleaseWitness_NO hne (by omega) (by omega)
  exact hno (hind.2 hyes)

/-- **Public disproof of literal Lemma 1 (`lem:futureltlebrcanonform`, `main.tex:934-937`)**:
over any `[Nontrivial AP]`, `semLTLEBR AP ≠ semCanLTLEBR AP`. -/
theorem not_semLTLEBR_eq_semCanLTLEBR [Nontrivial AP] :
    semLTLEBR AP ≠ semCanLTLEBR AP := fun h =>
  not_semLTLEBR_subset_semCanLTLEBR h.subset

end Papers.arxiv_2109_08319
