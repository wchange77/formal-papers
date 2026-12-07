module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishfaq Hussain, Janibul Bashir,
   "Mathematical Analysis of Path MTU Discovery With New Generation Networks", arXiv:2011.06935
   (v2), https://arxiv.org/abs/2011.06935. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2011_06935.CaseStudy
public import Papers.arxiv_2011_06935.Theorems

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Asymptotic Complexity Bounds and Joint Domain Witness (`arXiv:2011.06935v2`, Section V)

This module formalizes the asymptotic complexity bounds from Corollaries 1 and 2 of Section V in
Ishfaq Hussain and Janibul Bashir, *"Mathematical Analysis of Path MTU Discovery With New
Generation Networks"* (`arXiv:2011.06935v2`), inside `namespace Papers.arxiv_2011_06935`, together
with a joint non-vacuity witness on an intended-domain IPv6 PMTUD network path.

## Main declarations

- **Corollary 1 (Section V-A, `\Theta(n^2)` worst-case time wastage)**:
  - `corollary_1_poly_form`: quadratic polynomial expansion
    `worstCaseWastage n d = ((^p T_d + ^p T'_d) / 2) n^2 + ((^p T_d + ^p T'_d) / 2 + T_f) n`.
  - `corollary_1_explicit_bounds`: explicit sandwich `c₁ n^2 ≤ worstCaseWastage n d ≤ c₂ n^2`
    for all `n ≥ 1`, `c₁ ≤ (^p T_d + ^p T'_d) / 2`, and `^p T_d + ^p T'_d + T_f ≤ c₂`.
  - `corollary_1_isBigO`, `corollary_1_isOmega`, `corollary_1_isTheta`:
    `worstCaseWastage · d =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ 2)` and
    `networkWastage (worstCasePath ·) d =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ 2)`.
  - `corollary_1_worstCase_totalTime_isTheta`:
    `totalTransmissionTime (worstCasePath ·) d =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ 2)`.
- **Corollary 2 (Section V-B, `\Omega(n)` linear bounds)**:
  - `corollary_2_lastNode_bounds`, `corollary_2_lastNode_isTheta`: when the final intermediate node
    `n₁ = n` drops the packet, single-drop time wastage is `Θ(n)` (and in particular `Ω(n)`).
  - `corollary_2_linear_firstDrop_isOmega`, `corollary_2_linear_firstDrop_witness`: whenever the
    first dropping node index grows at least linearly (`n =O[atTop] firstDrop`) on paths with
    `n ≥ 1`, multi-drop network wastage is `Ω(n)` (verified on an explicit inhabited family).
  - `corollary_2_totalTime_isOmega`: for every path family `path : (n : ℕ) → PmtudPath n` under
    `PositiveDelays d`, total transmission time `totalTransmissionTime (path n) d` is `Ω(n)`.
- **Intended-domain joint witness**:
  - `intendedDomain_nonvacuous_witness`: explicit non-degenerate 5-node IPv6 PMTUD path and
    positive real delay parameters simultaneously inhabiting `AdmissiblePath`, `PositiveDelays`,
    non-trivial multi-round truncation (`3` intermediate drops out of `5` nodes), final MTU
    `1400` octets, and the strict Theorem 5 wastage chain.

## Source correspondence

- `math.tex` (`arXiv:2011.06935v2`, Section V):
  - Corollary 1 (Section V-A, lines 166--180): `corollary_1_poly_form`,
    `corollary_1_explicit_bounds`, `corollary_1_isBigO`, `corollary_1_isOmega`,
    `corollary_1_isTheta`, `corollary_1_network_isTheta`, `corollary_1_worstCase_totalTime_isTheta`.
  - Corollary 2 (Section V-B, lines 237--257): `corollary_2_lastNode_bounds`,
    `corollary_2_lastNode_isOmega`, `corollary_2_lastNode_isTheta`,
    `corollary_2_linear_firstDrop_isOmega`, `corollary_2_totalTime_isOmega`.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `Errata.lean` for the sharp lower-constant threshold
`c₁ ≤ (^p T_d + ^p T'_d) / 2` in Corollary 1's proof (`math.tex:178`) and the fixed-node `n₁`
refutation and scoped versions of Corollary 2 (`math.tex:237--257`).
-/

public section

namespace Papers.arxiv_2011_06935

open Asymptotics Filter

/-! ### 1. Quadratic `\Theta(n^2)` Worst-Case Complexity -/

/-- Quadratic polynomial form of worst-case time wastage:
`((^P T_D + ^P T'_D) / 2) n^2 + ((^P T_D + ^P T'_D) / 2 + T_F) n`. -/
theorem corollary_1_poly_form (n : ℕ) (d : HopDelays) :
    worstCaseWastage n d =
      ((d.fwdDelay + d.icmpDelay) / 2) * (n : ℝ) ^ 2 +
        ((d.fwdDelay + d.icmpDelay) / 2 + d.fragDelay) * (n : ℝ) := by
  rw [theorem_1_closed_form]
  ring

/-- Explicit quadratic sandwich inequalities for `worstCaseWastage n d`: for `n ≥ 1`,
`c₁ ≤ (^P T_D + ^P T'_D) / 2`, and `^P T_D + ^P T'_D + T_F ≤ c₂` under nonnegative delays,
`c₁ n^2 ≤ worstCaseWastage n d ≤ c₂ n^2`. -/
theorem corollary_1_explicit_bounds {n : ℕ} (hn : 1 ≤ n) {d : HopDelays} (hd : NonnegDelays d)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ≤ (d.fwdDelay + d.icmpDelay) / 2)
    (hc₂ : d.fwdDelay + d.icmpDelay + d.fragDelay ≤ c₂) :
    c₁ * (n : ℝ) ^ 2 ≤ worstCaseWastage n d ∧
      worstCaseWastage n d ≤ c₂ * (n : ℝ) ^ 2 := by
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hn_sq_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
  have hlin_nonneg : 0 ≤ ((d.fwdDelay + d.icmpDelay) / 2 + d.fragDelay) * (n : ℝ) :=
    mul_nonneg (add_nonneg (div_nonneg hd.roundTrip_nonneg (by norm_num)) hd.2.2) hn_nonneg
  rw [corollary_1_poly_form]
  refine ⟨?_, ?_⟩
  · have hmul : c₁ * (n : ℝ) ^ 2 ≤ ((d.fwdDelay + d.icmpDelay) / 2) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hc₁ hn_sq_nonneg
    linarith
  · have hlin_le : ((d.fwdDelay + d.icmpDelay) / 2 + d.fragDelay) * (n : ℝ) ≤
        ((d.fwdDelay + d.icmpDelay) / 2 + d.fragDelay) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hn_le_sq
        (add_nonneg (div_nonneg hd.roundTrip_nonneg (by norm_num)) hd.2.2)
    have hsum_le : ((d.fwdDelay + d.icmpDelay) / 2) * (n : ℝ) ^ 2 +
        ((d.fwdDelay + d.icmpDelay) / 2 + d.fragDelay) * (n : ℝ) ≤
        (d.fwdDelay + d.icmpDelay + d.fragDelay) * (n : ℝ) ^ 2 := by
      linarith
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hc₂ hn_sq_nonneg)

/-- Nonnegativity of `worstCaseWastage n d` for all `n : ℕ` under nonnegative delays. -/
theorem worstCaseWastage_nonneg (n : ℕ) {d : HopDelays} (hd : NonnegDelays d) :
    0 ≤ worstCaseWastage n d := by
  rw [worstCaseWastage_eq]
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hd.roundTrip_nonneg)
    (mul_nonneg (Nat.cast_nonneg _) hd.2.2)

/-- Asymptotic quadratic upper bound: under nonnegative delays,
`worstCaseWastage n d = O(n^2)` as `n → ∞`. -/
theorem corollary_1_isBigO {d : HopDelays} (hd : NonnegDelays d) :
    (fun n : ℕ => worstCaseWastage n d) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  refine IsBigO.of_bound (d.fwdDelay + d.icmpDelay + d.fragDelay) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h := (corollary_1_explicit_bounds hn hd le_rfl le_rfl).2
  rw [Real.norm_of_nonneg (worstCaseWastage_nonneg n hd), Real.norm_of_nonneg (sq_nonneg (n : ℝ))]
  exact h

/-- Asymptotic quadratic lower bound: under positive hop delays,
`worstCaseWastage n d = Ω(n^2)` as `n → ∞`. -/
theorem corollary_1_isOmega {d : HopDelays} (hd : PositiveDelays d) :
    (fun n : ℕ => (n : ℝ) ^ 2) =O[atTop] (fun n : ℕ => worstCaseWastage n d) := by
  have hc_pos : 0 < (d.fwdDelay + d.icmpDelay) / 2 := div_pos hd.roundTrip_pos (by norm_num)
  refine IsBigO.of_bound (((d.fwdDelay + d.icmpDelay) / 2)⁻¹) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h := (corollary_1_explicit_bounds hn hd.nonneg le_rfl le_rfl).1
  rw [Real.norm_of_nonneg (sq_nonneg (n : ℝ)),
    Real.norm_of_nonneg (worstCaseWastage_nonneg n hd.nonneg)]
  calc
    (n : ℝ) ^ 2 = ((d.fwdDelay + d.icmpDelay) / 2)⁻¹ *
        (((d.fwdDelay + d.icmpDelay) / 2) * (n : ℝ) ^ 2) := by
      rw [inv_mul_cancel_left₀ hc_pos.ne']
    _ ≤ ((d.fwdDelay + d.icmpDelay) / 2)⁻¹ * worstCaseWastage n d :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc_pos.le)

/-- Tight quadratic asymptotic complexity: under positive hop delays,
`worstCaseWastage n d = Θ(n^2)` as `n → ∞`. -/
theorem corollary_1_isTheta {d : HopDelays} (hd : PositiveDelays d) :
    (fun n : ℕ => worstCaseWastage n d) =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ 2) :=
  ⟨corollary_1_isBigO hd.nonneg, corollary_1_isOmega hd⟩

/-- Operational worst-case path realization: network time wastage on `worstCasePath n` is
`Θ(n^2)` as `n → ∞`. -/
theorem corollary_1_network_isTheta {d : HopDelays} (hd : PositiveDelays d) :
    (fun n : ℕ => networkWastage (worstCasePath n) d) =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  simpa only [theorem_1_worstCasePath] using corollary_1_isTheta hd

/-- Total packet transmission time along `worstCasePath n` is `Θ(n^2)` as `n → ∞`. -/
theorem corollary_1_worstCase_totalTime_isTheta {d : HopDelays} (hd : PositiveDelays d) :
    (fun n : ℕ => totalTransmissionTime (worstCasePath n) d) =Θ[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) := by
  refine ⟨?_, ?_⟩
  · refine IsBigO.of_bound (3 * d.fwdDelay + d.icmpDelay + d.fragDelay) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hw := (corollary_1_explicit_bounds hn hd.nonneg le_rfl le_rfl).2
    rw [total_time_decomposition, theorem_1_worstCasePath]
    have hnonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) * d.fwdDelay + worstCaseWastage n d :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg _) hd.1.le) (worstCaseWastage_nonneg n hd.nonneg)
    have hdeliv_le : ((n : ℝ) + 1) * d.fwdDelay ≤ 2 * d.fwdDelay * (n : ℝ) ^ 2 := by
      have hn2 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) ^ 2 := by linarith
      calc
        ((n : ℝ) + 1) * d.fwdDelay ≤ (2 * (n : ℝ) ^ 2) * d.fwdDelay :=
          mul_le_mul_of_nonneg_right hn2 hd.1.le
        _ = 2 * d.fwdDelay * (n : ℝ) ^ 2 := by ring
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (sq_nonneg (n : ℝ))]
    push_cast
    linarith
  · have hc_pos : 0 < (d.fwdDelay + d.icmpDelay) / 2 := div_pos hd.roundTrip_pos (by norm_num)
    refine IsBigO.of_bound (((d.fwdDelay + d.icmpDelay) / 2)⁻¹) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hw := (corollary_1_explicit_bounds hn hd.nonneg le_rfl le_rfl).1
    rw [total_time_decomposition, theorem_1_worstCasePath]
    have hdeliv : 0 ≤ ((n + 1 : ℕ) : ℝ) * d.fwdDelay :=
      mul_nonneg (Nat.cast_nonneg _) hd.1.le
    have hle : ((d.fwdDelay + d.icmpDelay) / 2) * (n : ℝ) ^ 2 ≤
        ((n + 1 : ℕ) : ℝ) * d.fwdDelay + worstCaseWastage n d := by
      linarith
    have hnonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) * d.fwdDelay + worstCaseWastage n d :=
      le_trans (mul_nonneg hc_pos.le (sq_nonneg (n : ℝ))) hle
    rw [Real.norm_of_nonneg (sq_nonneg (n : ℝ)), Real.norm_of_nonneg hnonneg]
    calc
      (n : ℝ) ^ 2 = ((d.fwdDelay + d.icmpDelay) / 2)⁻¹ *
          (((d.fwdDelay + d.icmpDelay) / 2) * (n : ℝ) ^ 2) := by
        rw [inv_mul_cancel_left₀ hc_pos.ne']
      _ ≤ ((d.fwdDelay + d.icmpDelay) / 2)⁻¹ *
          (((n + 1 : ℕ) : ℝ) * d.fwdDelay + worstCaseWastage n d) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc_pos.le)

/-! ### 2. Linear `\Omega(n)` Complexity Bounds -/

/-- Explicit linear sandwich for single-node truncation at the last intermediate node `n`: for
`n ≥ 1`, `c ≤ ^P T_D + ^P T'_D`, and `^P T_D + ^P T'_D + T_F ≤ C`,
`c n ≤ singleDropWastage d n ≤ C n`. -/
theorem corollary_2_lastNode_bounds {n : ℕ} (hn : 1 ≤ n) {d : HopDelays} (hd : NonnegDelays d)
    {c C : ℝ} (hc : c ≤ d.fwdDelay + d.icmpDelay)
    (hC : d.fwdDelay + d.icmpDelay + d.fragDelay ≤ C) :
    c * (n : ℝ) ≤ singleDropWastage d n ∧
      singleDropWastage d n ≤ C * (n : ℝ) := by
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by linarith
  rw [singleDropWastage_eq]
  refine ⟨?_, ?_⟩
  · have hmul : c * (n : ℝ) ≤ (d.fwdDelay + d.icmpDelay) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hc hn_nonneg
    linarith [hd.2.2]
  · have hfrag : d.fragDelay ≤ d.fragDelay * (n : ℝ) :=
      le_mul_of_one_le_right hd.2.2 hn_real
    have hmul : (d.fwdDelay + d.icmpDelay + d.fragDelay) * (n : ℝ) ≤ C * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hC hn_nonneg
    linarith

/-- Linear `Ω(n)` lower bound when the final intermediate node `n` drops the packet. -/
theorem corollary_2_lastNode_isOmega {d : HopDelays} (hd : PositiveDelays d) :
    (fun n : ℕ => (n : ℝ)) =O[atTop] (fun n : ℕ => singleDropWastage d n) := by
  refine IsBigO.of_bound ((d.fwdDelay + d.icmpDelay)⁻¹) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h := (corollary_2_lastNode_bounds hn hd.nonneg le_rfl le_rfl).1
  have hnonneg : 0 ≤ singleDropWastage d n :=
    le_trans (mul_nonneg hd.roundTrip_pos.le (Nat.cast_nonneg n)) h
  rw [Real.norm_of_nonneg (Nat.cast_nonneg n), Real.norm_of_nonneg hnonneg]
  calc
    (n : ℝ) = (d.fwdDelay + d.icmpDelay)⁻¹ * ((d.fwdDelay + d.icmpDelay) * (n : ℝ)) := by
      rw [inv_mul_cancel_left₀ hd.roundTrip_pos.ne']
    _ ≤ (d.fwdDelay + d.icmpDelay)⁻¹ * singleDropWastage d n :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hd.roundTrip_pos.le)

/-- Tight linear `Θ(n)` asymptotic complexity when the final intermediate node `n` drops the
packet. -/
theorem corollary_2_lastNode_isTheta {d : HopDelays} (hd : PositiveDelays d) :
    (fun n : ℕ => singleDropWastage d n) =Θ[atTop] (fun n : ℕ => (n : ℝ)) := by
  refine ⟨?_, corollary_2_lastNode_isOmega hd⟩
  refine IsBigO.of_bound (d.fwdDelay + d.icmpDelay + d.fragDelay) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h := (corollary_2_lastNode_bounds hn hd.nonneg le_rfl le_rfl).2
  have hnonneg : 0 ≤ singleDropWastage d n := by
    rw [singleDropWastage_eq]
    positivity [hd.roundTrip_pos, hd.2.2]
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Nat.cast_nonneg n)]
  exact h

/-- For any family of paths with `a n ≥ 1` drops for `n ≥ 1` whose first dropping node index
grows at least linearly with `n`, total network time wastage is `Ω(n)` as `n → ∞`. -/
theorem corollary_2_linear_firstDrop_isOmega
    (a : ℕ → ℕ) (ha : ∀ n, 1 ≤ n → 0 < a n)
    (drops : ∀ n, Fin (a n) → ℕ) (hdrops : ∀ n, StrictDropSeq n (a n) (drops n))
    (hlin : (fun n : ℕ => (n : ℝ)) =O[atTop]
      (fun n : ℕ => if h : 0 < a n then (drops n ⟨0, h⟩ : ℝ) else 0))
    {d : HopDelays} (hd : PositiveDelays d) :
    (fun n : ℕ => (n : ℝ)) =O[atTop]
      (fun n : ℕ => networkWastage (multiDropPath n (a n) (drops n) (hdrops n)) d) := by
  have hstep : (fun n : ℕ => if h : 0 < a n then (drops n ⟨0, h⟩ : ℝ) else 0) =O[atTop]
      (fun n : ℕ => networkWastage (multiDropPath n (a n) (drops n) (hdrops n)) d) := by
    refine IsBigO.of_bound ((d.fwdDelay + d.icmpDelay)⁻¹) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have han : 0 < a n := ha n hn
    have h5 := (theorem_5_seq han (drops n) (hdrops n) hd.nonneg).1
    have hnet : seqDropWastage d (drops n) =
        networkWastage (multiDropPath n (a n) (drops n) (hdrops n)) d := by
      rw [networkWastage_eq, pmtudExecute_multiDropPath, listDropWastage_ofFn]
    rw [hnet, singleDropWastage_eq] at h5
    have hle : (drops n ⟨0, han⟩ : ℝ) * (d.fwdDelay + d.icmpDelay) ≤
        networkWastage (multiDropPath n (a n) (drops n) (hdrops n)) d := by
      linarith [hd.2.2]
    have hnonneg : 0 ≤ networkWastage (multiDropPath n (a n) (drops n) (hdrops n)) d :=
      le_trans (mul_nonneg (Nat.cast_nonneg _) hd.roundTrip_pos.le) hle
    simp only [han, ↓reduceDIte]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hnonneg]
    calc
      (drops n ⟨0, han⟩ : ℝ) =
          ((drops n ⟨0, han⟩ : ℝ) * (d.fwdDelay + d.icmpDelay)) *
            (d.fwdDelay + d.icmpDelay)⁻¹ := by
        rw [mul_inv_cancel_right₀ hd.roundTrip_pos.ne']
      _ = (d.fwdDelay + d.icmpDelay)⁻¹ *
          ((drops n ⟨0, han⟩ : ℝ) * (d.fwdDelay + d.icmpDelay)) := by
        ring
      _ ≤ (d.fwdDelay + d.icmpDelay)⁻¹ *
          networkWastage (multiDropPath n (a n) (drops n) (hdrops n)) d :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hd.roundTrip_pos.le)
  exact hlin.trans hstep

/-- Explicit non-vacuity witness inhabiting all hypotheses of `corollary_2_linear_firstDrop_isOmega`
on admissible paths with a single drop at node `n` for all `n ≥ 1`. -/
theorem corollary_2_linear_firstDrop_witness {d : HopDelays} (hd : PositiveDelays d) :
    let a : ℕ → ℕ := fun n => if n = 0 then 0 else 1
    let drops : ∀ n, Fin (a n) → ℕ := fun n _ => n
    (∀ n, 1 ≤ n → 0 < a n) ∧
      ∃ hdrops : ∀ n, StrictDropSeq n (a n) (drops n),
        (∀ n, AdmissiblePath (multiDropPath n (a n) (drops n) (hdrops n))) ∧
        (fun n : ℕ => (n : ℝ)) =O[atTop]
          (fun n : ℕ => networkWastage (multiDropPath n (a n) (drops n) (hdrops n)) d) := by
  intro a drops
  have ha : ∀ n, 1 ≤ n → 0 < a n := by
    intro n hn
    have hne : n ≠ 0 := by omega
    simp [a, hne]
  have hdrops : ∀ n, StrictDropSeq n (a n) (drops n) := by
    intro n
    cases n with
    | zero =>
      refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ m =>
      refine ⟨fun _ => ⟨by dsimp only [drops]; omega, le_rfl⟩, fun i j hij => ?_⟩
      have hi : i.1 = 0 := by have := i.2; simp [a] at this; omega
      have hj : j.1 = 0 := by have := j.2; simp [a] at this; omega
      exact absurd (Fin.ext (by omega)) hij.ne
  have hlin : (fun n : ℕ => (n : ℝ)) =O[atTop]
      (fun n : ℕ => if h : 0 < a n then (drops n ⟨0, h⟩ : ℝ) else 0) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have han : 0 < a n := ha n hn
    simp [drops, han]
  exact ⟨ha, hdrops, fun n => multiDropPath_admissible n (a n) (drops n) (hdrops n),
    corollary_2_linear_firstDrop_isOmega a ha drops hdrops hlin hd⟩

/-- Unconditional `Ω(n)` lower bound on total transmission time: for every path family
`path : (n : ℕ) → PmtudPath n` under positive hop delays,
`totalTransmissionTime (path n) d = (n + 1) ^P T_D + ^P T_W` is `Ω(n)` as `n → ∞`. -/
theorem corollary_2_totalTime_isOmega (path : (n : ℕ) → PmtudPath n)
    {d : HopDelays} (hd : PositiveDelays d) :
    (fun n : ℕ => (n : ℝ)) =O[atTop] (fun n : ℕ => totalTransmissionTime (path n) d) := by
  refine IsBigO.of_bound (d.fwdDelay⁻¹) ?_
  filter_upwards with n
  have hnet_nonneg : 0 ≤ networkWastage (path n) d := by
    rw [networkWastage_eq]
    induction (pmtudExecute (path n)) with
    | nil => simp
    | cons k ks ih =>
      rw [listDropWastage_cons, singleDropWastage_eq]
      exact add_nonneg
        (add_nonneg (mul_nonneg (Nat.cast_nonneg k) hd.nonneg.roundTrip_nonneg) hd.2.2) ih
  rw [total_time_decomposition]
  have hle : (n : ℝ) * d.fwdDelay ≤ ((n + 1 : ℕ) : ℝ) * d.fwdDelay + networkWastage (path n) d := by
    push_cast
    nlinarith [hd.1]
  have hnonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) * d.fwdDelay + networkWastage (path n) d := by
    linarith [mul_nonneg (Nat.cast_nonneg n) hd.1.le]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg n), Real.norm_of_nonneg hnonneg]
  calc
    (n : ℝ) = ((n : ℝ) * d.fwdDelay) * d.fwdDelay⁻¹ := by
      rw [mul_inv_cancel_right₀ hd.1.ne']
    _ = d.fwdDelay⁻¹ * ((n : ℝ) * d.fwdDelay) := by
      ring
    _ ≤ d.fwdDelay⁻¹ * (((n + 1 : ℕ) : ℝ) * d.fwdDelay + networkWastage (path n) d) :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hd.1.le)

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness -/

/-- Explicit non-degenerate witness showing that admissibility, positive physical delays,
non-trivial multi-round truncation (`3` intermediate drops out of `5` nodes), final link-fitting
packet size (`1400` octets), and strict minimum-to-maximum wastage bounds are jointly inhabited on
`caseStudyNetwork`. -/
theorem intendedDomain_nonvacuous_witness :
    ∃ (path : PmtudPath 5) (d : HopDelays),
      AdmissiblePath path ∧
      PositiveDelays d ∧
      0 < (pmtudExecute path).length ∧
      (pmtudExecute path).length < 5 ∧
      (∀ j : Fin 6, pmtudFinalSize path ≤ path.linkMtu j) ∧
      singleDropWastage d 1 < singleDropWastage d 2 ∧
      singleDropWastage d 2 < networkWastage path d ∧
      networkWastage path d < worstCaseWastage 5 d := by
  refine ⟨caseStudyNetwork, ⟨1, 1 / 2, 1 / 4⟩, caseStudyNetwork_admissible, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · simp only [positiveDelays_iff]
    norm_num
  · simp [pmtudExecute_caseStudyNetwork]
  · simp [pmtudExecute_caseStudyNetwork]
  · exact pmtudFinalSize_le_linkMtu caseStudyNetwork caseStudyNetwork_admissible
  · simp only [singleDropWastage_eq]
    norm_num
  · rw [caseStudy_hom_wastage]
    simp only [singleDropWastage_eq]
    norm_num
  · rw [caseStudy_hom_wastage, theorem_1_closed_form]
    norm_num

end Papers.arxiv_2011_06935
