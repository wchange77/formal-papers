module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enzhi Zhou, Yue Xiao, Ziyue Liu, Sotiris A.
   Tegos, Panagiotis D. Diamantoulakis, George K. Karagiannidis, "Beamforming Design for
   Pinching Antenna Systems with Multiple Receive Antennas", arXiv:2509.02166 (v1),
   https://arxiv.org/abs/2509.02166. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.ContinuousOn

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact

/-!
# Central Pinching Antenna Placement and Inverse Path-Loss Optimization

This module formalizes Section III.A ("Placement of Central PA $\pi(1)$") of
Zhou, Xiao, Liu, Tegos, Diamantoulakis, and Karagiannidis,
"Beamforming Design for Pinching Antenna Systems with Multiple Receive Antennas"
(`arXiv:2509.02166v1`), under standard Lean axioms.

## Main declarations

* `centerIndex`, `placementOrder`, `placementOrderPerm`: the center-outward pinching antenna
  deployment permutation $\pi$ on `Fin N` and its ordering properties.
* `pathLossObjective`, `pathLossDeriv`, `pathLossSecondDeriv`: the aggregated inverse path-loss
  objective $L(x)$ and its first and second derivatives.
* `exists_isMaxOn_pathLossObjective_Icc`, `mem_Icc_of_isMaxOn_pathLossObjective`,
  `strictConcaveOn_pathLossObjective_Icc`, `existsUnique_isMaxOn_pathLossObjective`: existence of
  a global maximizer of $L(x)$ in the receive-antenna span $[a, b]$, strict concavity on $[a, b]$
  when $b - a < |d| / \sqrt{3}$, and uniqueness of the global maximizer.
* `IsSymmetricArray`, `pathLossDeriv_center_eq_zero`, `isMaxOn_pathLossObjective_center`,
  `isMaxOn_pathLossObjective_of_deriv_eq_zero`: stationary-point optimality on the receive-antenna
  interval under $b - a < |d| / \sqrt{3}$ and symmetric pair cancellation.
* `pathLossObjective_two_sub_center`, `isMaxOn_pathLossObjective_two_iff`,
  `not_isMaxOn_pathLossObjective_two_counterexample`: exact two-antenna characterization and a
  counterexample showing that symmetry alone does not imply global optimality of the center when
  the array-span condition is omitted.

## Source correspondence

* Center-outward placement order $\pi$: Section III, Eq. (6) (`placementOrder`,
  `placementOrderPerm`, `placementOrder_even_left`, `placementOrder_even_right`,
  `placementOrder_prev_placed`).
* Aggregated inverse path loss $L(x)$ and derivatives $L'(x), L''(x)$: Section III.A,
  Eq. (7)–(9) (`pathLossObjective`, `pathLossDeriv`, `pathLossSecondDeriv`).
* Localization, strict concavity, and uniqueness of the maximizer: Section III.A, Lemma 1
  (`exists_isMaxOn_pathLossObjective_Icc`, `mem_Icc_of_isMaxOn_pathLossObjective`,
  `strictConcaveOn_pathLossObjective_Icc`, `existsUnique_isMaxOn_pathLossObjective`).
* Symmetric receive-antenna array optimality and pair cancellation: Section III.A, Lemma 2
  and Eq. (10) (`IsSymmetricArray`, `pathLossDeriv_term_add_rev`,
  `pathLossDeriv_center_eq_zero`, `isMaxOn_pathLossObjective_center`).
-/

@[expose] public section

namespace Papers.arxiv_2509_02166

open scoped BigOperators

/-! ### Center-Outward Placement Order -/

/-- Zero-based index of the initial central pinching antenna among `N` antennas. -/
def centerIndex (N : ℕ) : ℕ := (N - 1) / 2

/-- Center-outward antenna placement order mapping deployment step `k : Fin N` to a pinching
antenna index in `Fin N`. -/
def placementOrder (N : ℕ) (k : Fin N) : Fin N :=
  ⟨if k.1 ≤ N - 1 - centerIndex N then centerIndex N + k.1 else N - 1 - k.1, by
    have hk := k.2
    by_cases h : k.1 ≤ N - 1 - centerIndex N
    · simp only [h, ↓reduceIte]
      dsimp only [centerIndex] at h ⊢
      omega
    · simp only [h, ↓reduceIte]
      omega⟩

/-- Definitional unfolding of `centerIndex`. -/
theorem centerIndex_def (N : ℕ) : centerIndex N = (N - 1) / 2 := rfl

/-- Definitional unfolding of `placementOrder`. -/
theorem placementOrder_def (N : ℕ) (k : Fin N) :
    (placementOrder N k).1 =
      if k.1 ≤ N - 1 - centerIndex N then centerIndex N + k.1 else N - 1 - k.1 :=
  rfl

/-- The center-outward placement order as a permutation of `Fin N`. -/
def placementOrderPerm (N : ℕ) : Equiv.Perm (Fin N) where
  toFun := placementOrder N
  invFun m :=
    ⟨if centerIndex N ≤ m.1 then m.1 - centerIndex N else N - 1 - m.1, by
      have hm := m.2
      by_cases h : centerIndex N ≤ m.1
      · simp only [h, ↓reduceIte]
        omega
      · simp only [h, ↓reduceIte]
        omega⟩
  left_inv k := by
    ext
    have hk := k.2
    dsimp only [placementOrder]
    by_cases h1 : k.1 ≤ N - 1 - centerIndex N
    · simp only [h1, ↓reduceIte]
      by_cases h2 : centerIndex N ≤ centerIndex N + k.1
      · simp only [h2, ↓reduceIte]
        omega
      · omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : centerIndex N ≤ N - 1 - k.1
      · dsimp only [centerIndex] at h1 h2
        omega
      · simp only [h2, ↓reduceIte]
        omega
  right_inv m := by
    ext
    have hm := m.2
    dsimp only [placementOrder]
    by_cases h1 : centerIndex N ≤ m.1
    · simp only [h1, ↓reduceIte]
      by_cases h2 : m.1 - centerIndex N ≤ N - 1 - centerIndex N
      · simp only [h2, ↓reduceIte]
        omega
      · omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : N - 1 - m.1 ≤ N - 1 - centerIndex N
      · dsimp only [centerIndex] at h1 h2
        omega
      · simp only [h2, ↓reduceIte]
        omega

@[simp]
theorem placementOrderPerm_apply (N : ℕ) (k : Fin N) :
    placementOrderPerm N k = placementOrder N k :=
  rfl

/-- For `N = 2 * K` with `0 < K`, the center index is `K - 1`. -/
theorem centerIndex_two_mul (K : ℕ) (hK : 0 < K) : centerIndex (2 * K) = K - 1 := by
  dsimp [centerIndex]
  omega

/-- The first deployed pinching antenna (`k = 0`) is placed at `centerIndex N`. -/
theorem placementOrder_zero (N : ℕ) (hN : 0 < N) :
    (placementOrder N ⟨0, hN⟩).1 = centerIndex N := by
  dsimp [placementOrder, centerIndex]

/-- For `0 < N`, `centerIndex N` is strictly less than `N`. -/
lemma centerIndex_lt {N : ℕ} (hN : 0 < N) : centerIndex N < N := by
  rw [← placementOrder_zero N hN]
  exact (placementOrder N ⟨0, hN⟩).2

/-- On the initial segment `k ≤ K` for `N = 2 * K`, `placementOrder` steps rightward from the
center index `K - 1` up to `2 * K - 1`. -/
theorem placementOrder_even_left {K : ℕ} (k : Fin (2 * K)) (hk : k.1 ≤ K) :
    (placementOrder (2 * K) k).1 = K - 1 + k.1 := by
  have hk2 := k.2
  have hK : 0 < K := by omega
  dsimp [placementOrder]
  rw [centerIndex_two_mul K hK]
  split_ifs <;> omega

/-- On the remaining segment `K < k` for `N = 2 * K`, `placementOrder` steps leftward from
`K - 2` down to `0`. -/
theorem placementOrder_even_right {K : ℕ} (k : Fin (2 * K)) (hk : K < k.1) :
    (placementOrder (2 * K) k).1 = 2 * K - 1 - k.1 := by
  have hk2 := k.2
  have hK : 0 < K := by omega
  dsimp [placementOrder]
  rw [centerIndex_two_mul K hK]
  split_ifs <;> omega

/-- Every antenna deployed after step `0` has its inward neighbor already placed at an earlier
step: if `placementOrder N k` lies strictly right of `centerIndex N`, its left neighbor
`(placementOrder N k) - 1` was placed earlier; if it lies strictly left of `centerIndex N`, its
right neighbor `(placementOrder N k) + 1` was placed earlier. -/
theorem placementOrder_prev_placed {N : ℕ} (k : Fin N) (hk : 0 < k.1) :
    (centerIndex N < (placementOrder N k).1 →
      ∃ j : Fin N, j.1 < k.1 ∧ (placementOrder N j).1 + 1 = (placementOrder N k).1) ∧
    ((placementOrder N k).1 < centerIndex N →
      ∃ j : Fin N, j.1 < k.1 ∧ (placementOrder N j).1 = (placementOrder N k).1 + 1) := by
  have hkN := k.2
  constructor
  · intro hgt
    refine ⟨⟨k.1 - 1, by omega⟩, by dsimp only; omega, ?_⟩
    dsimp only [placementOrder] at hgt ⊢
    by_cases h1 : k.1 ≤ N - 1 - centerIndex N
    · have h2 : k.1 - 1 ≤ N - 1 - centerIndex N := by omega
      simp only [h1, h2, ↓reduceIte]
      omega
    · simp only [h1, ↓reduceIte] at hgt
      dsimp only [centerIndex] at h1 hgt
      omega
  · intro hlt
    by_cases hfirst : k.1 - 1 ≤ N - 1 - centerIndex N
    · refine ⟨⟨0, by omega⟩, hk, ?_⟩
      rw [placementOrder_zero]
      dsimp only [placementOrder] at hlt ⊢
      by_cases h1 : k.1 ≤ N - 1 - centerIndex N
      · simp only [h1, ↓reduceIte] at hlt
        omega
      · simp only [h1, ↓reduceIte] at hlt ⊢
        dsimp only [centerIndex] at h1 hfirst hlt ⊢
        omega
    · refine ⟨⟨k.1 - 1, by omega⟩, by dsimp only; omega, ?_⟩
      dsimp only [placementOrder] at hlt ⊢
      by_cases h1 : k.1 ≤ N - 1 - centerIndex N
      · omega
      · simp only [h1, hfirst, ↓reduceIte]
        omega

/-! ### Aggregated Inverse Path Loss and Derivatives -/

/-- Aggregated inverse path loss from a candidate central pinching antenna at `x` to `M`
receive antennas located at horizontal coordinates `xTilde` and vertical distance `d`. -/
noncomputable def pathLossObjective {M : ℕ} (d : ℝ) (xTilde : Fin M → ℝ) (x : ℝ) : ℝ :=
  ∑ m : Fin M, 1 / ((x - xTilde m) ^ 2 + d ^ 2)

/-- First derivative of `pathLossObjective` with respect to the central position `x`. -/
noncomputable def pathLossDeriv {M : ℕ} (d : ℝ) (xTilde : Fin M → ℝ) (x : ℝ) : ℝ :=
  ∑ m : Fin M, (2 * (xTilde m - x)) / ((x - xTilde m) ^ 2 + d ^ 2) ^ 2

/-- Second derivative of `pathLossObjective` with respect to the central position `x`. -/
noncomputable def pathLossSecondDeriv {M : ℕ} (d : ℝ) (xTilde : Fin M → ℝ) (x : ℝ) : ℝ :=
  ∑ m : Fin M, (6 * (x - xTilde m) ^ 2 - 2 * d ^ 2) / ((x - xTilde m) ^ 2 + d ^ 2) ^ 3

/-- Definitional unfolding of `pathLossObjective`. -/
theorem pathLossObjective_def {M : ℕ} (d : ℝ) (xTilde : Fin M → ℝ) (x : ℝ) :
    pathLossObjective d xTilde x = ∑ m : Fin M, 1 / ((x - xTilde m) ^ 2 + d ^ 2) :=
  rfl

/-- Definitional unfolding of `pathLossDeriv`. -/
theorem pathLossDeriv_def {M : ℕ} (d : ℝ) (xTilde : Fin M → ℝ) (x : ℝ) :
    pathLossDeriv d xTilde x =
      ∑ m : Fin M, (2 * (xTilde m - x)) / ((x - xTilde m) ^ 2 + d ^ 2) ^ 2 :=
  rfl

/-- Definitional unfolding of `pathLossSecondDeriv`. -/
theorem pathLossSecondDeriv_def {M : ℕ} (d : ℝ) (xTilde : Fin M → ℝ) (x : ℝ) :
    pathLossSecondDeriv d xTilde x =
      ∑ m : Fin M, (6 * (x - xTilde m) ^ 2 - 2 * d ^ 2) / ((x - xTilde m) ^ 2 + d ^ 2) ^ 3 :=
  rfl

/-- Differentiability of `pathLossObjective` with derivative `pathLossDeriv` whenever `d ≠ 0`. -/
theorem hasDerivAt_pathLossObjective {M : ℕ} (d : ℝ) (xTilde : Fin M → ℝ) (hd : d ≠ 0) (x : ℝ) :
    HasDerivAt (pathLossObjective d xTilde) (pathLossDeriv d xTilde x) x := by
  unfold pathLossObjective pathLossDeriv
  simp_rw [one_div]
  refine HasDerivAt.fun_sum fun m _ => ?_
  have hsub : HasDerivAt (fun y : ℝ => y - xTilde m) 1 x :=
    (hasDerivAt_id x).sub_const (xTilde m)
  have hsq : HasDerivAt (fun y : ℝ => (y - xTilde m) ^ 2) (2 * (x - xTilde m) ^ 1 * 1) x :=
    hsub.pow 2
  have hden : HasDerivAt (fun y : ℝ => (y - xTilde m) ^ 2 + d ^ 2)
      (2 * (x - xTilde m) ^ 1 * 1) x :=
    hsq.add_const (d ^ 2)
  have hne : (x - xTilde m) ^ 2 + d ^ 2 ≠ 0 := by positivity
  refine (hden.inv hne).congr_deriv ?_
  congr 1
  ring

/-- Differentiability of `pathLossDeriv` with derivative `pathLossSecondDeriv` whenever `d ≠ 0`. -/
theorem hasDerivAt_pathLossDeriv {M : ℕ} (d : ℝ) (xTilde : Fin M → ℝ) (hd : d ≠ 0) (x : ℝ) :
    HasDerivAt (pathLossDeriv d xTilde) (pathLossSecondDeriv d xTilde x) x := by
  unfold pathLossDeriv pathLossSecondDeriv
  refine HasDerivAt.fun_sum fun m _ => ?_
  have hnum : HasDerivAt (fun y : ℝ => 2 * (xTilde m - y)) (-2) x := by
    have h1 : HasDerivAt (fun y : ℝ => xTilde m - y) (-1) x :=
      (hasDerivAt_id x).const_sub (xTilde m)
    simpa using h1.const_mul 2
  have hbase : HasDerivAt (fun y : ℝ => (y - xTilde m) ^ 2 + d ^ 2) (2 * (x - xTilde m)) x := by
    have hsub : HasDerivAt (fun y : ℝ => y - xTilde m) 1 x :=
      (hasDerivAt_id x).sub_const (xTilde m)
    simpa using (hsub.pow 2).add_const (d ^ 2)
  have hden : HasDerivAt (fun y : ℝ => ((y - xTilde m) ^ 2 + d ^ 2) ^ 2)
      (2 * ((x - xTilde m) ^ 2 + d ^ 2) ^ 1 * (2 * (x - xTilde m))) x :=
    hbase.pow 2
  have hne1 : (x - xTilde m) ^ 2 + d ^ 2 ≠ 0 := by positivity
  have hne2 : ((x - xTilde m) ^ 2 + d ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hne1
  refine (hnum.div hden hne2).congr_deriv ?_
  field_simp
  ring

/-- Continuity of `pathLossObjective` on `ℝ` whenever `d ≠ 0`. -/
theorem continuous_pathLossObjective {M : ℕ} (d : ℝ) (xTilde : Fin M → ℝ) (hd : d ≠ 0) :
    Continuous (pathLossObjective d xTilde) :=
  continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_pathLossObjective d xTilde hd x).continuousAt

/-! ### Localization, Strict Concavity, and Uniqueness of the Global Maximizer -/

/-- Strictly to the left of all receive antennas (`x < a ≤ xTilde m`), the first derivative
`pathLossDeriv` is strictly positive. -/
theorem pathLossDeriv_pos_of_lt {M : ℕ} (hM : 0 < M) {d : ℝ} (hd : d ≠ 0)
    {xTilde : Fin M → ℝ} {a x : ℝ} (ha : ∀ m, a ≤ xTilde m) (hx : x < a) :
    0 < pathLossDeriv d xTilde x := by
  unfold pathLossDeriv
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  refine Finset.sum_pos (fun m _ => ?_) hne
  have hm : x < xTilde m := hx.trans_le (ha m)
  have hnum : 0 < 2 * (xTilde m - x) := by linarith
  have hden : 0 < ((x - xTilde m) ^ 2 + d ^ 2) ^ 2 := by positivity
  exact div_pos hnum hden

/-- Strictly to the right of all receive antennas (`xTilde m ≤ b < x`), the first derivative
`pathLossDeriv` is strictly negative. -/
theorem pathLossDeriv_neg_of_gt {M : ℕ} (hM : 0 < M) {d : ℝ} (hd : d ≠ 0)
    {xTilde : Fin M → ℝ} {b x : ℝ} (hb : ∀ m, xTilde m ≤ b) (hx : b < x) :
    pathLossDeriv d xTilde x < 0 := by
  unfold pathLossDeriv
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  rw [← neg_pos, ← Finset.sum_neg_distrib]
  refine Finset.sum_pos (fun m _ => ?_) hne
  have hm : xTilde m < x := (hb m).trans_lt hx
  have hnum : 0 < -(2 * (xTilde m - x)) := by linarith
  have hden : 0 < ((x - xTilde m) ^ 2 + d ^ 2) ^ 2 := by positivity
  rw [← neg_div]
  exact div_pos hnum hden

/-- `pathLossObjective` is strictly increasing on `(-∞, a]` when all receive antennas satisfy
`a ≤ xTilde m`. -/
theorem strictMonoOn_pathLossObjective_Iic {M : ℕ} (hM : 0 < M) {d : ℝ} (hd : d ≠ 0)
    {xTilde : Fin M → ℝ} {a : ℝ} (ha : ∀ m, a ≤ xTilde m) :
    StrictMonoOn (pathLossObjective d xTilde) (Set.Iic a) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic a)
    (continuous_pathLossObjective d xTilde hd).continuousOn fun x hx => ?_
  rw [interior_Iic] at hx
  rw [(hasDerivAt_pathLossObjective d xTilde hd x).deriv]
  exact pathLossDeriv_pos_of_lt hM hd ha hx

/-- `pathLossObjective` is strictly decreasing on `[b, +∞)` when all receive antennas satisfy
`xTilde m ≤ b`. -/
theorem strictAntiOn_pathLossObjective_Ici {M : ℕ} (hM : 0 < M) {d : ℝ} (hd : d ≠ 0)
    {xTilde : Fin M → ℝ} {b : ℝ} (hb : ∀ m, xTilde m ≤ b) :
    StrictAntiOn (pathLossObjective d xTilde) (Set.Ici b) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici b)
    (continuous_pathLossObjective d xTilde hd).continuousOn fun x hx => ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_pathLossObjective d xTilde hd x).deriv]
  exact pathLossDeriv_neg_of_gt hM hd hb hx

/-- When all receive antennas lie in `[a, b]` with `a ≤ b` and `d ≠ 0`, `pathLossObjective`
attains a global maximum on `ℝ` at some point in `[a, b]`. -/
theorem exists_isMaxOn_pathLossObjective_Icc {M : ℕ} (hM : 0 < M) {d : ℝ} (hd : d ≠ 0)
    {xTilde : Fin M → ℝ} {a b : ℝ} (hab : a ≤ b) (hRange : ∀ m, xTilde m ∈ Set.Icc a b) :
    ∃ x ∈ Set.Icc a b, IsMaxOn (pathLossObjective d xTilde) Set.univ x := by
  obtain ⟨x, hxMem, hxMax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab)
    (continuous_pathLossObjective d xTilde hd).continuousOn
  refine ⟨x, hxMem, fun y _ => ?_⟩
  rcases lt_trichotomy y a with hlt | rfl | hgtA
  · have hmono := strictMonoOn_pathLossObjective_Iic hM hd (fun m => (hRange m).1)
    have hya : pathLossObjective d xTilde y < pathLossObjective d xTilde a :=
      hmono hlt.le (Set.mem_Iic.mpr le_rfl) hlt
    exact hya.le.trans (hxMax (Set.left_mem_Icc.mpr hab))
  · exact hxMax (Set.left_mem_Icc.mpr hab)
  · rcases le_or_gt y b with hyb | hgtB
    · exact hxMax ⟨hgtA.le, hyb⟩
    · have hanti := strictAntiOn_pathLossObjective_Ici hM hd (fun m => (hRange m).2)
      have hyb : pathLossObjective d xTilde y < pathLossObjective d xTilde b :=
        hanti (Set.mem_Ici.mpr le_rfl) hgtB.le hgtB
      exact hyb.le.trans (hxMax (Set.right_mem_Icc.mpr hab))

/-- Every global maximizer of `pathLossObjective` on `ℝ` lies in `[a, b]` whenever all receive
antennas lie in `[a, b]`. -/
theorem mem_Icc_of_isMaxOn_pathLossObjective {M : ℕ} (hM : 0 < M) {d : ℝ} (hd : d ≠ 0)
    {xTilde : Fin M → ℝ} {a b x : ℝ} (hRange : ∀ m, xTilde m ∈ Set.Icc a b)
    (hx : IsMaxOn (pathLossObjective d xTilde) Set.univ x) :
    x ∈ Set.Icc a b := by
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hmono := strictMonoOn_pathLossObjective_Iic hM hd (fun m => (hRange m).1)
    have hltObj := hmono hlt.le (Set.mem_Iic.mpr le_rfl) hlt
    have hle : pathLossObjective d xTilde a ≤ pathLossObjective d xTilde x :=
      hx (Set.mem_univ a)
    exact not_lt_of_ge hle hltObj
  · by_contra hgt
    push Not at hgt
    have hanti := strictAntiOn_pathLossObjective_Ici hM hd (fun m => (hRange m).2)
    have hltObj := hanti (Set.mem_Ici.mpr le_rfl) hgt.le hgt
    have hle : pathLossObjective d xTilde b ≤ pathLossObjective d xTilde x :=
      hx (Set.mem_univ b)
    exact not_lt_of_ge hle hltObj

/-- Specialization of `exists_isMaxOn_pathLossObjective_Icc` to sorted receive antennas
`xTilde 0 ≤ ... ≤ xTilde (M - 1)`. -/
theorem exists_isMaxOn_pathLossObjective_Icc_of_monotone {M : ℕ} (hM : 0 < M) {d : ℝ}
    (hd : d ≠ 0) {xTilde : Fin M → ℝ} (hMono : Monotone xTilde) :
    ∃ x ∈ Set.Icc (xTilde ⟨0, hM⟩) (xTilde ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩),
      IsMaxOn (pathLossObjective d xTilde) Set.univ x := by
  have hab : xTilde ⟨0, hM⟩ ≤ xTilde ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ :=
    hMono (Fin.mk_le_mk.mpr (Nat.zero_le _))
  refine exists_isMaxOn_pathLossObjective_Icc hM hd hab fun m => ?_
  exact ⟨hMono (Fin.mk_le_mk.mpr (Nat.zero_le _)),
    hMono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt m.2))⟩

/-- Specialization of `mem_Icc_of_isMaxOn_pathLossObjective` to sorted receive antennas
`xTilde 0 ≤ ... ≤ xTilde (M - 1)`. -/
theorem mem_Icc_of_isMaxOn_pathLossObjective_of_monotone {M : ℕ} (hM : 0 < M) {d : ℝ}
    (hd : d ≠ 0) {xTilde : Fin M → ℝ} (hMono : Monotone xTilde) {x : ℝ}
    (hx : IsMaxOn (pathLossObjective d xTilde) Set.univ x) :
    x ∈ Set.Icc (xTilde ⟨0, hM⟩) (xTilde ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) := by
  refine mem_Icc_of_isMaxOn_pathLossObjective hM hd (fun m => ?_) hx
  exact ⟨hMono (Fin.mk_le_mk.mpr (Nat.zero_le _)),
    hMono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt m.2))⟩

/-- When the receive-antenna interval width satisfies `b - a < |d| / √3`, the second derivative
`pathLossSecondDeriv` is strictly negative throughout `[a, b]`. -/
theorem pathLossSecondDeriv_neg_of_lt {M : ℕ} (hM : 0 < M) {d : ℝ} (hd : d ≠ 0)
    {xTilde : Fin M → ℝ} {a b x : ℝ} (hab : a ≤ b)
    (hRange : ∀ m, xTilde m ∈ Set.Icc a b) (hWidth : b - a < |d| / Real.sqrt 3)
    (hx : x ∈ Set.Icc a b) :
    pathLossSecondDeriv d xTilde x < 0 := by
  unfold pathLossSecondDeriv
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  rw [← neg_pos, ← Finset.sum_neg_distrib]
  refine Finset.sum_pos (fun m _ => ?_) hne
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hdiv : 0 < |d| / Real.sqrt 3 := div_pos (abs_pos.mpr hd) hsqrt
  have hsq_width : (b - a) ^ 2 < d ^ 2 / 3 := by
    have h1 : (b - a) ^ 2 < (|d| / Real.sqrt 3) ^ 2 :=
      pow_lt_pow_left₀ hWidth hba (by decide)
    rw [div_pow, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h1
    exact h1
  have habs_diff : |x - xTilde m| ≤ b - a := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [hx.1, hx.2, (hRange m).1, (hRange m).2]
  have hsq_diff : (x - xTilde m) ^ 2 < d ^ 2 / 3 := by
    have h2 : |x - xTilde m| ^ 2 ≤ (b - a) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs_diff 2
    rw [sq_abs] at h2
    exact h2.trans_lt hsq_width
  have hnum : 0 < -(6 * (x - xTilde m) ^ 2 - 2 * d ^ 2) := by linarith
  have hden : 0 < ((x - xTilde m) ^ 2 + d ^ 2) ^ 3 := by positivity
  rw [← neg_div]
  exact div_pos hnum hden

/-- Strict concavity of `pathLossObjective` on `[a, b]` under `b - a < |d| / √3`. -/
theorem strictConcaveOn_pathLossObjective_Icc {M : ℕ} (hM : 0 < M) {d : ℝ} (hd : d ≠ 0)
    {xTilde : Fin M → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hRange : ∀ m, xTilde m ∈ Set.Icc a b) (hWidth : b - a < |d| / Real.sqrt 3) :
    StrictConcaveOn ℝ (Set.Icc a b) (pathLossObjective d xTilde) := by
  refine strictConcaveOn_of_deriv2_neg' (convex_Icc a b)
    (continuous_pathLossObjective d xTilde hd).continuousOn fun x hx => ?_
  have hderiv1 : deriv (pathLossObjective d xTilde) = pathLossDeriv d xTilde := by
    ext y
    exact (hasDerivAt_pathLossObjective d xTilde hd y).deriv
  change deriv (deriv (pathLossObjective d xTilde)) x < 0
  rw [hderiv1, (hasDerivAt_pathLossDeriv d xTilde hd x).deriv]
  exact pathLossSecondDeriv_neg_of_lt hM hd hab hRange hWidth hx

/-- Existence and uniqueness of the global maximizer of `pathLossObjective` on `ℝ` when all
receive antennas lie in `[a, b]` with `b - a < |d| / √3`. -/
theorem existsUnique_isMaxOn_pathLossObjective {M : ℕ} (hM : 0 < M) {d : ℝ} (hd : d ≠ 0)
    {xTilde : Fin M → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hRange : ∀ m, xTilde m ∈ Set.Icc a b) (hWidth : b - a < |d| / Real.sqrt 3) :
    ∃! x, IsMaxOn (pathLossObjective d xTilde) Set.univ x := by
  obtain ⟨x₀, hx₀Mem, hx₀Max⟩ := exists_isMaxOn_pathLossObjective_Icc hM hd hab hRange
  refine ⟨x₀, hx₀Max, fun x hxMax => ?_⟩
  have hxMem := mem_Icc_of_isMaxOn_pathLossObjective hM hd hRange hxMax
  have hConc := strictConcaveOn_pathLossObjective_Icc hM hd hab hRange hWidth
  by_contra hNe
  have hlt := hConc.2 hxMem hx₀Mem hNe (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle1 : pathLossObjective d xTilde ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x₀) ≤
      pathLossObjective d xTilde x := hxMax (Set.mem_univ _)
  have hle2 : pathLossObjective d xTilde ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x₀) ≤
      pathLossObjective d xTilde x₀ := hx₀Max (Set.mem_univ _)
  simp only [smul_eq_mul] at hlt hle1 hle2
  linarith

/-- Specialization of `strictConcaveOn_pathLossObjective_Icc` to sorted receive antennas
`xTilde 0 ≤ ... ≤ xTilde (M - 1)`. -/
theorem strictConcaveOn_pathLossObjective_Icc_of_monotone {M : ℕ} (hM : 0 < M) {d : ℝ}
    (hd : d ≠ 0) {xTilde : Fin M → ℝ} (hMono : Monotone xTilde)
    (hWidth : xTilde ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ - xTilde ⟨0, hM⟩ <
      |d| / Real.sqrt 3) :
    StrictConcaveOn ℝ (Set.Icc (xTilde ⟨0, hM⟩) (xTilde ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩))
      (pathLossObjective d xTilde) := by
  have hab : xTilde ⟨0, hM⟩ ≤ xTilde ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ :=
    hMono (Fin.mk_le_mk.mpr (Nat.zero_le _))
  refine strictConcaveOn_pathLossObjective_Icc hM hd hab (fun m => ?_) hWidth
  exact ⟨hMono (Fin.mk_le_mk.mpr (Nat.zero_le _)),
    hMono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt m.2))⟩

/-- Specialization of `existsUnique_isMaxOn_pathLossObjective` to sorted receive antennas
`xTilde 0 ≤ ... ≤ xTilde (M - 1)`. -/
theorem existsUnique_isMaxOn_pathLossObjective_of_monotone {M : ℕ} (hM : 0 < M) {d : ℝ}
    (hd : d ≠ 0) {xTilde : Fin M → ℝ} (hMono : Monotone xTilde)
    (hWidth : xTilde ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ - xTilde ⟨0, hM⟩ <
      |d| / Real.sqrt 3) :
    ∃! x, IsMaxOn (pathLossObjective d xTilde) Set.univ x := by
  have hab : xTilde ⟨0, hM⟩ ≤ xTilde ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ :=
    hMono (Fin.mk_le_mk.mpr (Nat.zero_le _))
  refine existsUnique_isMaxOn_pathLossObjective hM hd hab (fun m => ?_) hWidth
  exact ⟨hMono (Fin.mk_le_mk.mpr (Nat.zero_le _)),
    hMono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt m.2))⟩

/-! ### Symmetric Receive Antenna Arrays -/

/-- A receive-antenna array `xTilde : Fin M → ℝ` is symmetric around `xCenter` if paired
elements satisfy `xTilde (Fin.rev m) = 2 * xCenter - xTilde m`. -/
def IsSymmetricArray {M : ℕ} (xTilde : Fin M → ℝ) (xCenter : ℝ) : Prop :=
  ∀ m : Fin M, xTilde (Fin.rev m) = 2 * xCenter - xTilde m

/-- Definitional unfolding of `IsSymmetricArray`. -/
theorem isSymmetricArray_def {M : ℕ} (xTilde : Fin M → ℝ) (xCenter : ℝ) :
    IsSymmetricArray xTilde xCenter ↔
      ∀ m : Fin M, xTilde (Fin.rev m) = 2 * xCenter - xTilde m :=
  Iff.rfl

/-- For a nonempty symmetric receive-antenna array, the symmetry center equals the midpoint
`(xTilde 0 + xTilde (M - 1)) / 2`. -/
theorem isSymmetricArray_center_eq {M : ℕ} (hM : 0 < M) {xTilde : Fin M → ℝ} {xCenter : ℝ}
    (hSymm : IsSymmetricArray xTilde xCenter) :
    xCenter = (xTilde ⟨0, hM⟩ + xTilde ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) / 2 := by
  have h0 := hSymm ⟨0, hM⟩
  have hrev : Fin.rev (⟨0, hM⟩ : Fin M) = ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ := by
    ext
    simp [Fin.rev]
  rw [hrev] at h0
  linarith

/-- Symmetric pair cancellation in the first derivative `pathLossDeriv` at `xCenter`. -/
theorem pathLossDeriv_term_add_rev {M : ℕ} (d : ℝ) (hd : d ≠ 0) (xTilde : Fin M → ℝ)
    (xCenter : ℝ) (hSymm : IsSymmetricArray xTilde xCenter) (m : Fin M) :
    (2 * (xTilde m - xCenter)) / ((xCenter - xTilde m) ^ 2 + d ^ 2) ^ 2 +
      (2 * (xTilde (Fin.rev m) - xCenter)) /
        ((xCenter - xTilde (Fin.rev m)) ^ 2 + d ^ 2) ^ 2 = 0 := by
  have hpos : (xCenter - xTilde m) ^ 2 + d ^ 2 ≠ 0 := by positivity
  rw [hSymm m]
  field_simp
  ring

/-- For any array symmetric around `xCenter` and `d ≠ 0`, `xCenter` is a stationary point of
`pathLossObjective`: `pathLossDeriv d xTilde xCenter = 0`. -/
theorem pathLossDeriv_center_eq_zero {M : ℕ} (d : ℝ) (hd : d ≠ 0) (xTilde : Fin M → ℝ)
    (xCenter : ℝ) (hSymm : IsSymmetricArray xTilde xCenter) :
    pathLossDeriv d xTilde xCenter = 0 := by
  unfold pathLossDeriv
  set f : Fin M → ℝ := fun m =>
    (2 * (xTilde m - xCenter)) / ((xCenter - xTilde m) ^ 2 + d ^ 2) ^ 2
  have hrev : ∑ m : Fin M, f (Fin.rev m) = ∑ m : Fin M, f m :=
    Equiv.sum_comp Fin.revPerm f
  have hsum : (∑ m : Fin M, f m) + (∑ m : Fin M, f (Fin.rev m)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun m _ => ?_
    exact pathLossDeriv_term_add_rev d hd xTilde xCenter hSymm m
  linarith

/-- Repaired optimality theorem for symmetric receive-antenna arrays: under `0 < M`, `0 < d`,
`a ≤ b`, `∀ m, xTilde m ∈ [a, b]`, the array-span condition `b - a < d / √3`, and symmetry around
`xCenter`, `xCenter` is the unique global maximizer of `pathLossObjective d xTilde` on `ℝ`. -/
theorem isMaxOn_pathLossObjective_center {M : ℕ} (hM : 0 < M) {d : ℝ} (hd : 0 < d)
    {xTilde : Fin M → ℝ} {a b xCenter : ℝ} (hab : a ≤ b)
    (hRange : ∀ m, xTilde m ∈ Set.Icc a b) (hWidth : b - a < d / Real.sqrt 3)
    (hSymm : IsSymmetricArray xTilde xCenter) :
    IsMaxOn (pathLossObjective d xTilde) Set.univ xCenter ∧
      ∀ x, IsMaxOn (pathLossObjective d xTilde) Set.univ x → x = xCenter := by
  have hdNe : d ≠ 0 := hd.ne'
  have hWidthAbs : b - a < |d| / Real.sqrt 3 := by rwa [abs_of_pos hd]
  have hxCenterMem : xCenter ∈ Set.Icc a b := by
    have h0 := hSymm ⟨0, hM⟩
    have hm1 := (hRange ⟨0, hM⟩).1
    have hm2 := (hRange ⟨0, hM⟩).2
    have hr1 := (hRange (Fin.rev ⟨0, hM⟩)).1
    have hr2 := (hRange (Fin.rev ⟨0, hM⟩)).2
    constructor <;> linarith
  have hConc := strictConcaveOn_pathLossObjective_Icc hM hdNe hab hRange hWidthAbs
  have hDeriv0 : HasDerivAt (pathLossObjective d xTilde) 0 xCenter := by
    simpa [pathLossDeriv_center_eq_zero d hdNe xTilde xCenter hSymm] using
      hasDerivAt_pathLossObjective d xTilde hdNe xCenter
  have hStrictMax : ∀ y : ℝ, y ≠ xCenter →
      pathLossObjective d xTilde y < pathLossObjective d xTilde xCenter := by
    intro y hyNe
    have hLtOnIcc : ∀ z ∈ Set.Icc a b, z ≠ xCenter →
        pathLossObjective d xTilde z < pathLossObjective d xTilde xCenter := by
      intro z hzMem hzNe
      rcases lt_trichotomy z xCenter with hlt | rfl | hgt
      · have hsl := hConc.lt_slope_of_hasDerivAt hzMem hxCenterMem hlt hDeriv0
        rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hlt)] at hsl
        linarith
      · exact absurd rfl hzNe
      · have hsl := hConc.slope_lt_of_hasDerivAt hxCenterMem hzMem hgt hDeriv0
        rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt)] at hsl
        linarith
    rcases lt_trichotomy y a with hltA | heqA | hgtA
    · have hmono := strictMonoOn_pathLossObjective_Iic hM hdNe (fun m => (hRange m).1)
      have hya : pathLossObjective d xTilde y < pathLossObjective d xTilde a :=
        hmono hltA.le (Set.mem_Iic.mpr le_rfl) hltA
      rcases eq_or_ne a xCenter with rfl | haNe
      · exact hya
      · exact hya.trans (hLtOnIcc a (Set.left_mem_Icc.mpr hab) haNe)
    · rw [heqA] at hyNe ⊢
      exact hLtOnIcc a (Set.left_mem_Icc.mpr hab) hyNe
    · rcases le_or_gt y b with hleB | hgtB
      · exact hLtOnIcc y ⟨hgtA.le, hleB⟩ hyNe
      · have hanti := strictAntiOn_pathLossObjective_Ici hM hdNe (fun m => (hRange m).2)
        have hyb : pathLossObjective d xTilde y < pathLossObjective d xTilde b :=
          hanti (Set.mem_Ici.mpr le_rfl) hgtB.le hgtB
        rcases eq_or_ne b xCenter with rfl | hbNe
        · exact hyb
        · exact hyb.trans (hLtOnIcc b (Set.right_mem_Icc.mpr hab) hbNe)
  refine ⟨fun y _ => ?_, fun x hxMax => ?_⟩
  · rcases eq_or_ne y xCenter with rfl | hyNe
    · exact le_rfl
    · exact (hStrictMax y hyNe).le
  · by_contra hxNe
    have hle : pathLossObjective d xTilde xCenter ≤ pathLossObjective d xTilde x :=
      hxMax (Set.mem_univ xCenter)
    linarith [hStrictMax x hxNe]

/-- Specialization of `isMaxOn_pathLossObjective_center` to sorted symmetric receive antennas
`xTilde 0 ≤ ... ≤ xTilde (M - 1)`. -/
theorem isMaxOn_pathLossObjective_center_of_monotone {M : ℕ} (hM : 0 < M) {d : ℝ} (hd : 0 < d)
    {xTilde : Fin M → ℝ} (hMono : Monotone xTilde)
    (hWidth : xTilde ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ - xTilde ⟨0, hM⟩ <
      d / Real.sqrt 3)
    (hSymm : IsSymmetricArray xTilde
      ((xTilde ⟨0, hM⟩ + xTilde ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) / 2)) :
    IsMaxOn (pathLossObjective d xTilde) Set.univ
        ((xTilde ⟨0, hM⟩ + xTilde ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) / 2) ∧
      ∀ x, IsMaxOn (pathLossObjective d xTilde) Set.univ x →
        x = (xTilde ⟨0, hM⟩ + xTilde ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) / 2 := by
  have hab : xTilde ⟨0, hM⟩ ≤ xTilde ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ :=
    hMono (Fin.mk_le_mk.mpr (Nat.zero_le _))
  refine isMaxOn_pathLossObjective_center hM hd hab (fun m => ?_) hWidth hSymm
  exact ⟨hMono (Fin.mk_le_mk.mpr (Nat.zero_le _)),
    hMono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt m.2))⟩

/-- Stationarity implies unique global optimality under the small-span concavity condition:
when `0 < M`, `d ≠ 0`, `a ≤ b`, all receive antennas lie in `[a, b]` with `b - a < |d| / √3`,
and `x ∈ [a, b]` satisfies `pathLossDeriv d xTilde x = 0`, `x` is the unique global maximizer
of `pathLossObjective d xTilde` on `ℝ`. -/
theorem isMaxOn_pathLossObjective_of_deriv_eq_zero {M : ℕ} (hM : 0 < M) {d : ℝ} (hd : d ≠ 0)
    {xTilde : Fin M → ℝ} {a b x : ℝ} (hab : a ≤ b)
    (hRange : ∀ m, xTilde m ∈ Set.Icc a b) (hWidth : b - a < |d| / Real.sqrt 3)
    (hxMem : x ∈ Set.Icc a b) (hDeriv : pathLossDeriv d xTilde x = 0) :
    IsMaxOn (pathLossObjective d xTilde) Set.univ x ∧
      ∀ y, IsMaxOn (pathLossObjective d xTilde) Set.univ y → y = x := by
  have hConc := strictConcaveOn_pathLossObjective_Icc hM hd hab hRange hWidth
  have hDeriv0 : HasDerivAt (pathLossObjective d xTilde) 0 x := by
    simpa [hDeriv] using hasDerivAt_pathLossObjective d xTilde hd x
  have hStrictMax : ∀ y : ℝ, y ≠ x →
      pathLossObjective d xTilde y < pathLossObjective d xTilde x := by
    intro y hyNe
    have hLtOnIcc : ∀ z ∈ Set.Icc a b, z ≠ x →
        pathLossObjective d xTilde z < pathLossObjective d xTilde x := by
      intro z hzMem hzNe
      rcases lt_trichotomy z x with hlt | rfl | hgt
      · have hsl := hConc.lt_slope_of_hasDerivAt hzMem hxMem hlt hDeriv0
        rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hlt)] at hsl
        linarith
      · exact absurd rfl hzNe
      · have hsl := hConc.slope_lt_of_hasDerivAt hxMem hzMem hgt hDeriv0
        rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt)] at hsl
        linarith
    rcases lt_trichotomy y a with hltA | heqA | hgtA
    · have hmono := strictMonoOn_pathLossObjective_Iic hM hd (fun m => (hRange m).1)
      have hya : pathLossObjective d xTilde y < pathLossObjective d xTilde a :=
        hmono hltA.le (Set.mem_Iic.mpr le_rfl) hltA
      rcases eq_or_ne a x with rfl | haNe
      · exact hya
      · exact hya.trans (hLtOnIcc a (Set.left_mem_Icc.mpr hab) haNe)
    · rw [heqA] at hyNe ⊢
      exact hLtOnIcc a (Set.left_mem_Icc.mpr hab) hyNe
    · rcases le_or_gt y b with hleB | hgtB
      · exact hLtOnIcc y ⟨hgtA.le, hleB⟩ hyNe
      · have hanti := strictAntiOn_pathLossObjective_Ici hM hd (fun m => (hRange m).2)
        have hyb : pathLossObjective d xTilde y < pathLossObjective d xTilde b :=
          hanti (Set.mem_Ici.mpr le_rfl) hgtB.le hgtB
        rcases eq_or_ne b x with rfl | hbNe
        · exact hyb
        · exact hyb.trans (hLtOnIcc b (Set.right_mem_Icc.mpr hab) hbNe)
  refine ⟨fun y _ => ?_, fun y hyMax => ?_⟩
  · rcases eq_or_ne y x with rfl | hyNe
    · exact le_rfl
    · exact (hStrictMax y hyNe).le
  · by_contra hyNe
    have hle : pathLossObjective d xTilde x ≤ pathLossObjective d xTilde y :=
      hyMax (Set.mem_univ x)
    linarith [hStrictMax y hyNe]

/-! ### Exact Two-Antenna Analysis and Counterexample to Unguarded Symmetry Optimality -/

/-- Exact algebraic difference `L(x) - L(0)` for a symmetric two-antenna array `![-a, a]`. -/
theorem pathLossObjective_two_sub_center (d : ℝ) (hd : d ≠ 0) (a x : ℝ) :
    pathLossObjective d ![-a, a] x - pathLossObjective d ![-a, a] 0 =
      2 * x ^ 2 * (3 * a ^ 2 - d ^ 2 - x ^ 2) /
        ((a ^ 2 + d ^ 2) * ((x + a) ^ 2 + d ^ 2) * ((x - a) ^ 2 + d ^ 2)) := by
  simp only [pathLossObjective, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_neg_eq_add, zero_sub, neg_sq]
  have h1 : a ^ 2 + d ^ 2 ≠ 0 := by positivity
  have h2 : (x + a) ^ 2 + d ^ 2 ≠ 0 := by positivity
  have h3 : (x - a) ^ 2 + d ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Sharp characterization of global optimality at `x = 0` for `![-a, a]` with `0 < d` and
`0 ≤ a`: `0` is a global maximizer of `pathLossObjective d ![-a, a]` if and only if
`a ≤ d / √3`. -/
theorem isMaxOn_pathLossObjective_two_iff {d a : ℝ} (hd : 0 < d) (ha : 0 ≤ a) :
    IsMaxOn (pathLossObjective d ![-a, a]) Set.univ 0 ↔ a ≤ d / Real.sqrt 3 := by
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hthresh : a ≤ d / Real.sqrt 3 ↔ 3 * a ^ 2 ≤ d ^ 2 := by
    rw [le_div_iff₀ hsqrt]
    constructor
    · intro h
      have hsq : (a * Real.sqrt 3) ^ 2 ≤ d ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg ha hsqrt.le) h 2
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hsq
      linarith
    · intro h
      have hsq : (a * Real.sqrt 3) ^ 2 ≤ d ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        linarith
      exact le_of_sq_le_sq hsq hd.le
  rw [hthresh]
  constructor
  · intro hMax
    by_contra hGt
    push Not at hGt
    set x := Real.sqrt ((3 * a ^ 2 - d ^ 2) / 2)
    have hxSq : x ^ 2 = (3 * a ^ 2 - d ^ 2) / 2 := Real.sq_sqrt (by linarith)
    have hDiff := pathLossObjective_two_sub_center d hd.ne' a x
    have hnum : 0 < 2 * x ^ 2 * (3 * a ^ 2 - d ^ 2 - x ^ 2) := by
      have : 0 < x ^ 2 := by linarith
      have : 0 < 3 * a ^ 2 - d ^ 2 - x ^ 2 := by linarith
      positivity
    have hden : 0 < (a ^ 2 + d ^ 2) * ((x + a) ^ 2 + d ^ 2) * ((x - a) ^ 2 + d ^ 2) := by
      positivity
    have hpos : 0 < pathLossObjective d ![-a, a] x - pathLossObjective d ![-a, a] 0 := by
      rw [hDiff]
      exact div_pos hnum hden
    have hle : pathLossObjective d ![-a, a] x ≤ pathLossObjective d ![-a, a] 0 :=
      hMax (Set.mem_univ x)
    linarith
  · intro hLe x _
    have hDiff := pathLossObjective_two_sub_center d hd.ne' a x
    have hnum : 2 * x ^ 2 * (3 * a ^ 2 - d ^ 2 - x ^ 2) ≤ 0 := by
      have h1 : 0 ≤ 2 * x ^ 2 := by positivity
      have h2 : 3 * a ^ 2 - d ^ 2 - x ^ 2 ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos h1 h2
    have hden : 0 < (a ^ 2 + d ^ 2) * ((x + a) ^ 2 + d ^ 2) * ((x - a) ^ 2 + d ^ 2) := by
      positivity
    have hnonpos : pathLossObjective d ![-a, a] x - pathLossObjective d ![-a, a] 0 ≤ 0 := by
      rw [hDiff]
      exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
    change pathLossObjective d ![-a, a] x ≤ pathLossObjective d ![-a, a] 0
    linarith

/-- Every two-element array `![-a, a]` is symmetric around `0`. -/
theorem isSymmetricArray_two (a : ℝ) : IsSymmetricArray ![-a, a] 0 := by
  intro m
  fin_cases m <;> simp

/-- For `0 ≤ a`, the two-element array `![-a, a]` is monotone. -/
theorem monotone_two {a : ℝ} (ha : 0 ≤ a) : Monotone ![-a, a] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Evaluation of `pathLossObjective 1 ![-1, 1]` at the symmetry center `x = 0`. -/
theorem pathLossObjective_two_one_zero : pathLossObjective 1 ![-1, 1] 0 = 1 := by
  unfold pathLossObjective
  rw [Fin.sum_univ_two]
  norm_num

/-- Evaluation of `pathLossObjective 1 ![-1, 1]` at the antenna position `x = 1`. -/
theorem pathLossObjective_two_one_one : pathLossObjective 1 ![-1, 1] 1 = 6 / 5 := by
  unfold pathLossObjective
  rw [Fin.sum_univ_two]
  norm_num

/-- Disproof of the unguarded symmetry-optimality claim: for `M = 2`, `d = 1`, and
`xTilde = ![-1, 1]`, the array is symmetric around `0` and monotone, yet `x = 0` is not a
global maximizer of `pathLossObjective 1 ![-1, 1]` because `L(0) = 1 < 6/5 = L(1)`. -/
theorem not_isMaxOn_pathLossObjective_two_counterexample :
    ¬ IsMaxOn (pathLossObjective 1 ![-1, 1]) Set.univ 0 := by
  intro hMax
  have hle : pathLossObjective 1 ![-1, 1] 1 ≤ pathLossObjective 1 ![-1, 1] 0 :=
    hMax (Set.mem_univ (1 : ℝ))
  rw [pathLossObjective_two_one_zero, pathLossObjective_two_one_one] at hle
  norm_num at hle

end Papers.arxiv_2509_02166
