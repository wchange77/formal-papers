module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorii Trofimiuk, Evgeny Belyaev, Peter
   Trifonov, "Distributed Video Coding Based on Polar Codes", arXiv:2301.07566 (v1),
   https://arxiv.org/abs/2301.07566v1, DOI: https://doi.org/10.1109/LCOMM.2023.3237285. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07566.PolarSubchannel
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# One-Step Polarization, Recursive Subchannel Factorization, and Exact BEC Recursion

This module develops the one-step polarization transforms `polarStepMinus` and `polarStepPlus`, the
class `IsErasureLikeChannel` of erasure-like binary discrete memoryless channels, the recursive
output-bijection factorization of `polarSubchannel W (m + 1) i` for all depths $m \in \mathbb{N}$,
and the exact general-$m$ Bhattacharyya recursion for erasure-like channels and canonical binary
erasure channels `binaryErasurePMF`, strictly inside `namespace Papers.arxiv_2301_07566` under
standard Lean axioms.

## Main declarations

* **One-step polarization and erasure-like channels**:
  `polarStepMinus`, `polarStepMinus_def`, `polarStepMinus_apply`, `toReal_polarStepMinus_apply`,
  `polarStepPlus`, `polarStepPlus_def`, `polarStepPlus_apply`, `toReal_polarStepPlus_apply`,
  `binaryChannelBhattacharyya_polarStepPlus`, `IsErasureLikeChannel`, `isErasureLikeChannel_def`,
  `isErasureLikeChannel_iff`, `IsErasureLikeChannel.binaryErasurePMF`,
  `IsErasureLikeChannel.polarStepMinus`, `IsErasureLikeChannel.polarStepPlus`,
  `binaryChannelBhattacharyya_polarStepMinus_of_isErasureLike`.
* **Recursive output-bijection factorization and BEC Bhattacharyya polynomials**:
  `polarSubchannel_succ_even_equiv`, `polarSubchannel_succ_odd_equiv`,
  `polarSubchannelBhattacharyya_zero`, `polarSubchannelBhattacharyya_succ_odd`, `becPolarMinus`,
  `becPolarMinus_def`, `becPolarPlus`, `becPolarPlus_def`, `becSubchannelZ`,
  `becSubchannelZ_zero`, `becSubchannelZ_succ`, `continuous_becSubchannelZ`,
  `becSubchannelZ_mem_Icc`, `strictMonoOn_becSubchannelZ`, `IsErasureLikeChannel.polarSubchannel`,
  `polarSubchannelBhattacharyya_eq_becSubchannelZ_of_isErasureLike`,
  `polarSubchannelBhattacharyya_binaryErasurePMF`.

## Source correspondence

* `background.tex` (Section II-C, lines 88–105) and `polardvc.tex` (Section IV, lines 70–98):
  exact one-step and general-$m$ recursive polarization identities and BEC Bhattacharyya
  polynomial characterization supporting the Section IV reliability-sequence analysis.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_07566

open Finset Matrix InformationTheory
open scoped BigOperators ENNReal NNReal Matrix

/-! ### 1. One-step polarization, erasure-like channels, and exact one-step identities -/

private lemma zmod_two_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by revert b; decide
private lemma zmod_two_add_cancel_right (a b : ZMod 2) : a + b + b = a := by revert a b; decide

private lemma sum_zmod_two_ennreal (f : ZMod 2 → ℝ≥0∞) : (∑ x : ZMod 2, f x) = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

private lemma sum_zmod_two_real (f : ZMod 2 → ℝ) : (∑ x : ZMod 2, f x) = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

private lemma map_pair_right_apply {Y α : Type*} [DecidableEq α] (p : PMF Y) (a a' : α) (y : Y) :
    (p.map (fun y' ↦ (y', a'))) (y, a) = if a = a' then p y else 0 := by
  classical
  rw [PMF.map_apply]
  by_cases ha : a = a'
  · subst ha; simp only [↓reduceIte]
    rw [tsum_eq_single y] <;> [simp; (intro y' hy'; simp [hy'.symm])]
  · simp only [ha, ↓reduceIte]; exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [ha]

private lemma map_pair_left_apply {Y α : Type*} [DecidableEq α] (p : PMF Y) (a a' : α) (y : Y) :
    (p.map (fun y' ↦ (a', y'))) (a, y) = if a = a' then p y else 0 := by
  classical
  rw [PMF.map_apply]
  by_cases ha : a = a'
  · subst ha; simp only [↓reduceIte]
    rw [tsum_eq_single y] <;> [simp; (intro y' hy'; simp [hy'.symm])]
  · simp only [ha, ↓reduceIte]; exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [ha]

private lemma bind_pair_apply {Y : Type*} (p q : PMF Y) (y₀ y₁ : Y) :
    (p.bind fun a ↦ q.map fun b ↦ (a, b)) (y₀, y₁) = p y₀ * q y₁ := by
  classical
  rw [PMF.bind_apply]; simp_rw [map_pair_left_apply]
  rw [tsum_eq_single y₀] <;> [simp; (intro a ha; simp [ha.symm])]

/-- The one-step minus (bad) polarized binary channel $W^-(y_0, y_1 \mid u_0)$ obtained by
combining two independent copies of `W` with the Arıkan kernel and marginalizing over a uniform
second input bit $u_1 \in \mathbb{F}_2$. -/
def polarStepMinus {Y : Type*} (W : ZMod 2 → PMF Y) : ZMod 2 → PMF (Y × Y) :=
  fun u₀ ↦ (PMF.uniformFintype (ZMod 2)).bind fun u₁ ↦
    (W (u₀ + u₁)).bind fun y₀ ↦ (W u₁).map fun y₁ ↦ (y₀, y₁)
/-- Definitional expansion of `polarStepMinus`. -/
theorem polarStepMinus_def {Y : Type*} (W : ZMod 2 → PMF Y) (u₀ : ZMod 2) :
    polarStepMinus W u₀ = (PMF.uniformFintype (ZMod 2)).bind fun u₁ ↦
      (W (u₀ + u₁)).bind fun y₀ ↦ (W u₁).map fun y₁ ↦ (y₀, y₁) := by rfl
/-- Exact `ℝ≥0∞`-valued transition probability formula for `polarStepMinus`. -/
@[simp, grind =]
theorem polarStepMinus_apply {Y : Type*} (W : ZMod 2 → PMF Y) (u₀ : ZMod 2) (y₀ y₁ : Y) :
    polarStepMinus W u₀ (y₀, y₁) =
      (2 : ℝ≥0∞)⁻¹ * (W u₀ y₀ * W 0 y₁ + W (u₀ + 1) y₀ * W 1 y₁) := by
  rw [polarStepMinus_def, PMF.bind_apply, tsum_fintype]
  simp_rw [PMF.uniformFintype_apply, ZMod.card, Nat.cast_ofNat, bind_pair_apply]
  rw [sum_zmod_two_ennreal, ← mul_add, add_zero]
/-- Real-valued transition probability formula for `polarStepMinus`. -/
theorem toReal_polarStepMinus_apply {Y : Type*} (W : ZMod 2 → PMF Y) (u₀ : ZMod 2) (y₀ y₁ : Y) :
    (polarStepMinus W u₀ (y₀, y₁)).toReal = (1 / 2 : ℝ) *
      ((W u₀ y₀).toReal * (W 0 y₁).toReal + (W (u₀ + 1) y₀).toReal * (W 1 y₁).toReal) := by
  rw [polarStepMinus_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div,
    ENNReal.toReal_add (ENNReal.mul_ne_top ((W u₀).apply_ne_top y₀) ((W 0).apply_ne_top y₁))
      (ENNReal.mul_ne_top ((W (u₀ + 1)).apply_ne_top y₀) ((W 1).apply_ne_top y₁)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]

/-- The one-step plus (good) polarized binary channel $W^+(y_0, y_1, u_0 \mid u_1)$ obtained by
combining two independent copies of `W` with the Arıkan kernel and revealing the uniform first bit
$u_0 \in \mathbb{F}_2$ at the receiver. -/
def polarStepPlus {Y : Type*} (W : ZMod 2 → PMF Y) : ZMod 2 → PMF ((Y × Y) × ZMod 2) :=
  fun u₁ ↦ (PMF.uniformFintype (ZMod 2)).bind fun u₀ ↦
    (W (u₀ + u₁)).bind fun y₀ ↦ (W u₁).map fun y₁ ↦ ((y₀, y₁), u₀)
/-- Definitional expansion of `polarStepPlus`. -/
theorem polarStepPlus_def {Y : Type*} (W : ZMod 2 → PMF Y) (u₁ : ZMod 2) :
    polarStepPlus W u₁ = (PMF.uniformFintype (ZMod 2)).bind fun u₀ ↦
      (W (u₀ + u₁)).bind fun y₀ ↦ (W u₁).map fun y₁ ↦ ((y₀, y₁), u₀) := by rfl
/-- Exact `ℝ≥0∞`-valued transition probability formula for `polarStepPlus`. -/
@[simp, grind =]
theorem polarStepPlus_apply {Y : Type*} (W : ZMod 2 → PMF Y) (u₁ : ZMod 2)
    (y₀ y₁ : Y) (u₀ : ZMod 2) :
    polarStepPlus W u₁ ((y₀, y₁), u₀) = (2 : ℝ≥0∞)⁻¹ * (W (u₀ + u₁) y₀ * W u₁ y₁) := by
  classical
  rw [polarStepPlus_def, PMF.bind_apply, tsum_fintype]
  have hinner : ∀ u₀' : ZMod 2,
      ((W (u₀' + u₁)).bind fun y₀' ↦ (W u₁).map fun y₁' ↦ ((y₀', y₁'), u₀')) ((y₀, y₁), u₀) =
        if u₀ = u₀' then W (u₀' + u₁) y₀ * W u₁ y₁ else 0 := by
    intro u₀'
    have hcomp :
        ((W (u₀' + u₁)).bind fun y₀' ↦ (W u₁).map fun y₁' ↦ ((y₀', y₁'), u₀')) =
          ((W (u₀' + u₁)).bind fun y₀' ↦ (W u₁).map fun y₁' ↦ (y₀', y₁')).map (·, u₀') := by
      rw [PMF.map_bind]; congr 1; funext y₀'; rw [PMF.map_comp]; rfl
    rw [hcomp, map_pair_right_apply, bind_pair_apply]
  simp_rw [hinner, PMF.uniformFintype_apply, ZMod.card, Nat.cast_ofNat, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]; simp
/-- Real-valued transition probability formula for `polarStepPlus`. -/
theorem toReal_polarStepPlus_apply {Y : Type*} (W : ZMod 2 → PMF Y) (u₁ : ZMod 2)
    (y₀ y₁ : Y) (u₀ : ZMod 2) :
    (polarStepPlus W u₁ ((y₀, y₁), u₀)).toReal =
      (1 / 2 : ℝ) * ((W (u₀ + u₁) y₀).toReal * (W u₁ y₁).toReal) := by
  rw [polarStepPlus_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div,
    ENNReal.toReal_mul]

/-- Universal exact squaring law for the one-step plus channel: for any binary discrete memoryless
channel `W`, $Z(W^+) = Z(W)^2$. -/
theorem binaryChannelBhattacharyya_polarStepPlus {Y : Type*} [Fintype Y] (W : ZMod 2 → PMF Y) :
    binaryChannelBhattacharyya (polarStepPlus W) = (binaryChannelBhattacharyya W) ^ 2 := by
  rw [binaryChannelBhattacharyya_eq_sum, Fintype.sum_prod_type]
  have hterm : ∀ (p : Y × Y) (u₀ : ZMod 2),
      Real.sqrt ((polarStepPlus W 0 (p, u₀)).toReal * (polarStepPlus W 1 (p, u₀)).toReal) =
        (1 / 2 : ℝ) * (Real.sqrt ((W 0 p.1).toReal * (W 1 p.1).toReal) *
          Real.sqrt ((W 0 p.2).toReal * (W 1 p.2).toReal)) := by
    rintro ⟨y₀, y₁⟩ u₀; rw [toReal_polarStepPlus_apply, toReal_polarStepPlus_apply]
    have hpair : (W (u₀ + 0) y₀).toReal * (W (u₀ + 1) y₀).toReal =
        (W 0 y₀).toReal * (W 1 y₀).toReal := by
      rcases zmod_two_eq_zero_or_one u₀ with rfl | rfl
      · simp
      · rw [add_zero, show (1 + 1 : ZMod 2) = 0 by decide, mul_comm]
    have hrearr :
        (1 / 2 : ℝ) * ((W (u₀ + 0) y₀).toReal * (W 0 y₁).toReal) *
          ((1 / 2 : ℝ) * ((W (u₀ + 1) y₀).toReal * (W 1 y₁).toReal)) =
          (1 / 2 : ℝ) ^ 2 *
            (((W 0 y₀).toReal * (W 1 y₀).toReal) * ((W 0 y₁).toReal * (W 1 y₁).toReal)) := by
      rw [← hpair]; ring
    rw [hrearr, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num),
      Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  calc
    ∑ p : Y × Y, ∑ u₀ : ZMod 2,
        Real.sqrt ((polarStepPlus W 0 (p, u₀)).toReal * (polarStepPlus W 1 (p, u₀)).toReal)
      = ∑ p : Y × Y, Real.sqrt ((W 0 p.1).toReal * (W 1 p.1).toReal) *
          Real.sqrt ((W 0 p.2).toReal * (W 1 p.2).toReal) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_; simp_rw [hterm p]; rw [sum_zmod_two_real]; ring
    _ = ∑ y₀ : Y, ∑ y₁ : Y, Real.sqrt ((W 0 y₀).toReal * (W 1 y₀).toReal) *
          Real.sqrt ((W 0 y₁).toReal * (W 1 y₁).toReal) := Fintype.sum_prod_type _
    _ = (∑ y₀ : Y, Real.sqrt ((W 0 y₀).toReal * (W 1 y₀).toReal)) *
          (∑ y₁ : Y, Real.sqrt ((W 0 y₁).toReal * (W 1 y₁).toReal)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (binaryChannelBhattacharyya W) ^ 2 := by rw [binaryChannelBhattacharyya_eq_sum, sq]

/-- A binary discrete channel `W : ZMod 2 → PMF Y` is *erasure-like* if every output
symbol `y : Y` is either an erasure symbol (`W 0 y = W 1 y`) or determines the input bit
unambiguously (`W 0 y = 0 ∨ W 1 y = 0`). -/
def IsErasureLikeChannel {Y : Type*} (W : ZMod 2 → PMF Y) : Prop :=
  ∀ y : Y, W 0 y = W 1 y ∨ W 0 y = 0 ∨ W 1 y = 0
/-- Definitional expansion of `IsErasureLikeChannel`. -/
theorem isErasureLikeChannel_def {Y : Type*} (W : ZMod 2 → PMF Y) :
    IsErasureLikeChannel W = (∀ y : Y, W 0 y = W 1 y ∨ W 0 y = 0 ∨ W 1 y = 0) := by rfl
/-- Equivalence characterization of `IsErasureLikeChannel`. -/
@[simp, grind =] theorem isErasureLikeChannel_iff {Y : Type*} {W : ZMod 2 → PMF Y} :
    IsErasureLikeChannel W ↔ ∀ y : Y, W 0 y = W 1 y ∨ W 0 y = 0 ∨ W 1 y = 0 := by exact Iff.rfl

/-- Every canonical binary erasure channel `binaryErasurePMF p _ _` is erasure-like. -/
theorem IsErasureLikeChannel.binaryErasurePMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsErasureLikeChannel (Papers.arxiv_2301_07566.binaryErasurePMF p hp0 hp1) := by
  intro y
  cases y with
  | none => exact Or.inl (by simp)
  | some b =>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl
    · right; right; simp [show (0 : ZMod 2) ≠ 1 by decide]
    · right; left; simp [show (1 : ZMod 2) ≠ 0 by decide]

private lemma polarStepMinus_zero_or_one_eq_zero {Y : Type*} {W : ZMod 2 → PMF Y}
    {y₀ y₁ : Y} (h0 : W 0 y₀ = 0 ∨ W 1 y₀ = 0) (h1 : W 0 y₁ = 0 ∨ W 1 y₁ = 0) :
    polarStepMinus W 0 (y₀, y₁) = 0 ∨ polarStepMinus W 1 (y₀, y₁) = 0 := by
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases h0 with h00 | h01 <;> rcases h1 with h10 | h11'
  · right; simp [polarStepMinus_apply, h11, h00, h10]
  · left; simp [polarStepMinus_apply, h00, h11']
  · left; simp [polarStepMinus_apply, h01, h10]
  · right; simp [polarStepMinus_apply, h11, h01, h11']

/-- The one-step minus channel of an erasure-like channel is erasure-like. -/
theorem IsErasureLikeChannel.polarStepMinus {Y : Type*} {W : ZMod 2 → PMF Y}
    (hW : IsErasureLikeChannel W) : IsErasureLikeChannel (polarStepMinus W) := by
  rintro ⟨y₀, y₁⟩
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases hW y₀ with h0eq | h0z
  · left; simp only [polarStepMinus_apply, zero_add, h11, h0eq]
  · rcases hW y₁ with h1eq | h1z
    · left; simp only [polarStepMinus_apply, zero_add, h11, h1eq, add_comm]
    · exact Or.inr (polarStepMinus_zero_or_one_eq_zero h0z h1z)

/-- The one-step plus channel of an erasure-like channel is erasure-like. -/
theorem IsErasureLikeChannel.polarStepPlus {Y : Type*} {W : ZMod 2 → PMF Y}
    (hW : IsErasureLikeChannel W) : IsErasureLikeChannel (polarStepPlus W) := by
  rintro ⟨⟨y₀, y₁⟩, u₀⟩
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases hW y₁ with h1eq | h10 | h11'
  · rcases hW y₀ with h0eq | h00 | h01
    · left; rcases zmod_two_eq_zero_or_one u₀ with rfl | rfl <;>
        simp [polarStepPlus_apply, h11, h0eq, h1eq]
    · rcases zmod_two_eq_zero_or_one u₀ with rfl | rfl
      · right; left; simp [polarStepPlus_apply, h00]
      · right; right; simp [polarStepPlus_apply, h11, h00]
    · rcases zmod_two_eq_zero_or_one u₀ with rfl | rfl
      · right; right; simp [polarStepPlus_apply, h01]
      · right; left; simp [polarStepPlus_apply, h01]
  · right; left; simp [polarStepPlus_apply, h10]
  · right; right; simp [polarStepPlus_apply, h11']

/-- Exact one-step minus Bhattacharyya identity for erasure-like channels: if
`IsErasureLikeChannel W`, then $Z(W^-) = 2 Z(W) - Z(W)^2$. -/
theorem binaryChannelBhattacharyya_polarStepMinus_of_isErasureLike {Y : Type*} [Fintype Y]
    {W : ZMod 2 → PMF Y} (hW : IsErasureLikeChannel W) :
    binaryChannelBhattacharyya (polarStepMinus W) =
      2 * binaryChannelBhattacharyya W - (binaryChannelBhattacharyya W) ^ 2 := by
  classical
  let E : Finset Y := Finset.univ.filter fun y ↦ W 0 y = W 1 y
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  have hZ_eq0 : binaryChannelBhattacharyya W = ∑ y ∈ E, (W 0 y).toReal := by
    rw [binaryChannelBhattacharyya_eq_sum, ← Finset.sum_add_sum_compl E]
    have hE : ∑ y ∈ E, Real.sqrt ((W 0 y).toReal * (W 1 y).toReal) = ∑ y ∈ E, (W 0 y).toReal :=
      Finset.sum_congr rfl fun y hy ↦ by
        rw [← (Finset.mem_filter.mp hy).2, Real.sqrt_mul_self ENNReal.toReal_nonneg]
    have hEc : ∑ y ∈ Eᶜ, Real.sqrt ((W 0 y).toReal * (W 1 y).toReal) = 0 := by
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hne : W 0 y ≠ W 1 y := fun h ↦
        (Finset.mem_compl.mp hy) (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
      rcases hW y with heq | h0 | h1 <;> [exact (hne heq).elim; simp [h0]; simp [h1]]
    rw [hE, hEc, add_zero]
  have hZ_eq1 : binaryChannelBhattacharyya W = ∑ y ∈ E, (W 1 y).toReal := by
    rw [hZ_eq0]; exact Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2]
  have hEc0 : ∑ y ∈ Eᶜ, (W 0 y).toReal = 1 - binaryChannelBhattacharyya W := by
    have htot := PMF.sum_toReal_eq_one (W 0)
    rw [← Finset.sum_add_sum_compl E, ← hZ_eq0] at htot; linarith
  have hEc1 : ∑ y ∈ Eᶜ, (W 1 y).toReal = 1 - binaryChannelBhattacharyya W := by
    have htot := PMF.sum_toReal_eq_one (W 1)
    rw [← Finset.sum_add_sum_compl E, ← hZ_eq1] at htot; linarith
  have hsum_all : ∑ y : Y, ((W 0 y).toReal + (W 1 y).toReal) = 2 := by
    rw [Finset.sum_add_distrib, PMF.sum_toReal_eq_one (W 0), PMF.sum_toReal_eq_one (W 1)]
    norm_num
  have hsum_Ec : ∑ y ∈ Eᶜ, ((W 0 y).toReal + (W 1 y).toReal) =
      2 * (1 - binaryChannelBhattacharyya W) := by
    rw [Finset.sum_add_distrib, hEc0, hEc1]; ring
  let S (y₀ y₁ : Y) : ℝ :=
    Real.sqrt ((polarStepMinus W 0 (y₀, y₁)).toReal * (polarStepMinus W 1 (y₀, y₁)).toReal)
  have hterm_left : ∀ y₀ ∈ E, ∀ y₁ : Y,
      S y₀ y₁ = (1 / 2 : ℝ) * (W 0 y₀).toReal * ((W 0 y₁).toReal + (W 1 y₁).toReal) := by
    intro y₀ hy₀ y₁; have heq : W 0 y₀ = W 1 y₀ := (Finset.mem_filter.mp hy₀).2
    have hm : polarStepMinus W 0 (y₀, y₁) = polarStepMinus W 1 (y₀, y₁) := by
      simp only [polarStepMinus_apply, zero_add, h11, heq]
    dsimp only [S]
    rw [← hm, Real.sqrt_mul_self ENNReal.toReal_nonneg, toReal_polarStepMinus_apply,
      zero_add, ← heq]; ring
  have hterm_right : ∀ y₀ : Y, ∀ y₁ ∈ E,
      S y₀ y₁ = (1 / 2 : ℝ) * ((W 0 y₀).toReal + (W 1 y₀).toReal) * (W 0 y₁).toReal := by
    intro y₀ y₁ hy₁; have heq : W 0 y₁ = W 1 y₁ := (Finset.mem_filter.mp hy₁).2
    have hm : polarStepMinus W 0 (y₀, y₁) = polarStepMinus W 1 (y₀, y₁) := by
      simp only [polarStepMinus_apply, zero_add, h11, heq, add_comm]
    dsimp only [S]
    rw [← hm, Real.sqrt_mul_self ENNReal.toReal_nonneg, toReal_polarStepMinus_apply,
      zero_add, ← heq]; ring
  have hterm_zero : ∀ y₀ ∈ Eᶜ, ∀ y₁ ∈ Eᶜ, S y₀ y₁ = 0 := by
    intro y₀ hy₀ y₁ hy₁
    have h0z : W 0 y₀ = 0 ∨ W 1 y₀ = 0 := (hW y₀).resolve_left fun h ↦
      (Finset.mem_compl.mp hy₀) (Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, h⟩)
    have h1z : W 0 y₁ = 0 ∨ W 1 y₁ = 0 := (hW y₁).resolve_left fun h ↦
      (Finset.mem_compl.mp hy₁) (Finset.mem_filter.mpr ⟨Finset.mem_univ y₁, h⟩)
    dsimp only [S]
    rcases polarStepMinus_zero_or_one_eq_zero h0z h1z with h0 | h1 <;> [simp [h0]; simp [h1]]
  rw [binaryChannelBhattacharyya_eq_sum, Fintype.sum_prod_type, ← Finset.sum_add_sum_compl E]
  have hpart1 : ∑ y₀ ∈ E, ∑ y₁ : Y, S y₀ y₁ = binaryChannelBhattacharyya W := by
    calc
      _ = ∑ y₀ ∈ E, ∑ y₁ : Y, (1 / 2 : ℝ) * (W 0 y₀).toReal * ((W 0 y₁).toReal + (W 1 y₁).toReal) :=
          Finset.sum_congr rfl fun y₀ hy₀ ↦ Finset.sum_congr rfl fun y₁ _ ↦ hterm_left y₀ hy₀ y₁
      _ = ∑ y₀ ∈ E, (1 / 2 : ℝ) * (W 0 y₀).toReal * ∑ y₁ : Y, ((W 0 y₁).toReal + (W 1 y₁).toReal) :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ y₀ ∈ E, (W 0 y₀).toReal := by
          rw [hsum_all]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = binaryChannelBhattacharyya W := hZ_eq0.symm
  have hpart2 : ∑ y₀ ∈ Eᶜ, ∑ y₁ : Y, S y₀ y₁ =
      (1 - binaryChannelBhattacharyya W) * binaryChannelBhattacharyya W := by
    calc
      _ = ∑ y₀ ∈ Eᶜ, ((∑ y₁ ∈ E, S y₀ y₁) + (∑ y₁ ∈ Eᶜ, S y₀ y₁)) :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_add_sum_compl E _).symm
      _ = ∑ y₀ ∈ Eᶜ, ∑ y₁ ∈ E, (1 / 2 : ℝ) * ((W 0 y₀).toReal +
        (W 1 y₀).toReal) * (W 0 y₁).toReal := by
          refine Finset.sum_congr rfl fun y₀ hy₀ ↦ ?_
          rw [Finset.sum_eq_zero fun y₁ hy₁ ↦ hterm_zero y₀ hy₀ y₁ hy₁, add_zero]
          exact Finset.sum_congr rfl fun y₁ hy₁ ↦ hterm_right y₀ y₁ hy₁
      _ = ∑ y₀ ∈ Eᶜ, (1 / 2 : ℝ) * ((W 0 y₀).toReal +
        (W 1 y₀).toReal) * ∑ y₁ ∈ E, (W 0 y₁).toReal :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (1 / 2 : ℝ) * (∑ y₀ ∈ Eᶜ, ((W 0 y₀).toReal + (W 1 y₀).toReal)) *
            binaryChannelBhattacharyya W := by
          rw [← hZ_eq0, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = (1 - binaryChannelBhattacharyya W) * binaryChannelBhattacharyya W := by
          rw [hsum_Ec]; ring
  rw [hpart1, hpart2]; ring

/-! ### 2. Recursive output-bijection factorization of `polarSubchannel` -/

private def splitXorEquiv (n : ℕ) :
    (Fin (2 * n) → ZMod 2) ≃ (Fin n → ZMod 2) × (Fin n → ZMod 2) where
  toFun f :=
    (fun a ↦ f ⟨2 * a.1, by have := a.isLt; omega⟩ + f ⟨2 * a.1 + 1, by have := a.isLt; omega⟩,
     fun a ↦ f ⟨2 * a.1 + 1, by have := a.isLt; omega⟩)
  invFun p j :=
    if j.1 % 2 = 0 then
      p.1 ⟨j.1 / 2, by have := j.isLt; omega⟩ + p.2 ⟨j.1 / 2, by have := j.isLt; omega⟩
    else p.2 ⟨j.1 / 2, by have := j.isLt; omega⟩
  left_inv f := by
    funext j; have := j.isLt
    by_cases h : j.1 % 2 = 0
    · simp only [h, ↓reduceIte]
      rw [show (⟨2 * (j.1 / 2), by omega⟩ : Fin (2 * n)) = j by ext; dsimp; omega,
        zmod_two_add_cancel_right]
    · simp only [h, ↓reduceIte]
      rw [show (⟨2 * (j.1 / 2) + 1, by omega⟩ : Fin (2 * n)) = j by ext; dsimp; omega]
  right_inv p := by
    rcases p with ⟨v, w⟩
    refine Prod.ext (funext fun a ↦ ?_) (funext fun a ↦ ?_)
    · have := a.isLt
      have h0 : (2 * a.1) % 2 = 0 := by omega
      have h1 : (2 * a.1 + 1) % 2 ≠ 0 := by omega
      dsimp only; simp only [h0, h1, ↓reduceIte]
      rw [show (⟨2 * a.1 / 2, by omega⟩ : Fin n) = a by ext; dsimp; omega,
        show (⟨(2 * a.1 + 1) / 2, by omega⟩ : Fin n) = a by ext; dsimp; omega,
        zmod_two_add_cancel_right]
    · have := a.isLt
      have h1 : (2 * a.1 + 1) % 2 ≠ 0 := by omega
      dsimp only; simp only [h1, ↓reduceIte]
      rw [show (⟨(2 * a.1 + 1) / 2, by omega⟩ : Fin n) = a by ext; dsimp; omega]

private lemma splitXorEquiv_symm_even {n : ℕ} (v w : Fin n → ZMod 2) (j : Fin (2 * n))
    (hm : j.1 % 2 = 0) : (splitXorEquiv n).symm (v, w) j =
      v ⟨j.1 / 2, by have := j.isLt; omega⟩ + w ⟨j.1 / 2, by have := j.isLt; omega⟩ := by
  change (if j.1 % 2 = 0 then _ else _) = _; simp [hm]

private lemma splitXorEquiv_symm_odd {n : ℕ} (v w : Fin n → ZMod 2) (j : Fin (2 * n))
    (hm : j.1 % 2 ≠ 0) :
    (splitXorEquiv n).symm (v, w) j = w ⟨j.1 / 2, by have := j.isLt; omega⟩ := by
  change (if j.1 % 2 = 0 then _ else _) = _; simp [hm]

private def splitHeadEquiv (n : ℕ) : (Fin (n + 1) → ZMod 2) ≃ ZMod 2 × (Fin n → ZMod 2) where
  toFun f := (f 0, fun j ↦ f ⟨j.1 + 1, by have := j.isLt; omega⟩)
  invFun p j := if h : j.1 = 0 then p.1 else p.2 ⟨j.1 - 1, by have := j.isLt; omega⟩
  left_inv f := by
    funext j; have := j.isLt
    by_cases h : j.1 = 0
    · simp only [h, ↓reduceDIte]; congr 1; ext; exact h.symm
    · simp only [h, ↓reduceDIte]; congr 1; ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨u, g⟩; refine Prod.ext (by simp) (funext fun j ↦ ?_)
    have hne : j.1 + 1 ≠ 0 := by omega
    dsimp only; simp only [hne, ↓reduceDIte]; rfl

private lemma splitHeadEquiv_symm_zero {n : ℕ} (u : ZMod 2) (g : Fin n → ZMod 2)
    (j : Fin (n + 1)) (hz : j.1 = 0) : (splitHeadEquiv n).symm (u, g) j = u := by
  change (if h : j.1 = 0 then u else _) = _; simp [hz]

private lemma splitHeadEquiv_symm_pos {n : ℕ} (u : ZMod 2) (g : Fin n → ZMod 2)
    (j : Fin (n + 1)) (hne : j.1 ≠ 0) :
    (splitHeadEquiv n).symm (u, g) j = g ⟨j.1 - 1, by have := j.isLt; omega⟩ := by
  change (if h : j.1 = 0 then u else _) = _; simp [hne]

private def splitLastEquiv (n : ℕ) : (Fin (n + 1) → ZMod 2) ≃ (Fin n → ZMod 2) × ZMod 2 where
  toFun f := (fun j ↦ f ⟨j.1, by have := j.isLt; omega⟩, f ⟨n, by omega⟩)
  invFun p j := if h : j.1 < n then p.1 ⟨j.1, h⟩ else p.2
  left_inv f := by
    funext j; have := j.isLt
    by_cases h : j.1 < n
    · simp [h]
    · simp only [h, ↓reduceDIte]; congr 1; ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨g, u⟩; refine Prod.ext (funext fun j ↦ by simp [j.isLt]) (by simp)

private def castFinFunEquiv {a b : ℕ} (h : a = b) : (Fin a → ZMod 2) ≃ (Fin b → ZMod 2) where
  toFun f j := f ⟨j.1, by have := j.isLt; omega⟩
  invFun g j := g ⟨j.1, by have := j.isLt; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def splitYEquiv (m : ℕ) (Y : Type*) :
    (Fin (2 ^ (m + 1)) → Y) ≃ (Fin (2 ^ m) → Y) × (Fin (2 ^ m) → Y) where
  toFun y := (fun b ↦ y (finProdTwoEquiv m (b, 0)), fun b ↦ y (finProdTwoEquiv m (b, 1)))
  invFun p j :=
    if ((finProdTwoEquiv m).symm j).2 = 0 then p.1 ((finProdTwoEquiv m).symm j).1
    else p.2 ((finProdTwoEquiv m).symm j).1
  left_inv y := by
    funext j; dsimp only; set q := (finProdTwoEquiv m).symm j with hq
    by_cases h : q.2 = 0
    · simp only [h, ↓reduceIte]
      have hpair : (q.1, (0 : Fin 2)) = q := Prod.ext rfl h.symm
      rw [hpair, hq, (finProdTwoEquiv m).apply_symm_apply]
    · simp only [h, ↓reduceIte]
      have h1 : q.2 = 1 := by
        have hlt := q.2.isLt; ext; have hne : q.2.1 ≠ 0 := fun hz ↦ h (Fin.ext hz); omega
      have hpair : (q.1, (1 : Fin 2)) = q := Prod.ext rfl h1.symm
      rw [hpair, hq, (finProdTwoEquiv m).apply_symm_apply]
  right_inv p := by rcases p with ⟨y₀, y₁⟩; ext b <;> simp

private lemma vecMul_polarTransformMatrix_succ (m : ℕ) (u : Fin (2 ^ (m + 1)) → ZMod 2)
    (b : Fin (2 ^ m)) :
    (u ᵥ* polarTransformMatrix (m + 1)) (finProdTwoEquiv m (b, 0)) =
      ((fun a ↦ u (finProdTwoEquiv m (a, 0)) + u (finProdTwoEquiv m (a, 1))) ᵥ*
        polarTransformMatrix m) b ∧
    (u ᵥ* polarTransformMatrix (m + 1)) (finProdTwoEquiv m (b, 1)) =
      ((fun a ↦ u (finProdTwoEquiv m (a, 1))) ᵥ* polarTransformMatrix m) b := by
  have hgen : ∀ c : Fin 2,
      (u ᵥ* polarTransformMatrix (m + 1)) (finProdTwoEquiv m (b, c)) =
        ∑ a : Fin (2 ^ m),
          (u (finProdTwoEquiv m (a, 0)) * arikanKernel 0 c +
           u (finProdTwoEquiv m (a, 1)) * arikanKernel 1 c) * polarTransformMatrix m a b := by
    intro c; simp only [Matrix.vecMul, dotProduct]
    rw [← (finProdTwoEquiv m).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Fin.sum_univ_two]
    have hsub := polarTransformMatrix_succ_submatrix_finProdTwoEquiv m
    have h0 := congrFun (congrFun hsub (a, 0)) (b, c)
    have h1 := congrFun (congrFun hsub (a, 1)) (b, c)
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply] at h0 h1; rw [h0, h1]; ring
  constructor
  · rw [hgen 0, arikanKernel_zero_zero, arikanKernel_one_zero]; simp [Matrix.vecMul, dotProduct]
  · rw [hgen 1, arikanKernel_zero_one, arikanKernel_one_one]; simp [Matrix.vecMul, dotProduct]

private lemma prod_polarTransform_succ_eq {Y : Type*} (W : ZMod 2 → PMF Y)
    {m : ℕ} (u : Fin (2 ^ (m + 1)) → ZMod 2) (v w : Fin (2 ^ m) → ZMod 2)
    (hv : (fun a ↦ u (finProdTwoEquiv m (a, 0)) + u (finProdTwoEquiv m (a, 1))) = v)
    (hw : (fun a ↦ u (finProdTwoEquiv m (a, 1))) = w) (y : Fin (2 ^ (m + 1)) → Y) :
    (∏ j : Fin (2 ^ (m + 1)), W ((u ᵥ* polarTransformMatrix (m + 1)) j) (y j)) =
      (∏ b : Fin (2 ^ m), W ((v ᵥ* polarTransformMatrix m) b) (y (finProdTwoEquiv m (b, 0)))) *
      (∏ b : Fin (2 ^ m), W ((w ᵥ* polarTransformMatrix m) b) (y (finProdTwoEquiv m (b, 1)))) := by
  rw [← (finProdTwoEquiv m).prod_comp, Fintype.prod_prod_type]
  simp_rw [Fin.prod_univ_two]; rw [Finset.prod_mul_distrib]; congr 1
  · exact Finset.prod_congr rfl fun b _ ↦ by rw [(vecMul_polarTransformMatrix_succ m u b).1, hv]
  · exact Finset.prod_congr rfl fun b _ ↦ by rw [(vecMul_polarTransformMatrix_succ m u b).2, hw]

private lemma pow_two_succ_sub_one_inv (m : ℕ) :
    ((2 : ℝ≥0∞) ^ (2 ^ (m + 1) - 1))⁻¹ =
      (2 : ℝ≥0∞)⁻¹ * (((2 : ℝ≥0∞) ^ (2 ^ m - 1))⁻¹ * ((2 : ℝ≥0∞) ^ (2 ^ m - 1))⁻¹) := by
  have hexp : 2 ^ (m + 1) - 1 = 1 + ((2 ^ m - 1) + (2 ^ m - 1)) := by
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega
  rw [hexp, pow_add, pow_add, pow_one,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ENNReal.mul_inv (Or.inl (pow_ne_zero _ (by norm_num)))
      (Or.inl (ENNReal.pow_ne_top (by norm_num)))]

private lemma polarSplitInput_finProdTwo_lt {m : ℕ} {i : Fin (2 ^ (m + 1))} {k : Fin (2 ^ m)}
    (hik : 2 * k.1 ≤ i.1) (u_prev : Fin i.val → ZMod 2) (u_i : ZMod 2)
    (u_post : Fin (2 ^ (m + 1) - 1 - i.val) → ZMod 2) (v_prev w_prev : Fin k.val → ZMod 2)
    (u₁ u₂ : ZMod 2) (v_post w_post : Fin (2 ^ m - 1 - k.val) → ZMod 2)
    (hv : ∀ a : Fin k.val, v_prev a = u_prev ⟨2 * a.1, by omega⟩ + u_prev ⟨2 * a.1 + 1, by omega⟩)
    (hw : ∀ a : Fin k.val, w_prev a = u_prev ⟨2 * a.1 + 1, by omega⟩)
    {a : Fin (2 ^ m)} (hlt : a.1 < k.1) :
    polarSplitInput i u_prev u_i u_post (finProdTwoEquiv m (a, 0)) +
      polarSplitInput i u_prev u_i u_post (finProdTwoEquiv m (a, 1)) =
      polarSplitInput k v_prev u₁ v_post a ∧
    polarSplitInput i u_prev u_i u_post (finProdTwoEquiv m (a, 1)) =
      polarSplitInput k w_prev u₂ w_post a := by
  have hv0 : (finProdTwoEquiv m (a, 0)).1 = 2 * a.1 := by simp [finProdTwoEquiv_apply]
  have hv1 : (finProdTwoEquiv m (a, 1)).1 = 2 * a.1 + 1 := by simp [finProdTwoEquiv_apply]
  have h0lt : (finProdTwoEquiv m (a, 0)).1 < i.1 := by omega
  have h1lt : (finProdTwoEquiv m (a, 1)).1 < i.1 := by omega
  rw [polarSplitInput_of_lt i _ _ _ h0lt, polarSplitInput_of_lt i _ _ _ h1lt,
    polarSplitInput_of_lt k _ _ _ hlt, polarSplitInput_of_lt k _ _ _ hlt]
  have he0 : u_prev ⟨(finProdTwoEquiv m (a, 0)).1, h0lt⟩ = u_prev ⟨2 * a.1, by omega⟩ := by
    congr 1; ext; exact hv0
  have he1 : u_prev ⟨(finProdTwoEquiv m (a, 1)).1, h1lt⟩ = u_prev ⟨2 * a.1 + 1, by omega⟩ := by
    congr 1; ext; exact hv1
  rw [he0, he1, hv ⟨a.1, hlt⟩, hw ⟨a.1, hlt⟩]; exact ⟨rfl, rfl⟩

private lemma polarSplitInput_finProdTwo_gt {m : ℕ} {i : Fin (2 ^ (m + 1))} {k : Fin (2 ^ m)}
    (u_prev : Fin i.val → ZMod 2) (u_i : ZMod 2)
    (u_post : Fin (2 ^ (m + 1) - 1 - i.val) → ZMod 2) (v_prev w_prev : Fin k.val → ZMod 2)
    (u₁ u₂ : ZMod 2) (v_post w_post : Fin (2 ^ m - 1 - k.val) → ZMod 2)
    {a : Fin (2 ^ m)} (hgt : k.1 < a.1) (h0gt : i.1 < (finProdTwoEquiv m (a, 0)).1)
    (h1gt : i.1 < (finProdTwoEquiv m (a, 1)).1)
    (he0 : u_post ⟨(finProdTwoEquiv m (a, 0)).1 - 1 - i.1, by
        have := (finProdTwoEquiv m (a, 0)).isLt; omega⟩ =
      v_post ⟨a.1 - 1 - k.1, by have := a.isLt; omega⟩ +
      w_post ⟨a.1 - 1 - k.1, by have := a.isLt; omega⟩)
    (he1 : u_post ⟨(finProdTwoEquiv m (a, 1)).1 - 1 - i.1, by
        have := (finProdTwoEquiv m (a, 1)).isLt; omega⟩ =
      w_post ⟨a.1 - 1 - k.1, by have := a.isLt; omega⟩) :
    polarSplitInput i u_prev u_i u_post (finProdTwoEquiv m (a, 0)) +
      polarSplitInput i u_prev u_i u_post (finProdTwoEquiv m (a, 1)) =
      polarSplitInput k v_prev u₁ v_post a ∧
    polarSplitInput i u_prev u_i u_post (finProdTwoEquiv m (a, 1)) =
      polarSplitInput k w_prev u₂ w_post a := by
  rw [polarSplitInput_of_gt i _ _ _ h0gt, polarSplitInput_of_gt i _ _ _ h1gt,
    polarSplitInput_of_gt k _ _ _ hgt, polarSplitInput_of_gt k _ _ _ hgt,
    he0, he1, zmod_two_add_cancel_right]
  exact ⟨rfl, rfl⟩

private lemma sum_prod_mul_eq_mul_sum {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) :
    (∑ x : α, ∑ y : β, f x * g y) = (∑ x : α, f x) * (∑ y : β, g y) := by
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

/-- Recursive output-bijection factorization for even synthetic bit subchannels: when `i.val % 2 =
0`, `polarSubchannel W (m + 1) i` coincides up to an explicit output bijection with
`polarStepMinus (polarSubchannel W m ⟨i.val / 2, _⟩)`. -/
theorem polarSubchannel_succ_even_equiv {Y : Type*} (W : ZMod 2 → PMF Y)
    (m : ℕ) (i : Fin (2 ^ (m + 1))) (hi : i.val % 2 = 0) :
    ∃ e : ((Fin (2 ^ (m + 1)) → Y) × (Fin i.val → ZMod 2)) ≃
        ((Fin (2 ^ m) → Y) × (Fin (i.val / 2) → ZMod 2)) ×
        ((Fin (2 ^ m) → Y) × (Fin (i.val / 2) → ZMod 2)),
      ∀ u z,
        polarSubchannel W (m + 1) i u z =
          polarStepMinus
            (polarSubchannel W m
              ⟨i.val / 2, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← Nat.pow_succ]; exact i.isLt)⟩)
            u (e z) := by
  let k : Fin (2 ^ m) :=
    ⟨i.val / 2, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← Nat.pow_succ]; exact i.isLt)⟩
  have hik : i.val = 2 * k.val := by dsimp [k]; omega
  let ePrev : (Fin i.val → ZMod 2) ≃ (Fin k.val → ZMod 2) × (Fin k.val → ZMod 2) :=
    (castFinFunEquiv hik).trans (splitXorEquiv k.val)
  let e : ((Fin (2 ^ (m + 1)) → Y) × (Fin i.val → ZMod 2)) ≃
      ((Fin (2 ^ m) → Y) × (Fin k.val → ZMod 2)) ×
      ((Fin (2 ^ m) → Y) × (Fin k.val → ZMod 2)) :=
    (Equiv.prodCongr (splitYEquiv m Y) ePrev).trans (Equiv.prodProdProdComm _ _ _ _)
  refine ⟨e, fun u_i ⟨y, u_prev⟩ ↦ ?_⟩
  let r : ℕ := 2 ^ m - 1 - k.val
  have hpost_eq : 2 ^ (m + 1) - 1 - i.val = 2 * r + 1 := by
    have hlt := k.isLt; have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; ring
    dsimp [r]; omega
  let ePost : (Fin (2 ^ (m + 1) - 1 - i.val) → ZMod 2) ≃
      ZMod 2 × ((Fin r → ZMod 2) × (Fin r → ZMod 2)) :=
    (castFinFunEquiv hpost_eq).trans
      ((splitHeadEquiv (2 * r)).trans (Equiv.prodCongr (Equiv.refl (ZMod 2)) (splitXorEquiv r)))
  let v_prev := (ePrev u_prev).1
  let w_prev := (ePrev u_prev).2
  have hassem : ∀ (u₁ : ZMod 2) (v_post w_post : Fin r → ZMod 2),
      let u := polarSplitInput i u_prev u_i (ePost.symm (u₁, (v_post, w_post)))
      (fun a ↦ u (finProdTwoEquiv m (a, 0)) + u (finProdTwoEquiv m (a, 1))) =
        polarSplitInput k v_prev (u_i + u₁) v_post ∧
      (fun a ↦ u (finProdTwoEquiv m (a, 1))) = polarSplitInput k w_prev u₁ w_post := by
    intro u₁ v_post w_post; dsimp only
    suffices hcoord : ∀ a : Fin (2 ^ m),
        polarSplitInput i u_prev u_i (ePost.symm (u₁, (v_post, w_post)))
            (finProdTwoEquiv m (a, 0)) +
          polarSplitInput i u_prev u_i (ePost.symm (u₁, (v_post, w_post)))
            (finProdTwoEquiv m (a, 1)) = polarSplitInput k v_prev (u_i + u₁) v_post a ∧
        polarSplitInput i u_prev u_i (ePost.symm (u₁, (v_post, w_post)))
            (finProdTwoEquiv m (a, 1)) = polarSplitInput k w_prev u₁ w_post a from
      ⟨funext fun a ↦ (hcoord a).1, funext fun a ↦ (hcoord a).2⟩
    intro a
    have hv0 : (finProdTwoEquiv m (a, 0)).1 = 2 * a.1 := by simp [finProdTwoEquiv_apply]
    have hv1 : (finProdTwoEquiv m (a, 1)).1 = 2 * a.1 + 1 := by simp [finProdTwoEquiv_apply]
    rcases lt_trichotomy a.1 k.1 with hlt | heq | hgt
    · exact polarSplitInput_finProdTwo_lt (by omega) u_prev u_i _ v_prev w_prev (u_i + u₁) u₁
        v_post w_post (fun _ ↦ rfl) (fun _ ↦ rfl) hlt
    · have hak : a = k := Fin.ext heq; subst hak
      have h0eq : finProdTwoEquiv m (k, 0) = i := Fin.ext (by omega)
      have h1gt : i.1 < (finProdTwoEquiv m (k, 1)).1 := by omega
      rw [h0eq, polarSplitInput_self, polarSplitInput_of_gt i _ _ _ h1gt,
        polarSplitInput_self, polarSplitInput_self]
      have hu1 : ePost.symm (u₁, (v_post, w_post))
          ⟨(finProdTwoEquiv m (k, 1)).1 - 1 - i.1, by omega⟩ = u₁ := by
        change (splitHeadEquiv (2 * r)).symm (u₁, (splitXorEquiv r).symm (v_post, w_post))
          ⟨(finProdTwoEquiv m (k, 1)).1 - 1 - i.1, by omega⟩ = u₁
        exact splitHeadEquiv_symm_zero _ _ _ (by dsimp; omega)
      rw [hu1]; exact ⟨rfl, rfl⟩
    · have ha_lt := a.isLt
      refine polarSplitInput_finProdTwo_gt u_prev u_i _ v_prev w_prev (u_i + u₁) u₁
        v_post w_post hgt (by omega) (by omega) ?_ ?_
      · change (splitHeadEquiv (2 * r)).symm (u₁, (splitXorEquiv r).symm (v_post, w_post))
          ⟨(finProdTwoEquiv m (a, 0)).1 - 1 - i.1, by omega⟩ = _
        rw [splitHeadEquiv_symm_pos _ _ _ (by dsimp; omega),
          splitXorEquiv_symm_even v_post w_post _ (by dsimp; omega),
          show (⟨((finProdTwoEquiv m (a, 0)).1 - 1 - i.1 - 1) / 2, by omega⟩ : Fin r) =
            ⟨a.1 - 1 - k.1, by omega⟩ by ext; dsimp; omega]
      · change (splitHeadEquiv (2 * r)).symm (u₁, (splitXorEquiv r).symm (v_post, w_post))
          ⟨(finProdTwoEquiv m (a, 1)).1 - 1 - i.1, by omega⟩ = _
        rw [splitHeadEquiv_symm_pos _ _ _ (by dsimp; omega),
          splitXorEquiv_symm_odd v_post w_post _ (by dsimp; omega),
          show (⟨((finProdTwoEquiv m (a, 1)).1 - 1 - i.1 - 1) / 2, by omega⟩ : Fin r) =
            ⟨a.1 - 1 - k.1, by omega⟩ by ext; dsimp; omega]
  rw [polarSubchannel_apply, ← ePost.symm.sum_comp, Fintype.sum_prod_type]
  have hsum_step : ∀ u₁ : ZMod 2,
      ∑ p : (Fin r → ZMod 2) × (Fin r → ZMod 2), ∏ j : Fin (2 ^ (m + 1)),
        W ((polarSplitInput i u_prev u_i (ePost.symm (u₁, p)) ᵥ*
            polarTransformMatrix (m + 1)) j) (y j) =
        (∑ v_post : Fin r → ZMod 2, ∏ b : Fin (2 ^ m),
          W ((polarSplitInput k v_prev (u_i + u₁) v_post ᵥ* polarTransformMatrix m) b)
            (y (finProdTwoEquiv m (b, 0)))) *
        (∑ w_post : Fin r → ZMod 2, ∏ b : Fin (2 ^ m),
          W ((polarSplitInput k w_prev u₁ w_post ᵥ* polarTransformMatrix m) b)
            (y (finProdTwoEquiv m (b, 1)))) := by
    intro u₁; rw [Fintype.sum_prod_type]
    have hsplit : ∀ v_post w_post : Fin r → ZMod 2, (∏ j : Fin (2 ^ (m + 1)),
        W ((polarSplitInput i u_prev u_i (ePost.symm (u₁, (v_post, w_post))) ᵥ*
            polarTransformMatrix (m + 1)) j) (y j)) = _ := fun v_post w_post ↦
      prod_polarTransform_succ_eq W _ _ _ (hassem u₁ v_post w_post).1 (hassem u₁ v_post w_post).2 y
    simp_rw [hsplit]; exact sum_prod_mul_eq_mul_sum _ _
  simp_rw [hsum_step]; rw [sum_zmod_two_ennreal, add_zero, pow_two_succ_sub_one_inv]
  change (2 : ℝ≥0∞)⁻¹ * (((2 : ℝ≥0∞) ^ (2 ^ m - 1))⁻¹ * ((2 : ℝ≥0∞) ^ (2 ^ m - 1))⁻¹) * _ =
    polarStepMinus (polarSubchannel W m k) u_i
      (((fun b ↦ y (finProdTwoEquiv m (b, 0))), v_prev),
       ((fun b ↦ y (finProdTwoEquiv m (b, 1))), w_prev))
  rw [polarStepMinus_apply, polarSubchannel_apply, polarSubchannel_apply,
    polarSubchannel_apply, polarSubchannel_apply]; ring

/-- Recursive output-bijection factorization for odd synthetic bit subchannels: when `i.val % 2 =
1`, `polarSubchannel W (m + 1) i` coincides up to an explicit output bijection with
`polarStepPlus (polarSubchannel W m ⟨i.val / 2, _⟩)`. -/
theorem polarSubchannel_succ_odd_equiv {Y : Type*} (W : ZMod 2 → PMF Y)
    (m : ℕ) (i : Fin (2 ^ (m + 1))) (hi : i.val % 2 = 1) :
    ∃ e : ((Fin (2 ^ (m + 1)) → Y) × (Fin i.val → ZMod 2)) ≃
        (((Fin (2 ^ m) → Y) × (Fin (i.val / 2) → ZMod 2)) ×
         ((Fin (2 ^ m) → Y) × (Fin (i.val / 2) → ZMod 2))) × ZMod 2,
      ∀ u z,
        polarSubchannel W (m + 1) i u z =
          polarStepPlus (polarSubchannel W m ⟨i.val / 2,
            Nat.div_lt_of_lt_mul (by rw [mul_comm, ← Nat.pow_succ]; exact i.isLt)⟩) u (e z) := by
  let k : Fin (2 ^ m) :=
    ⟨i.val / 2, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← Nat.pow_succ]; exact i.isLt)⟩
  have hik : i.val = 2 * k.val + 1 := by dsimp [k]; omega
  let ePrev : (Fin i.val → ZMod 2) ≃ ((Fin k.val → ZMod 2) × (Fin k.val → ZMod 2)) × ZMod 2 :=
    (castFinFunEquiv hik).trans
      ((splitLastEquiv (2 * k.val)).trans (Equiv.prodCongr (splitXorEquiv k.val) (Equiv.refl _)))
  let e : ((Fin (2 ^ (m + 1)) → Y) × (Fin i.val → ZMod 2)) ≃
      (((Fin (2 ^ m) → Y) × (Fin k.val → ZMod 2)) ×
       ((Fin (2 ^ m) → Y) × (Fin k.val → ZMod 2))) × ZMod 2 :=
    (Equiv.prodCongr (splitYEquiv m Y) ePrev).trans ((Equiv.prodAssoc _ _ _).symm.trans
      (Equiv.prodCongr (Equiv.prodProdProdComm _ _ _ _) (Equiv.refl (ZMod 2))))
  refine ⟨e, fun u_i ⟨y, u_prev⟩ ↦ ?_⟩
  let r : ℕ := 2 ^ m - 1 - k.val
  have hpost_eq : 2 ^ (m + 1) - 1 - i.val = 2 * r := by
    have hlt := k.isLt; have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; ring
    dsimp [r]; omega
  let ePost : (Fin (2 ^ (m + 1) - 1 - i.val) → ZMod 2) ≃ (Fin r → ZMod 2) × (Fin r → ZMod 2) :=
    (castFinFunEquiv hpost_eq).trans (splitXorEquiv r)
  let v_prev := (ePrev u_prev).1.1
  let w_prev := (ePrev u_prev).1.2
  let u₀ := (ePrev u_prev).2
  have hassem : ∀ v_post w_post : Fin r → ZMod 2,
      let u := polarSplitInput i u_prev u_i (ePost.symm (v_post, w_post))
      (fun a ↦ u (finProdTwoEquiv m (a, 0)) + u (finProdTwoEquiv m (a, 1))) =
        polarSplitInput k v_prev (u₀ + u_i) v_post ∧
      (fun a ↦ u (finProdTwoEquiv m (a, 1))) = polarSplitInput k w_prev u_i w_post := by
    intro v_post w_post; dsimp only
    suffices hcoord : ∀ a : Fin (2 ^ m),
        polarSplitInput i u_prev u_i (ePost.symm (v_post, w_post)) (finProdTwoEquiv m (a, 0)) +
          polarSplitInput i u_prev u_i (ePost.symm (v_post, w_post)) (finProdTwoEquiv m (a, 1)) =
          polarSplitInput k v_prev (u₀ + u_i) v_post a ∧
        polarSplitInput i u_prev u_i (ePost.symm (v_post, w_post)) (finProdTwoEquiv m (a, 1)) =
          polarSplitInput k w_prev u_i w_post a from
      ⟨funext fun a ↦ (hcoord a).1, funext fun a ↦ (hcoord a).2⟩
    intro a
    have hv0 : (finProdTwoEquiv m (a, 0)).1 = 2 * a.1 := by simp [finProdTwoEquiv_apply]
    have hv1 : (finProdTwoEquiv m (a, 1)).1 = 2 * a.1 + 1 := by simp [finProdTwoEquiv_apply]
    rcases lt_trichotomy a.1 k.1 with hlt | heq | hgt
    · exact polarSplitInput_finProdTwo_lt (by omega) u_prev u_i _ v_prev w_prev (u₀ + u_i) u_i
        v_post w_post (fun _ ↦ rfl) (fun _ ↦ rfl) hlt
    · have hak : a = k := Fin.ext heq; subst hak
      have h0lt : (finProdTwoEquiv m (k, 0)).1 < i.1 := by omega
      have h1eq : finProdTwoEquiv m (k, 1) = i := Fin.ext (by omega)
      rw [polarSplitInput_of_lt i _ _ _ h0lt, h1eq, polarSplitInput_self,
        polarSplitInput_self, polarSplitInput_self]
      have hu0 : u_prev ⟨(finProdTwoEquiv m (k, 0)).1, h0lt⟩ = u₀ := by
        change u_prev ⟨(finProdTwoEquiv m (k, 0)).1, h0lt⟩ = u_prev ⟨2 * k.1, by omega⟩
        congr 1; ext; exact hv0
      rw [hu0]; exact ⟨rfl, rfl⟩
    · have ha_lt := a.isLt
      refine polarSplitInput_finProdTwo_gt u_prev u_i _ v_prev w_prev (u₀ + u_i) u_i
        v_post w_post hgt (by omega) (by omega) ?_ ?_
      · change (splitXorEquiv r).symm (v_post, w_post)
          ⟨(finProdTwoEquiv m (a, 0)).1 - 1 - i.1, by omega⟩ = _
        rw [splitXorEquiv_symm_even v_post w_post _ (by dsimp; omega),
          show (⟨((finProdTwoEquiv m (a, 0)).1 - 1 - i.1) / 2, by omega⟩ : Fin r) =
            ⟨a.1 - 1 - k.1, by omega⟩ by ext; dsimp; omega]
      · change (splitXorEquiv r).symm (v_post, w_post)
          ⟨(finProdTwoEquiv m (a, 1)).1 - 1 - i.1, by omega⟩ = _
        rw [splitXorEquiv_symm_odd v_post w_post _ (by dsimp; omega),
          show (⟨((finProdTwoEquiv m (a, 1)).1 - 1 - i.1) / 2, by omega⟩ : Fin r) =
            ⟨a.1 - 1 - k.1, by omega⟩ by ext; dsimp; omega]
  rw [polarSubchannel_apply, ← ePost.symm.sum_comp, Fintype.sum_prod_type]
  have hsplit : ∀ v_post w_post : Fin r → ZMod 2, (∏ j : Fin (2 ^ (m + 1)),
      W ((polarSplitInput i u_prev u_i (ePost.symm (v_post, w_post)) ᵥ*
          polarTransformMatrix (m + 1)) j) (y j)) = _ := fun v_post w_post ↦
    prod_polarTransform_succ_eq W _ _ _ (hassem v_post w_post).1 (hassem v_post w_post).2 y
  simp_rw [hsplit]; rw [sum_prod_mul_eq_mul_sum, pow_two_succ_sub_one_inv]
  change (2 : ℝ≥0∞)⁻¹ * (((2 : ℝ≥0∞) ^ (2 ^ m - 1))⁻¹ * ((2 : ℝ≥0∞) ^ (2 ^ m - 1))⁻¹) * _ =
    polarStepPlus (polarSubchannel W m k) u_i
      ((((fun b ↦ y (finProdTwoEquiv m (b, 0))), v_prev),
        ((fun b ↦ y (finProdTwoEquiv m (b, 1))), w_prev)), u₀)
  rw [polarStepPlus_apply, polarSubchannel_apply, polarSubchannel_apply]; ring

private lemma binaryChannelBhattacharyya_of_output_equiv {Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    {W₁ : ZMod 2 → PMF Y₁} {W₂ : ZMod 2 → PMF Y₂}
    (e : Y₁ ≃ Y₂) (he : ∀ u z, W₁ u z = W₂ u (e z)) :
    binaryChannelBhattacharyya W₁ = binaryChannelBhattacharyya W₂ := by
  rw [binaryChannelBhattacharyya_eq_sum, binaryChannelBhattacharyya_eq_sum]
  simp_rw [he]; exact e.sum_comp (fun y ↦ Real.sqrt ((W₂ 0 y).toReal * (W₂ 1 y).toReal))

private lemma isErasureLikeChannel_of_output_equiv {Y₁ Y₂ : Type*}
    {W₁ : ZMod 2 → PMF Y₁} {W₂ : ZMod 2 → PMF Y₂}
    (e : Y₁ ≃ Y₂) (he : ∀ u z, W₁ u z = W₂ u (e z)) (hW₂ : IsErasureLikeChannel W₂) :
    IsErasureLikeChannel W₁ := fun z ↦ by rw [he 0 z, he 1 z]; exact hW₂ (e z)

private lemma polarSubchannel_zero_equiv {Y : Type*} (W : ZMod 2 → PMF Y) (i : Fin (2 ^ 0)) :
    ∃ e : ((Fin (2 ^ 0) → Y) × (Fin i.val → ZMod 2)) ≃ Y,
      ∀ u z, polarSubchannel W 0 i u z = W u (e z) := by
  have hi0 : i.val = 0 := by have := i.isLt; omega
  let e : ((Fin (2 ^ 0) → Y) × (Fin i.val → ZMod 2)) ≃ Y :=
    { toFun := fun z ↦ z.1 i
      invFun := fun y ↦ (fun _ ↦ y, fun k ↦ by exfalso; have := k.isLt; omega)
      left_inv := fun ⟨f, g⟩ ↦ by
        refine Prod.ext (funext fun j ↦ ?_) (funext fun k ↦ by exfalso; have := k.isLt; omega)
        rw [show j = i from Fin.ext (by have := j.isLt; omega)]
      right_inv := fun _ ↦ rfl }
  refine ⟨e, fun u ⟨y, u_prev⟩ ↦ ?_⟩
  rw [polarSubchannel_apply]
  have hsub : 2 ^ 0 - 1 - i.val = 0 := by omega
  let emptyPost : Fin (2 ^ 0 - 1 - i.val) → ZMod 2 := fun k ↦ by exfalso; have := k.isLt; omega
  have hsum :
      (∑ u_post : Fin (2 ^ 0 - 1 - i.val) → ZMod 2, ∏ j : Fin (2 ^ 0),
        W ((polarSplitInput i u_prev u u_post ᵥ* polarTransformMatrix 0) j) (y j)) =
      ∏ j : Fin (2 ^ 0),
        W ((polarSplitInput i u_prev u emptyPost ᵥ* polarTransformMatrix 0) j) (y j) := by
    rw [Finset.sum_eq_single emptyPost]
    · intro u_post _ hne; exact (hne (funext fun k ↦ by exfalso; have := k.isLt; omega)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum, polarTransformMatrix_zero, Matrix.vecMul_one,
    show ((2 : ℝ≥0∞) ^ (2 ^ 0 - 1))⁻¹ = 1 by norm_num, one_mul]
  have hprod : (∏ j : Fin (2 ^ 0), W (polarSplitInput i u_prev u emptyPost j) (y j)) =
      W (polarSplitInput i u_prev u emptyPost i) (y i) := by
    rw [Finset.prod_eq_single i]
    · intro j _ hji; exact (hji (Fin.ext (by have := j.isLt; omega))).elim
    · intro h; exact (h (Finset.mem_univ i)).elim
  rw [hprod, polarSplitInput_self]; rfl

/-- At depth $m = 0$, the unique synthetic bit subchannel has the same Bhattacharyya parameter as
the underlying channel `W`. -/
theorem polarSubchannelBhattacharyya_zero {Y : Type*} [Fintype Y]
    (W : ZMod 2 → PMF Y) (i : Fin (2 ^ 0)) :
    polarSubchannelBhattacharyya W 0 i = binaryChannelBhattacharyya W := by
  obtain ⟨e, he⟩ := polarSubchannel_zero_equiv W i
  rw [polarSubchannelBhattacharyya_def]; exact binaryChannelBhattacharyya_of_output_equiv e he

/-- Universal exact squaring recursion for odd synthetic bit subchannels at arbitrary depth
$m + 1$: if `i.val % 2 = 1`, then $Z(W_{m+1}^{(i)}) = Z(W_m^{(\lfloor i/2 \rfloor)})^2$. -/
theorem polarSubchannelBhattacharyya_succ_odd {Y : Type*} [Fintype Y]
    (W : ZMod 2 → PMF Y) (m : ℕ) (i : Fin (2 ^ (m + 1))) (hi : i.val % 2 = 1) :
    polarSubchannelBhattacharyya W (m + 1) i =
      (polarSubchannelBhattacharyya W m ⟨i.val / 2,
        Nat.div_lt_of_lt_mul (by rw [mul_comm, ← Nat.pow_succ]; exact i.isLt)⟩) ^ 2 := by
  obtain ⟨e, he⟩ := polarSubchannel_succ_odd_equiv W m i hi
  rw [polarSubchannelBhattacharyya_def, binaryChannelBhattacharyya_of_output_equiv e he,
    binaryChannelBhattacharyya_polarStepPlus, ← polarSubchannelBhattacharyya_def]

/-! ### 3. BEC Bhattacharyya polynomials and general-$m$ exact recursion -/

/-- One-step Arıkan polarization transform on the minus (`0`) branch for BEC Bhattacharyya
parameters: $z \mapsto 2z - z^2$. -/
def becPolarMinus (z : ℝ) : ℝ := 2 * z - z ^ 2
/-- Definitional expansion of `becPolarMinus`. -/
@[simp, grind =] theorem becPolarMinus_def (z : ℝ) : becPolarMinus z = 2 * z - z ^ 2 := by rfl

/-- One-step Arıkan polarization transform on the plus (`1`) branch for BEC Bhattacharyya
parameters: $z \mapsto z^2$. -/
def becPolarPlus (z : ℝ) : ℝ := z ^ 2
/-- Definitional expansion of `becPolarPlus`. -/
@[simp, grind =] theorem becPolarPlus_def (z : ℝ) : becPolarPlus z = z ^ 2 := by rfl

/-- Recursive Bhattacharyya polynomial $\mathcal{Z}_{m, i}(p)$ of the $i$-th synthetic bit
subchannel of a binary erasure channel at polarization depth $m$, applying `becPolarMinus` when the
current least-significant bit is `0` and `becPolarPlus` when it is `1`. -/
def becSubchannelZ : (m : ℕ) → Fin (2 ^ m) → ℝ → ℝ
  | 0, _, z => z
  | m + 1, i, z =>
    let z_prev := becSubchannelZ m
      ⟨i.val / 2, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← Nat.pow_succ]; exact i.isLt)⟩ z
    if i.val % 2 = 0 then becPolarMinus z_prev else becPolarPlus z_prev

/-- Base-case evaluation `becSubchannelZ 0 i z = z`. -/
@[simp, grind =] theorem becSubchannelZ_zero (i : Fin (2 ^ 0)) (z : ℝ) :
    becSubchannelZ 0 i z = z := by rfl

/-- Recursive evaluation of `becSubchannelZ (m + 1) i z`. -/
@[simp, grind =]
theorem becSubchannelZ_succ (m : ℕ) (i : Fin (2 ^ (m + 1))) (z : ℝ) :
    becSubchannelZ (m + 1) i z =
      if i.val % 2 = 0 then
        becPolarMinus (becSubchannelZ m ⟨i.val / 2,
          Nat.div_lt_of_lt_mul (by rw [mul_comm, ← Nat.pow_succ]; exact i.isLt)⟩ z)
      else
        becPolarPlus (becSubchannelZ m ⟨i.val / 2,
          Nat.div_lt_of_lt_mul (by rw [mul_comm, ← Nat.pow_succ]; exact i.isLt)⟩ z) := by rfl

/-- Every recursive BEC subchannel Bhattacharyya polynomial `z ↦ becSubchannelZ m i z` is
continuous on `ℝ`. -/
theorem continuous_becSubchannelZ (m : ℕ) (i : Fin (2 ^ m)) : Continuous (becSubchannelZ m i) := by
  induction m with
  | zero => exact continuous_id
  | succ m ih =>
    let i_prev : Fin (2 ^ m) := ⟨i.val / 2,
      Nat.div_lt_of_lt_mul (by rw [mul_comm, ← Nat.pow_succ]; exact i.isLt)⟩
    have hprev := ih i_prev
    have hfun : becSubchannelZ (m + 1) i = fun z ↦
        if i.val % 2 = 0 then becPolarMinus (becSubchannelZ m i_prev z)
        else becPolarPlus (becSubchannelZ m i_prev z) := funext (becSubchannelZ_succ m i)
    rw [hfun]
    by_cases hmod : i.val % 2 = 0
    · simp only [hmod, ↓reduceIte, becPolarMinus_def]
      exact (continuous_const.mul hprev).sub (hprev.pow 2)
    · simp only [hmod, ↓reduceIte, becPolarPlus_def]; exact hprev.pow 2

/-- For $z \in [0, 1]$, `becSubchannelZ m i z ∈ [0, 1]`. -/
theorem becSubchannelZ_mem_Icc (m : ℕ) (i : Fin (2 ^ m)) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ becSubchannelZ m i z ∧ becSubchannelZ m i z ≤ 1 := by
  induction m with
  | zero => exact ⟨hz0, hz1⟩
  | succ m ih =>
    rw [becSubchannelZ_succ]
    let i_prev : Fin (2 ^ m) := ⟨i.val / 2,
      Nat.div_lt_of_lt_mul (by rw [mul_comm, ← Nat.pow_succ]; exact i.isLt)⟩
    obtain ⟨h0, h1⟩ := ih i_prev
    split_ifs
    · simp only [becPolarMinus_def]
      have hsq : 0 ≤ (1 - becSubchannelZ m i_prev z) ^ 2 := sq_nonneg _
      exact ⟨by nlinarith, by nlinarith⟩
    · simp only [becPolarPlus_def]; exact ⟨sq_nonneg _, by nlinarith⟩

/-- Every BEC subchannel Bhattacharyya polynomial `becSubchannelZ m i` is strictly increasing on
`[0, 1]`. -/
theorem strictMonoOn_becSubchannelZ (m : ℕ) (i : Fin (2 ^ m)) :
    StrictMonoOn (becSubchannelZ m i) (Set.Icc 0 1) := by
  induction m with
  | zero => exact strictMonoOn_id
  | succ m ih =>
    intro z₁ hz₁ z₂ hz₂ hlt
    rw [becSubchannelZ_succ, becSubchannelZ_succ]
    let i_prev : Fin (2 ^ m) := ⟨i.val / 2,
      Nat.div_lt_of_lt_mul (by rw [mul_comm, ← Nat.pow_succ]; exact i.isLt)⟩
    have hprev_lt := ih i_prev hz₁ hz₂ hlt
    obtain ⟨hb₁0, hb₁1⟩ := becSubchannelZ_mem_Icc m i_prev hz₁.1 hz₁.2
    obtain ⟨hb₂0, hb₂1⟩ := becSubchannelZ_mem_Icc m i_prev hz₂.1 hz₂.2
    split_ifs
    · simp only [becPolarMinus_def]
      have hdiff : (2 * becSubchannelZ m i_prev z₂ - becSubchannelZ m i_prev z₂ ^ 2) -
          (2 * becSubchannelZ m i_prev z₁ - becSubchannelZ m i_prev z₁ ^ 2) =
          (becSubchannelZ m i_prev z₂ - becSubchannelZ m i_prev z₁) *
            (2 - becSubchannelZ m i_prev z₁ - becSubchannelZ m i_prev z₂) := by ring
      nlinarith
    · simp only [becPolarPlus_def]; nlinarith

/-- Every synthetic bit subchannel $W_m^{(i)}$ of an erasure-like channel `W` is erasure-like. -/
theorem IsErasureLikeChannel.polarSubchannel {Y : Type*} {W : ZMod 2 → PMF Y}
    (hW : IsErasureLikeChannel W) :
    ∀ (m : ℕ) (i : Fin (2 ^ m)), IsErasureLikeChannel (polarSubchannel W m i)
  | 0, i => by
    obtain ⟨e, he⟩ := polarSubchannel_zero_equiv W i
    exact isErasureLikeChannel_of_output_equiv e he hW
  | m + 1, i => by
    let k : Fin (2 ^ m) := ⟨i.val / 2,
      Nat.div_lt_of_lt_mul (by rw [mul_comm, ← Nat.pow_succ]; exact i.isLt)⟩
    have hih := hW.polarSubchannel m k
    by_cases hmod : i.val % 2 = 0
    · obtain ⟨e, he⟩ := polarSubchannel_succ_even_equiv W m i hmod
      exact isErasureLikeChannel_of_output_equiv e he hih.polarStepMinus
    · obtain ⟨e, he⟩ := polarSubchannel_succ_odd_equiv W m i (by omega)
      exact isErasureLikeChannel_of_output_equiv e he hih.polarStepPlus

/-- General-$m$ exact Bhattacharyya identity for erasure-like channels: for every depth `m` and
index `i`, $Z(W_m^{(i)}) = \mathcal{Z}_{m, i}(Z(W))$. -/
theorem polarSubchannelBhattacharyya_eq_becSubchannelZ_of_isErasureLike {Y : Type*} [Fintype Y]
    {W : ZMod 2 → PMF Y} (hW : IsErasureLikeChannel W) :
    ∀ (m : ℕ) (i : Fin (2 ^ m)),
      polarSubchannelBhattacharyya W m i = becSubchannelZ m i (binaryChannelBhattacharyya W)
  | 0, i => by rw [polarSubchannelBhattacharyya_zero, becSubchannelZ_zero]
  | m + 1, i => by
    let k : Fin (2 ^ m) := ⟨i.val / 2,
      Nat.div_lt_of_lt_mul (by rw [mul_comm, ← Nat.pow_succ]; exact i.isLt)⟩
    have hih := polarSubchannelBhattacharyya_eq_becSubchannelZ_of_isErasureLike hW m k
    rw [becSubchannelZ_succ]
    by_cases hmod : i.val % 2 = 0
    · simp only [hmod, ↓reduceIte, becPolarMinus_def]
      obtain ⟨e, he⟩ := polarSubchannel_succ_even_equiv W m i hmod
      rw [polarSubchannelBhattacharyya_def, binaryChannelBhattacharyya_of_output_equiv e he,
        binaryChannelBhattacharyya_polarStepMinus_of_isErasureLike (hW.polarSubchannel m k),
        ← polarSubchannelBhattacharyya_def, hih]
    · simp only [hmod, ↓reduceIte, becPolarPlus_def]
      rw [polarSubchannelBhattacharyya_succ_odd W m i (by omega), hih]

/-- General-$m$ exact Bhattacharyya parameter of the $i$-th Arıkan synthetic bit subchannel of the
canonical binary erasure channel $\mathrm{BEC}(p)$:
$Z(\mathrm{BEC}(p)_m^{(i)}) = \mathcal{Z}_{m, i}(p)$. -/
theorem polarSubchannelBhattacharyya_binaryErasurePMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (m : ℕ) (i : Fin (2 ^ m)) :
    polarSubchannelBhattacharyya (binaryErasurePMF p hp0 hp1) m i = becSubchannelZ m i p := by
  rw [polarSubchannelBhattacharyya_eq_becSubchannelZ_of_isErasureLike
      (IsErasureLikeChannel.binaryErasurePMF p hp0 hp1) m i,
    binaryChannelBhattacharyya_binaryErasurePMF]

end Papers.arxiv_2301_07566
