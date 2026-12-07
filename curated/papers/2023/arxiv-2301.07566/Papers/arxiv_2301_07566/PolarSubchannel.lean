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

public import PaperLib.InformationTheory.ChannelCoding.Basic
public import PaperLib.InformationTheory.Coding.PolarCode.Transform
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.Entropy.Shannon
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Polar Code Synthetic Bit Subchannels and Stochastic Channel Degradation

This module defines stochastic channel degradation, binary erasure channels, Arıkan's synthetic bit
subchannels $W_m^{(i)}$, and Korada's degradation preservation lemma (Section II-C and Section IV
Lemma 1 of Grigorii Trofimiuk, Evgeny Belyaev, and Peter Trifonov, *Distributed Video Coding Based
on Polar Codes*, `arXiv:2301.07566v1`).

The definitions and proofs are built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`α → PMF Y`, `InformationTheory.bhattacharyyaCoeff`, `PMF.pi`, `PMF.uniformFintype`, and
`InformationTheory.polarTransformMatrix`) inside `namespace Papers.arxiv_2301_07566` under
standard Lean axioms.

## Main declarations

* **Stochastic channel degradation and Bhattacharyya data-processing**:
  `IsChannelDegraded`, `isChannelDegraded_def`, `isChannelDegraded_iff`, `IsChannelDegraded.refl`,
  `IsChannelDegraded.trans`, `bhattacharyyaCoeff_ge_of_isChannelDegraded`,
  `pmfPi_isChannelDegraded`, `binaryChannelBhattacharyya`, `binaryChannelBhattacharyya_def`,
  `binaryChannelBhattacharyya_eq_sum`, `binaryChannelBhattacharyya_nonneg`,
  `binaryChannelBhattacharyya_le_one`, `binaryErasurePMF`, `binaryErasurePMF_apply_none`,
  `binaryErasurePMF_apply_some`, `binaryChannelBhattacharyya_binaryErasurePMF`,
  `isChannelDegraded_binaryErasurePMF_iff`.
* **Arıkan synthetic bit subchannels and Korada's degradation lemma**:
  `polarSplitInput`, `polarSplitInput_def`, `polarSplitInput_self`, `polarSplitInput_of_lt`,
  `polarSplitInput_of_gt`, `polarSubchannel`, `polarSubchannel_def`, `polarSubchannel_apply`,
  `toReal_polarSubchannel_apply`, `polarSubchannelBhattacharyya`,
  `polarSubchannelBhattacharyya_def`, `polarSubchannelBhattacharyya_nonneg`,
  `polarSubchannelBhattacharyya_le_one`, `polarSubchannel_degraded_of_degraded`,
  `polarSubchannelBhattacharyya_ge_of_degraded`.

## Source correspondence

* `background.tex` (Section II-C,
  lines 88–105): `polarSplitInput`, `polarSubchannel`, `polarSubchannelBhattacharyya`.
* `polardvc.tex` (Section IV, line 70 and Lemma 1 `\label{lBD}`,
  lines 72–75): `IsChannelDegraded`, `bhattacharyyaCoeff_ge_of_isChannelDegraded`,
  `binaryErasurePMF`, `isChannelDegraded_binaryErasurePMF_iff`,
  `polarSubchannel_degraded_of_degraded`, `polarSubchannelBhattacharyya_ge_of_degraded`.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_07566

open Finset Matrix InformationTheory
open scoped BigOperators ENNReal NNReal Matrix

/-! ### 1. Stochastic channel degradation and Bhattacharyya data-processing -/

/-- A discrete channel `W : α → PMF Y` is stochastically degraded with respect to `W' : α → PMF Y'`
($W \preceq W'$) if there exists a transition kernel `Q : Y' → PMF Y` such that
`W x = (W' x).bind Q` for every input symbol `x : α`. -/
def IsChannelDegraded {α Y Y' : Type*} (W : α → PMF Y) (W' : α → PMF Y') : Prop :=
  ∃ Q : Y' → PMF Y, ∀ x : α, W x = (W' x).bind Q

/-- Definitional expansion of `IsChannelDegraded`. -/
theorem isChannelDegraded_def {α Y Y' : Type*} (W : α → PMF Y) (W' : α → PMF Y') :
    IsChannelDegraded W W' = (∃ Q : Y' → PMF Y, ∀ x : α, W x = (W' x).bind Q) := by
  rfl

/-- Equivalence characterization of `IsChannelDegraded`. -/
@[simp, grind =]
theorem isChannelDegraded_iff {α Y Y' : Type*} {W : α → PMF Y} {W' : α → PMF Y'} :
    IsChannelDegraded W W' ↔ ∃ Q : Y' → PMF Y, ∀ x : α, W x = (W' x).bind Q := by
  exact Iff.rfl

/-- Stochastic channel degradation is reflexive (`W ⪯ W`). -/
theorem IsChannelDegraded.refl {α Y : Type*} (W : α → PMF Y) :
    IsChannelDegraded W W :=
  ⟨PMF.pure, fun x ↦ (PMF.bind_pure (W x)).symm⟩

/-- Stochastic channel degradation is transitive (`W₁ ⪯ W₂ → W₂ ⪯ W₃ → W₁ ⪯ W₃`). -/
theorem IsChannelDegraded.trans {α Y₁ Y₂ Y₃ : Type*} {W₁ : α → PMF Y₁}
    {W₂ : α → PMF Y₂} {W₃ : α → PMF Y₃}
    (h₁₂ : IsChannelDegraded W₁ W₂) (h₂₃ : IsChannelDegraded W₂ W₃) :
    IsChannelDegraded W₁ W₃ := by
  rcases h₁₂ with ⟨Q₁, hQ₁⟩; rcases h₂₃ with ⟨Q₂, hQ₂⟩
  exact ⟨fun y₃ ↦ (Q₂ y₃).bind Q₁, fun x ↦ by rw [hQ₁ x, hQ₂ x, PMF.bind_bind]⟩

private lemma toReal_bind_apply {Y Y' : Type*} [Fintype Y'] (p : PMF Y') (Q : Y' → PMF Y)
    (y : Y) :
    (p.bind Q y).toReal = ∑ y' : Y', (p y').toReal * (Q y' y).toReal := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun y' _ ↦ ENNReal.mul_ne_top (p.apply_ne_top y') ((Q y').apply_ne_top y)]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

/-- Data-processing inequality for the Bhattacharyya coefficient under stochastic channel
degradation: if `W ⪯ W'`, then `bhattacharyyaCoeff W' x x' ≤ bhattacharyyaCoeff W x x'`. -/
theorem bhattacharyyaCoeff_ge_of_isChannelDegraded {α Y Y' : Type*} [Fintype Y] [Fintype Y']
    {W : α → PMF Y} {W' : α → PMF Y'}
    (hdeg : IsChannelDegraded W W') (x x' : α) :
    bhattacharyyaCoeff W' x x' ≤ bhattacharyyaCoeff W x x' := by
  rcases hdeg with ⟨Q, hQ⟩
  have hpoint : ∀ y : Y,
      ∑ y' : Y', Real.sqrt ((W' x y').toReal * (W' x' y').toReal) * (Q y' y).toReal ≤
        Real.sqrt ((W x y).toReal * (W x' y).toReal) := by
    intro y
    let f : Y' → ℝ := fun y' ↦ Real.sqrt ((W' x y').toReal * (Q y' y).toReal)
    let g : Y' → ℝ := fun y' ↦ Real.sqrt ((W' x' y').toReal * (Q y' y).toReal)
    have hfg : ∀ y' : Y',
        Real.sqrt ((W' x y').toReal * (W' x' y').toReal) * (Q y' y).toReal = f y' * g y' := by
      intro y'; dsimp [f, g]
      rw [← Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      have hmul : (W' x y').toReal * (Q y' y).toReal * ((W' x' y').toReal * (Q y' y).toReal) =
          ((W' x y').toReal * (W' x' y').toReal) * (Q y' y).toReal ^ 2 := by ring
      rw [hmul, Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
        Real.sqrt_sq ENNReal.toReal_nonneg]
    simp_rw [hfg]; refine Real.le_sqrt_of_sq_le ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) f g
    have hf2 : ∑ y' : Y', f y' ^ 2 = (W x y).toReal := by
      rw [hQ x, toReal_bind_apply]
      exact Finset.sum_congr rfl fun _ _ ↦
        Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have hg2 : ∑ y' : Y', g y' ^ 2 = (W x' y).toReal := by
      rw [hQ x', toReal_bind_apply]
      exact Finset.sum_congr rfl fun _ _ ↦
        Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    rwa [hf2, hg2] at hcs
  calc
    bhattacharyyaCoeff W' x x'
      = ∑ y' : Y', Real.sqrt ((W' x y').toReal * (W' x' y').toReal) *
          (∑ y : Y, (Q y' y).toReal) := by
        rw [bhattacharyyaCoeff_def]
        exact Finset.sum_congr rfl fun y' _ ↦ by rw [PMF.sum_toReal_eq_one (Q y'), mul_one]
    _ = ∑ y : Y, ∑ y' : Y',
          Real.sqrt ((W' x y').toReal * (W' x' y').toReal) * (Q y' y).toReal := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ y : Y, Real.sqrt ((W x y).toReal * (W x' y).toReal) :=
        Finset.sum_le_sum fun y _ ↦ hpoint y
    _ = bhattacharyyaCoeff W x x' := (bhattacharyyaCoeff_def W x x').symm

private lemma pmf_pi_bind_pi {Y Y' : Type*} :
    ∀ (N : ℕ) (p : Fin N → PMF Y') (Q : Y' → PMF Y) (y : Fin N → Y),
      ((PMF.pi p).bind (fun y' : Fin N → Y' ↦ PMF.pi (fun j ↦ Q (y' j)))) y =
        ∏ j : Fin N, ((p j).bind Q) (y j)
  | 0, p, Q, y => by rw [PMF.bind_apply, tsum_fintype]; simp [PMF.pi_apply]
  | N + 1, p, Q, y => by
    rw [PMF.bind_apply]; simp_rw [PMF.pi_apply, ← Finset.prod_mul_distrib]
    rw [← (Fin.consEquiv (fun _ : Fin (N + 1) ↦ Y')).tsum_eq, _root_.tsum_prod']
    have hstep : ∀ (y₀ : Y') (g : Fin N → Y'),
        (∏ j : Fin (N + 1),
          p j (Fin.consEquiv (fun _ : Fin (N + 1) ↦ Y') (y₀, g) j) *
            Q (Fin.consEquiv (fun _ : Fin (N + 1) ↦ Y') (y₀, g) j) (y j)) =
          (p 0 y₀ * Q y₀ (y 0)) * ∏ j : Fin N, p j.succ (g j) * Q (g j) (y j.succ) :=
      fun _ _ ↦ Fin.prod_univ_succ _
    simp_rw [hstep, ENNReal.tsum_mul_left]
    have hrec := pmf_pi_bind_pi N (fun j ↦ p j.succ) Q (fun j ↦ y j.succ)
    rw [PMF.bind_apply] at hrec; simp_rw [PMF.pi_apply, ← Finset.prod_mul_distrib] at hrec
    simp_rw [hrec]; rw [ENNReal.tsum_mul_right, Fin.prod_univ_succ, PMF.bind_apply]

/-- Stochastic channel degradation is preserved by $N$-fold discrete memoryless channel
extensions: if `W ⪯ W'`, then
`(fun x : Fin N → α ↦ PMF.pi fun j ↦ W (x j)) ⪯ (fun x : Fin N → α ↦ PMF.pi fun j ↦ W' (x j))`. -/
theorem pmfPi_isChannelDegraded {α Y Y' : Type*} {W : α → PMF Y}
    {W' : α → PMF Y'} (hdeg : IsChannelDegraded W W') (N : ℕ) :
    IsChannelDegraded (fun x : Fin N → α ↦ PMF.pi fun j ↦ W (x j))
      (fun x : Fin N → α ↦ PMF.pi fun j ↦ W' (x j)) := by
  rcases hdeg with ⟨Q, hQ⟩
  refine ⟨fun y' : Fin N → Y' ↦ PMF.pi (fun j ↦ Q (y' j)), fun x ↦ ?_⟩; ext y
  rw [pmf_pi_bind_pi, PMF.pi_apply]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [hQ (x j)]

/-- The Bhattacharyya parameter $Z(W) = \sum_{y \in Y} \sqrt{W(y \mid 0) W(y \mid 1)}$ of a binary
discrete memoryless channel `W : ZMod 2 → PMF Y`. -/
def binaryChannelBhattacharyya {Y : Type*} [Fintype Y] (W : ZMod 2 → PMF Y) : ℝ :=
  bhattacharyyaCoeff W 0 1

/-- Definitional expansion of `binaryChannelBhattacharyya`. -/
theorem binaryChannelBhattacharyya_def {Y : Type*} [Fintype Y] (W : ZMod 2 → PMF Y) :
    binaryChannelBhattacharyya W = bhattacharyyaCoeff W 0 1 := by
  rfl

/-- Explicit finite-sum formula for `binaryChannelBhattacharyya`. -/
theorem binaryChannelBhattacharyya_eq_sum {Y : Type*} [Fintype Y] (W : ZMod 2 → PMF Y) :
    binaryChannelBhattacharyya W = ∑ y : Y, Real.sqrt ((W 0 y).toReal * (W 1 y).toReal) :=
  bhattacharyyaCoeff_def W 0 1

/-- Nonnegativity `0 ≤ binaryChannelBhattacharyya W`. -/
theorem binaryChannelBhattacharyya_nonneg {Y : Type*} [Fintype Y] (W : ZMod 2 → PMF Y) :
    0 ≤ binaryChannelBhattacharyya W :=
  bhattacharyyaCoeff_nonneg W 0 1

/-- Upper bound `binaryChannelBhattacharyya W ≤ 1`. -/
theorem binaryChannelBhattacharyya_le_one {Y : Type*} [Fintype Y] (W : ZMod 2 → PMF Y) :
    binaryChannelBhattacharyya W ≤ 1 :=
  bhattacharyyaCoeff_le_one W 0 1

/-- The canonical binary erasure channel $\mathrm{BEC}(p)$ on `ZMod 2` with erasure probability
$p \in [0, 1]$: maps input `x : ZMod 2` to `none` (erasure) with probability `p`, `some x` with
probability `1 - p`, and `some y` (`y ≠ x`) with probability `0`. -/
def binaryErasurePMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ZMod 2) : PMF (Option (ZMod 2)) :=
  PMF.ofFintype
    (fun y : Option (ZMod 2) ↦
      match y with
      | none => ENNReal.ofReal p
      | some z => if z = x then ENNReal.ofReal (1 - p) else 0)
    (by
      rw [Fintype.sum_option]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← ENNReal.ofReal_add hp0 (by linarith), add_sub_cancel, ENNReal.ofReal_one])

/-- Erasure probability of `binaryErasurePMF` at `none`. -/
@[simp, grind =]
theorem binaryErasurePMF_apply_none (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ZMod 2) :
    binaryErasurePMF p hp0 hp1 x none = ENNReal.ofReal p := by rfl

/-- Non-erasure transition probability of `binaryErasurePMF` at `some y`. -/
@[simp, grind =]
theorem binaryErasurePMF_apply_some (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : ZMod 2) :
    binaryErasurePMF p hp0 hp1 x (some y) = if y = x then ENNReal.ofReal (1 - p) else 0 := by rfl

private lemma toReal_binaryErasurePMF_none (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ZMod 2) :
    (binaryErasurePMF p hp0 hp1 x none).toReal = p := by
  rw [binaryErasurePMF_apply_none, ENNReal.toReal_ofReal hp0]

private lemma toReal_binaryErasurePMF_some (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : ZMod 2) :
    (binaryErasurePMF p hp0 hp1 x (some y)).toReal = if y = x then 1 - p else 0 := by
  rw [binaryErasurePMF_apply_some]
  split_ifs <;> simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p)]

/-- The Bhattacharyya parameter of the canonical binary erasure channel with erasure probability
$p \in [0, 1]$ equals $p$. -/
@[simp, grind =]
theorem binaryChannelBhattacharyya_binaryErasurePMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryChannelBhattacharyya (binaryErasurePMF p hp0 hp1) = p := by
  rw [binaryChannelBhattacharyya_eq_sum, Fintype.sum_option,
    toReal_binaryErasurePMF_none, toReal_binaryErasurePMF_none, Real.sqrt_mul_self hp0]
  have hsum : ∑ y : ZMod 2,
      Real.sqrt ((binaryErasurePMF p hp0 hp1 0 (some y)).toReal *
        (binaryErasurePMF p hp0 hp1 1 (some y)).toReal) = 0 := by
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [toReal_binaryErasurePMF_some, toReal_binaryErasurePMF_some]
    by_cases hy0 : y = 0
    · subst hy0; simp [show (0 : ZMod 2) ≠ 1 by decide]
    · simp [hy0]
  linarith

/-- Binary erasure channels are ordered by stochastic degradation if and only if their erasure
probabilities satisfy $p_2 \le p_1$. -/
theorem isChannelDegraded_binaryErasurePMF_iff {p₁ p₂ : ℝ} (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) :
    IsChannelDegraded (binaryErasurePMF p₁ hp₁0 hp₁1) (binaryErasurePMF p₂ hp₂0 hp₂1) ↔
      p₂ ≤ p₁ := by
  constructor
  · intro hdeg
    have hle := bhattacharyyaCoeff_ge_of_isChannelDegraded hdeg 0 1
    simpa only [← binaryChannelBhattacharyya_def,
      binaryChannelBhattacharyya_binaryErasurePMF] using hle
  · intro hp₂₁
    let q : ℝ := if p₂ < 1 then (p₁ - p₂) / (1 - p₂) else 0
    have hq0 : 0 ≤ q := by
      dsimp [q]; split_ifs <;> [exact div_nonneg (by linarith) (by linarith); exact le_rfl]
    have hq1 : q ≤ 1 := by
      dsimp [q]; split_ifs <;> [exact (div_le_one (by linarith)).mpr (by linarith); norm_num]
    have hmul : (1 - p₂) * q = p₁ - p₂ := by
      dsimp [q]; split_ifs with hlt
      · exact mul_div_cancel₀ (p₁ - p₂) (by linarith)
      · have : p₂ = 1 := by linarith
        have : p₁ = 1 := by linarith
        subst_vars; ring
    let Q : Option (ZMod 2) → PMF (Option (ZMod 2))
      | none => PMF.pure none
      | some z => binaryErasurePMF q hq0 hq1 z
    refine ⟨Q, fun x ↦ ?_⟩; ext y
    refine (ENNReal.toReal_eq_toReal_iff' ((binaryErasurePMF p₁ hp₁0 hp₁1 x).apply_ne_top y)
      (((binaryErasurePMF p₂ hp₂0 hp₂1 x).bind Q).apply_ne_top y)).mp ?_
    rw [toReal_bind_apply, Fintype.sum_option]
    cases y with
    | none =>
      simp only [toReal_binaryErasurePMF_none, Q, PMF.pure_apply_self, ENNReal.toReal_one,
        mul_one, toReal_binaryErasurePMF_some, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      linarith [hmul]
    | some z =>
      simp only [toReal_binaryErasurePMF_none, Q, PMF.pure_apply, reduceCtorEq, ↓reduceIte,
        ENNReal.toReal_zero, mul_zero, zero_add, toReal_binaryErasurePMF_some]
      by_cases hzx : z = x
      · subst hzx; simp only [↓reduceIte]
        rw [Finset.sum_eq_single z]
        · simp only [↓reduceIte]; linarith [hmul]
        · intro w _ hw; simp [hw]
        · intro hz; exact (hz (Finset.mem_univ z)).elim
      · simp only [hzx, ↓reduceIte]
        refine (Finset.sum_eq_zero fun w _ ↦ ?_).symm
        by_cases hwx : w = x <;> [ (subst hwx; simp [hzx]); simp [hwx] ]

/-! ### 2. Arıkan synthetic bit subchannels and Korada's degradation lemma -/

/-- Assemble a full length-$2^m$ polar input vector $u_0^{N-1}$ from the prefix
`u_prev : Fin i.val → ZMod 2`, the $i$-th bit `u_i : ZMod 2`, and the suffix
`u_post : Fin (2 ^ m - 1 - i.val) → ZMod 2`. -/
def polarSplitInput {m : ℕ} (i : Fin (2 ^ m)) (u_prev : Fin i.val → ZMod 2)
    (u_i : ZMod 2) (u_post : Fin (2 ^ m - 1 - i.val) → ZMod 2) (j : Fin (2 ^ m)) : ZMod 2 :=
  if hlt : j.val < i.val then u_prev ⟨j.val, hlt⟩
  else if heq : j.val = i.val then u_i
  else u_post ⟨j.val - 1 - i.val, by have := j.isLt; omega⟩

/-- Definitional expansion of `polarSplitInput`. -/
theorem polarSplitInput_def {m : ℕ} (i : Fin (2 ^ m)) (u_prev : Fin i.val → ZMod 2)
    (u_i : ZMod 2) (u_post : Fin (2 ^ m - 1 - i.val) → ZMod 2) (j : Fin (2 ^ m)) :
    polarSplitInput i u_prev u_i u_post j =
      if hlt : j.val < i.val then u_prev ⟨j.val, hlt⟩
      else if heq : j.val = i.val then u_i
      else u_post ⟨j.val - 1 - i.val, by have := j.isLt; omega⟩ := by
  rfl

/-- Evaluating `polarSplitInput` at coordinate `i` recovers `u_i`. -/
@[simp, grind =]
theorem polarSplitInput_self {m : ℕ} (i : Fin (2 ^ m)) (u_prev : Fin i.val → ZMod 2)
    (u_i : ZMod 2) (u_post : Fin (2 ^ m - 1 - i.val) → ZMod 2) :
    polarSplitInput i u_prev u_i u_post i = u_i := by
  simp [polarSplitInput_def]

/-- Evaluating `polarSplitInput` at `j < i` recovers `u_prev ⟨j.val, hlt⟩`. -/
theorem polarSplitInput_of_lt {m : ℕ} (i : Fin (2 ^ m)) (u_prev : Fin i.val → ZMod 2)
    (u_i : ZMod 2) (u_post : Fin (2 ^ m - 1 - i.val) → ZMod 2) {j : Fin (2 ^ m)}
    (hlt : j.val < i.val) :
    polarSplitInput i u_prev u_i u_post j = u_prev ⟨j.val, hlt⟩ := by
  simp [polarSplitInput_def, hlt]

/-- Evaluating `polarSplitInput` at `i < j` recovers `u_post ⟨j.val - 1 - i.val, _⟩`. -/
theorem polarSplitInput_of_gt {m : ℕ} (i : Fin (2 ^ m)) (u_prev : Fin i.val → ZMod 2)
    (u_i : ZMod 2) (u_post : Fin (2 ^ m - 1 - i.val) → ZMod 2) {j : Fin (2 ^ m)}
    (hgt : i.val < j.val) :
    polarSplitInput i u_prev u_i u_post j =
      u_post ⟨j.val - 1 - i.val, by have := j.isLt; omega⟩ := by
  have h1 : ¬ j.val < i.val := by omega
  have h2 : j.val ≠ i.val := by omega
  simp [polarSplitInput_def, h1, h2]

/-- The $i$-th Arıkan synthetic bit subchannel $W_m^{(i)}(y_0^{N-1}, u_0^{i-1} \mid u_i)$ induced
by `polarTransformMatrix m` and a binary discrete memoryless channel `W`. -/
def polarSubchannel {Y : Type*} (W : ZMod 2 → PMF Y) (m : ℕ) (i : Fin (2 ^ m)) :
    ZMod 2 → PMF ((Fin (2 ^ m) → Y) × (Fin i.val → ZMod 2)) :=
  fun u_i ↦
    (PMF.uniformFintype (Fin i.val → ZMod 2)).bind fun u_prev ↦
      (PMF.uniformFintype (Fin (2 ^ m - 1 - i.val) → ZMod 2)).bind fun u_post ↦
        (PMF.pi fun j ↦ W ((polarSplitInput i u_prev u_i u_post ᵥ* polarTransformMatrix m) j)).map
          (fun y ↦ (y, u_prev))

/-- Definitional expansion of `polarSubchannel`. -/
theorem polarSubchannel_def {Y : Type*} (W : ZMod 2 → PMF Y) (m : ℕ)
    (i : Fin (2 ^ m)) (u_i : ZMod 2) :
    polarSubchannel W m i u_i =
      (PMF.uniformFintype (Fin i.val → ZMod 2)).bind fun u_prev ↦
        (PMF.uniformFintype (Fin (2 ^ m - 1 - i.val) → ZMod 2)).bind fun u_post ↦
          (PMF.pi fun j ↦
            W ((polarSplitInput i u_prev u_i u_post ᵥ* polarTransformMatrix m) j)).map
            (fun y ↦ (y, u_prev)) := by rfl

private lemma map_pair_right_apply {Y α : Type*} [DecidableEq α] (p : PMF Y) (a a' : α) (y : Y) :
    (p.map (fun y' ↦ (y', a'))) (y, a) = if a = a' then p y else 0 := by
  classical
  rw [PMF.map_apply]
  by_cases ha : a = a'
  · subst ha; simp only [↓reduceIte]
    rw [tsum_eq_single y] <;> [simp; (intro y' hy'; simp [hy'.symm])]
  · simp only [ha, ↓reduceIte]; exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [ha]

/-- Exact `ℝ≥0∞`-valued transition probability formula for the synthetic bit subchannel
$W_m^{(i)}(y_0^{N-1}, u_0^{i-1} \mid u_i)$. -/
@[simp, grind =]
theorem polarSubchannel_apply {Y : Type*} (W : ZMod 2 → PMF Y) (m : ℕ)
    (i : Fin (2 ^ m)) (u_i : ZMod 2) (y : Fin (2 ^ m) → Y) (u_prev : Fin i.val → ZMod 2) :
    polarSubchannel W m i u_i (y, u_prev) =
      ((2 : ℝ≥0∞) ^ (2 ^ m - 1))⁻¹ *
        ∑ u_post : Fin (2 ^ m - 1 - i.val) → ZMod 2,
          ∏ j : Fin (2 ^ m),
            W ((polarSplitInput i u_prev u_i u_post ᵥ* polarTransformMatrix m) j) (y j) := by
  classical
  rw [polarSubchannel_def, PMF.bind_apply, tsum_fintype]
  have hinner : ∀ u_prev' : Fin i.val → ZMod 2,
      ((PMF.uniformFintype (Fin (2 ^ m - 1 - i.val) → ZMod 2)).bind fun u_post ↦
        (PMF.pi fun j ↦
          W ((polarSplitInput i u_prev' u_i u_post ᵥ* polarTransformMatrix m) j)).map
          (fun y' ↦ (y', u_prev'))) (y, u_prev) =
        if u_prev = u_prev' then
          ((2 : ℝ≥0∞) ^ (2 ^ m - 1 - i.val))⁻¹ *
            ∑ u_post : Fin (2 ^ m - 1 - i.val) → ZMod 2,
              ∏ j : Fin (2 ^ m),
                W ((polarSplitInput i u_prev' u_i u_post ᵥ* polarTransformMatrix m) j) (y j)
        else 0 := by
    intro u_prev'
    rw [PMF.bind_apply, tsum_fintype]
    simp_rw [PMF.uniformFintype_apply, map_pair_right_apply, PMF.pi_apply,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    by_cases h : u_prev = u_prev' <;> simp [h, ← Finset.mul_sum]
  simp_rw [hinner, PMF.uniformFintype_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, ← mul_assoc]; simp only [Finset.mem_univ, ↓reduceIte]; congr 1
  have hpow : (2 : ℝ≥0∞) ^ i.val * (2 : ℝ≥0∞) ^ (2 ^ m - 1 - i.val) =
      (2 : ℝ≥0∞) ^ (2 ^ m - 1) := by
    rw [← pow_add]; have hi : i.val + (2 ^ m - 1 - i.val) = 2 ^ m - 1 := by have := i.isLt; omega
    rw [hi]
  rw [← hpow, ENNReal.mul_inv (Or.inl (pow_ne_zero _ (by norm_num)))
    (Or.inl (ENNReal.pow_ne_top (by norm_num)))]

/-- Real-valued transition probability formula for the synthetic bit subchannel $W_m^{(i)}$. -/
theorem toReal_polarSubchannel_apply {Y : Type*} (W : ZMod 2 → PMF Y) (m : ℕ)
    (i : Fin (2 ^ m)) (u_i : ZMod 2) (y : Fin (2 ^ m) → Y) (u_prev : Fin i.val → ZMod 2) :
    (polarSubchannel W m i u_i (y, u_prev)).toReal =
      (1 / (2 : ℝ) ^ (2 ^ m - 1)) *
        ∑ u_post : Fin (2 ^ m - 1 - i.val) → ZMod 2,
          ∏ j : Fin (2 ^ m),
            (W ((polarSplitInput i u_prev u_i u_post ᵥ* polarTransformMatrix m) j)
              (y j)).toReal := by
  rw [polarSubchannel_apply, ENNReal.toReal_mul]; congr 1
  · rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, one_div]
  · rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.prod_ne_top fun j _ ↦ (W _).apply_ne_top (y j)]
    exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_prod _ _

/-- The Bhattacharyya parameter $Z(W_m^{(i)})$ of the $i$-th synthetic bit subchannel of `W`. -/
def polarSubchannelBhattacharyya {Y : Type*} [Fintype Y] (W : ZMod 2 → PMF Y)
    (m : ℕ) (i : Fin (2 ^ m)) : ℝ :=
  binaryChannelBhattacharyya (polarSubchannel W m i)

/-- Definitional expansion of `polarSubchannelBhattacharyya`. -/
theorem polarSubchannelBhattacharyya_def {Y : Type*} [Fintype Y]
    (W : ZMod 2 → PMF Y) (m : ℕ) (i : Fin (2 ^ m)) :
    polarSubchannelBhattacharyya W m i = binaryChannelBhattacharyya (polarSubchannel W m i) := by
  rfl

/-- Nonnegativity `0 ≤ polarSubchannelBhattacharyya W m i`. -/
theorem polarSubchannelBhattacharyya_nonneg {Y : Type*} [Fintype Y]
    (W : ZMod 2 → PMF Y) (m : ℕ) (i : Fin (2 ^ m)) :
    0 ≤ polarSubchannelBhattacharyya W m i :=
  binaryChannelBhattacharyya_nonneg (polarSubchannel W m i)

/-- Upper bound `polarSubchannelBhattacharyya W m i ≤ 1`. -/
theorem polarSubchannelBhattacharyya_le_one {Y : Type*} [Fintype Y]
    (W : ZMod 2 → PMF Y) (m : ℕ) (i : Fin (2 ^ m)) :
    polarSubchannelBhattacharyya W m i ≤ 1 :=
  binaryChannelBhattacharyya_le_one (polarSubchannel W m i)

/-- Korada's degradation lemma: if `W ⪯ W'`, then for every depth `m` and index `i`, the synthetic
bit subchannels satisfy $W_m^{(i)} \preceq W_m'^{(i)}$. -/
theorem polarSubchannel_degraded_of_degraded {Y Y' : Type*}
    {W : ZMod 2 → PMF Y} {W' : ZMod 2 → PMF Y'}
    (hdeg : IsChannelDegraded W W') (m : ℕ) (i : Fin (2 ^ m)) :
    IsChannelDegraded (polarSubchannel W m i) (polarSubchannel W' m i) := by
  obtain ⟨Q_N, hQ_N⟩ := pmfPi_isChannelDegraded hdeg (2 ^ m)
  dsimp only at hQ_N
  refine ⟨fun z : (Fin (2 ^ m) → Y') × (Fin i.val → ZMod 2) ↦
    (Q_N z.1).map (fun y ↦ (y, z.2)), fun u_i ↦ ?_⟩
  rw [polarSubchannel_def, polarSubchannel_def, PMF.bind_bind]; congr 1; funext u_prev
  rw [PMF.bind_bind]; congr 1; funext u_post
  rw [PMF.bind_map, hQ_N, PMF.map_bind]; rfl

/-- Monotonicity of synthetic bit subchannel Bhattacharyya parameters under channel degradation: if
`W ⪯ W'`, then $Z(W_m'^{(i)}) \le Z(W_m^{(i)})$. -/
theorem polarSubchannelBhattacharyya_ge_of_degraded {Y Y' : Type*} [Fintype Y] [Fintype Y']
    {W : ZMod 2 → PMF Y} {W' : ZMod 2 → PMF Y'}
    (hdeg : IsChannelDegraded W W') (m : ℕ) (i : Fin (2 ^ m)) :
    polarSubchannelBhattacharyya W' m i ≤ polarSubchannelBhattacharyya W m i :=
  bhattacharyyaCoeff_ge_of_isChannelDegraded
    (polarSubchannel_degraded_of_degraded hdeg m i) 0 1

end Papers.arxiv_2301_07566
