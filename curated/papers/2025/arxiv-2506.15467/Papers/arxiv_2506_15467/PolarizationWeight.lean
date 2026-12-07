module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, Vlad-Florin Dragoi,
   "Towards Weight Distribution-Aware Polar Codes", arXiv:2506.15467 (v1),
   https://arxiv.org/abs/2506.15467. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.DecreasingMonomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Reliability Distribution of Monomials via Polarization Weight

This module formalizes the polarization weight (beta-expansion) reliability analysis of binary
monomials and sub-channel indices from Rowshan and Drăgoi, "Towards Weight Distribution-Aware
Polar Codes" (`arXiv:2506.15467v1`, Section 3).

## Main declarations

* `Papers.arxiv_2506_15467.polarizationWeight`, `polarizationWeight_def`,
  `polarizationWeight_apply`, `polarizationWeight_eq_sum_natToMonomial`,
  `polarizationWeight_monomialEquivFin`, `pwBeta`, `pwBeta_def`, `one_lt_pwBeta`,
  `pwBeta_pos`, `pwBeta_pow_four`: the polarization weight metric
  $\mathrm{PW}(i) = \sum_{j=0}^{m-1} i_j \beta^j$ and standard base $\beta = 2^{1/4}$.
* `Papers.arxiv_2506_15467.weightSlice`, `weightSlice_def`, `mem_weightSlice_iff`,
  `card_weightSlice`, `weightSlice_nonempty_iff`, `polarizationWeight_bitSwap`,
  `polarizationWeight_lt_of_bitSwap`, `mem_weightSlice_bitSwap`: fixed-weight sub-channel slices
  $\mathcal{S}_t$ of cardinality $\binom{m}{t}$ and upward bit-swap monotonicity for $\beta > 1$.
* `Papers.arxiv_2506_15467.maxPW`, `maxPW_def`, `maxPW_apply`, `maxPWIndex`, `maxPWIndex_def`,
  `maxPWIndex_apply`, `maxPWIndex_mem_weightSlice`, `polarizationWeight_maxPWIndex`,
  `polarizationWeight_le_maxPW`, `polarizationWeight_eq_maxPW_iff`, `minPW`, `minPW_def`,
  `minPW_apply`, `minPWIndex`, `minPWIndex_def`, `minPWIndex_apply`, `minPWIndex_mem_weightSlice`,
  `polarizationWeight_minPWIndex`, `minPW_le_polarizationWeight`, `polarizationWeight_eq_minPW_iff`:
  exact maxima and minima on $\mathcal{S}_t$ and unique attaining indices, plus $m = 8, t = 4$
  verifications (`exampleMaxPWIndex_eight_four`, `exampleMinPWIndex_eight_four`,
  `maxPW_eight_four_eq`, `maxPW_eight_four_bounds`, `minPW_eight_four_bounds`).
* `Papers.arxiv_2506_15467.pwOverlapGap`, `pwOverlapGap_def`, `pwOverlapGap_apply`,
  `pwOverlapGap_eq_sum`, `pwOverlapGap_strictMono_m`, `pwOverlapGap_succ_sub`,
  `pwOverlapGap_strictAnti_t`, `pwOverlapGap_strictMono_t`, `pwOverlapGap_succ_eq_of_two_mul`,
  `closestPrevWeightChannel`, `closestPrevWeightChannel_def`, `closestPrevWeightChannel_mem`,
  `closestPrevWeightChannel_spec`, `closestPrevWeightChannel_five_three`,
  `closestPrevWeightChannel_six_three`: inter-degree reliability overlap gap $\Delta^{(t)}$,
  monotonicity in $m$ and $t$, closest lower-weight sub-channel, and $m \in \{5, 6\}$ checks.
* `Papers.arxiv_2506_15467.bitComplement`, `bitComplement_def`, `bitComplement_val`,
  `bitComplement_eq_subchannelIndex`, `subchannelIndex_eq_bitComplement`,
  `natToMonomial_bitComplement`, `bitComplement_involutive`, `bitComplement_bitComplement`,
  `mem_weightSlice_bitComplement`, `pwGeomSum`, `pwGeomSum_def`, `pwGeomSum_apply`,
  `mul_pwGeomSum`, `pwGeomSum_eq_div`, `polarizationWeight_bitComplement`,
  `polarizationWeight_bitComplement_midpoint`, `bitComplement_minPWIndex`,
  `bitComplement_maxPWIndex`, `maxPW_compl_eq`, `pwOverlapGap_symm`: bitwise complementation
  symmetry around $S_m / 2$.

## Source correspondence

* M. Rowshan and V.-F. Dragoi, "Towards Weight Distribution-Aware Polar Codes",
  `arXiv:2506.15467v1` (2025), Section 3, equation `\eqref{eq:pw}`,
  Example 1, equation `\eqref{eq:delta}`, Figure 1, and Section 3.3.

## Formalization Notes

None. (Formalization notes: in the prose of Example 1, the underbrace labels on the bit pattern
for $m = 8, t = 4$ read $(t - 1)$ and $(m - t + 1)$ instead of $t$ and $m - t$, while the
explicit binary string $11110000_2$ and sum $\beta^4 + \beta^5 + \beta^6 + \beta^7$ are exact;
extremal monotonicity requires $\beta > 1$; and $\Delta^{(t+1)} < \Delta^{(t)}$ holds on the
upper half $m < 2t$ where $t$ reduces toward $m/2$, with $\Delta^{(t+1)} - \Delta^{(t)} =
\beta^{m-t} - \beta^t$.)
-/

@[expose] public section

noncomputable section

open Finset InformationTheory
open scoped BigOperators

namespace Papers.arxiv_2506_15467

/-! ### 1. Polarization weight (PW) metric -/

section PolarizationWeightMetric

/-- Polarization weight (beta-expansion) reliability metric
$\mathrm{PW}(i) = \sum_{j=0}^{m-1} i_j \beta^j$ of sub-channel index
$i \in \mathrm{Fin}(2^m)$. -/
def polarizationWeight (m : ℕ) (β : ℝ) (i : Fin (2 ^ m)) : ℝ :=
  ∑ j : Fin m, if Nat.testBit i.1 j.1 then β ^ (j : ℕ) else 0

/-- Definitional formula for `polarizationWeight`. -/
theorem polarizationWeight_def (m : ℕ) (β : ℝ) (i : Fin (2 ^ m)) :
    polarizationWeight m β i =
      ∑ j : Fin m, if Nat.testBit i.1 j.1 then β ^ (j : ℕ) else 0 := (rfl)

/-- Pointwise evaluation formula for `polarizationWeight`. -/
@[simp, grind =]
theorem polarizationWeight_apply (m : ℕ) (β : ℝ) (i : Fin (2 ^ m)) :
    polarizationWeight m β i =
      ∑ j : Fin m, if Nat.testBit i.1 j.1 then β ^ (j : ℕ) else 0 := (rfl)

/-- Polarization weight of `i` equals the sum of `β ^ j` over the monomial support
`InformationTheory.natToMonomial i`. -/
theorem polarizationWeight_eq_sum_natToMonomial (m : ℕ) (β : ℝ) (i : Fin (2 ^ m)) :
    polarizationWeight m β i = ∑ j ∈ natToMonomial i, β ^ (j : ℕ) := by
  classical
  rw [polarizationWeight_apply]
  have hcongr :
      (∑ j : Fin m, if Nat.testBit i.1 j.1 then β ^ (j : ℕ) else 0) =
        ∑ j : Fin m, if j ∈ natToMonomial i then β ^ (j : ℕ) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mem_natToMonomial_iff]
  rw [hcongr, ← Finset.sum_filter]
  congr 1
  ext j
  simp

/-- Polarization weight of `InformationTheory.monomialEquivFin m S` equals `∑ j ∈ S, β ^ (j : ℕ)`.
-/
theorem polarizationWeight_monomialEquivFin (m : ℕ) (β : ℝ) (S : Finset (Fin m)) :
    polarizationWeight m β (monomialEquivFin m S) = ∑ j ∈ S, β ^ (j : ℕ) := by
  rw [polarizationWeight_eq_sum_natToMonomial, monomialEquivFin_apply,
    natToMonomial_monomialToNat]

/-- Standard beta-expansion base $\beta = 2^{1/4}$. -/
def pwBeta : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 4)

/-- Definitional formula for `pwBeta`. -/
theorem pwBeta_def : pwBeta = (2 : ℝ) ^ ((1 : ℝ) / 4) := (rfl)

/-- Strict lower bound `1 < pwBeta`. -/
theorem one_lt_pwBeta : 1 < pwBeta := by
  rw [pwBeta_def]
  exact Real.one_lt_rpow (by norm_num) (by norm_num)

/-- Positivity of `pwBeta`. -/
theorem pwBeta_pos : 0 < pwBeta := lt_trans zero_lt_one one_lt_pwBeta

/-- Fourth-power identity `pwBeta ^ 4 = 2`. -/
theorem pwBeta_pow_four : pwBeta ^ 4 = 2 := by
  rw [pwBeta_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma pwBeta_pow_five : pwBeta ^ 5 = 2 * pwBeta := by
  rw [show (5 : ℕ) = 4 + 1 by decide, pow_add, pwBeta_pow_four, pow_one]

end PolarizationWeightMetric

/-! ### 2. Same-degree reliability distribution and extreme sub-channels -/

section SameDegreeDistribution

private lemma natToMonomial_eq_filter {m : ℕ} (i : Fin (2 ^ m)) :
    natToMonomial i = Finset.univ.filter fun j : Fin m ↦ Nat.testBit i.1 j.1 := by
  ext j
  simp

private lemma eq_of_natToMonomial_eq {m : ℕ} {i : Fin (2 ^ m)} {S : Finset (Fin m)}
    (h : natToMonomial i = S) : i = monomialEquivFin m S := by
  simpa [monomialEquivFin_apply] using (congrArg (monomialEquivFin m) h)

private lemma not_mem_natToMonomial_of_testBit_false {m : ℕ} {i : Fin (2 ^ m)} {j : Fin m}
    (hj : Nat.testBit i.1 j.1 = false) : j ∉ natToMonomial i := by
  intro h
  have htrue := mem_natToMonomial_iff.mp h
  rw [hj] at htrue
  contradiction

/-- Sub-channel slice $\mathcal{S}_t \subseteq \mathrm{Fin}(2^m)$ of indices whose binary
representation has Hamming weight $t$. -/
def weightSlice (m t : ℕ) : Finset (Fin (2 ^ m)) :=
  Finset.univ.filter fun i ↦ (natToMonomial i).card = t

/-- Definitional formula for `weightSlice`. -/
theorem weightSlice_def (m t : ℕ) :
    weightSlice m t = Finset.univ.filter fun i ↦ (natToMonomial i).card = t :=
  (rfl)

/-- Membership criterion for `weightSlice`. -/
@[simp, grind =]
theorem mem_weightSlice_iff {m t : ℕ} {i : Fin (2 ^ m)} :
    i ∈ weightSlice m t ↔ (natToMonomial i).card = t := by
  simp [weightSlice]

/-- Cardinality of `weightSlice m t` equals `Nat.choose m t`. -/
theorem card_weightSlice (m t : ℕ) : #(weightSlice m t) = Nat.choose m t := by
  have heq :
      weightSlice m t =
        ((Finset.univ : Finset (Fin m)).powersetCard t).map
          (monomialEquivFin m).toEmbedding := by
    ext i
    simp only [mem_weightSlice_iff, Finset.mem_map, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Equiv.toEmbedding_apply]
    refine ⟨fun hi ↦ ⟨natToMonomial i, hi, ?_⟩, fun ⟨S, hS, hSi⟩ ↦ ?_⟩
    · rw [monomialEquivFin_apply, monomialToNat_natToMonomial]
    · rw [← hSi, monomialEquivFin_apply, natToMonomial_monomialToNat, hS]
  rw [heq, Finset.card_map, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- `weightSlice m t` is nonempty if and only if `t ≤ m`. -/
theorem weightSlice_nonempty_iff {m t : ℕ} : (weightSlice m t).Nonempty ↔ t ≤ m := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, ← Finset.card_eq_zero, card_weightSlice,
    Nat.choose_eq_zero_iff]
  omega

/-- Replacing a set bit at position `j₁` with an unset bit at position `j₂` changes
`polarizationWeight m β` by `β ^ (j₂ : ℕ) - β ^ (j₁ : ℕ)`. -/
theorem polarizationWeight_bitSwap {m : ℕ} (β : ℝ) {i : Fin (2 ^ m)} {j₁ j₂ : Fin m}
    (hj₁ : Nat.testBit i.1 j₁.1 = true) (hj₂ : Nat.testBit i.1 j₂.1 = false) :
    polarizationWeight m β
        (monomialEquivFin m (insert j₂ ((natToMonomial i).erase j₁))) =
      polarizationWeight m β i + (β ^ (j₂ : ℕ) - β ^ (j₁ : ℕ)) := by
  let S : Finset (Fin m) := natToMonomial i
  have hj₁_mem : j₁ ∈ S := mem_natToMonomial_iff.mpr hj₁
  have hj₂_not_erase : j₂ ∉ S.erase j₁ :=
    fun h ↦ not_mem_natToMonomial_of_testBit_false hj₂ (Finset.erase_subset j₁ S h)
  rw [polarizationWeight_monomialEquivFin, Finset.sum_insert hj₂_not_erase]
  have herase : ∑ j ∈ S.erase j₁, β ^ (j : ℕ) = polarizationWeight m β i - β ^ (j₁ : ℕ) := by
    rw [eq_sub_iff_add_eq', polarizationWeight_eq_sum_natToMonomial]
    exact Finset.add_sum_erase S (fun j : Fin m ↦ β ^ (j : ℕ)) hj₁_mem
  rw [herase]
  ring

/-- For `1 < β`, moving a `1`-bit from a lower position `j₁` to a higher `0`-bit position `j₂`
strictly increases `polarizationWeight m β`. -/
theorem polarizationWeight_lt_of_bitSwap {m : ℕ} {β : ℝ} (hβ : 1 < β) {i : Fin (2 ^ m)}
    {j₁ j₂ : Fin m} (hj : j₁ < j₂) (hj₁ : Nat.testBit i.1 j₁.1 = true)
    (hj₂ : Nat.testBit i.1 j₂.1 = false) :
    polarizationWeight m β i <
      polarizationWeight m β
        (monomialEquivFin m (insert j₂ ((natToMonomial i).erase j₁))) := by
  rw [polarizationWeight_bitSwap β hj₁ hj₂]
  have hpow : β ^ (j₁ : ℕ) < β ^ (j₂ : ℕ) := pow_lt_pow_right₀ hβ (Fin.lt_def.mp hj)
  linarith

/-- Replacing a set bit `j₁` with an unset bit `j₂` preserves membership in `weightSlice m t`. -/
theorem mem_weightSlice_bitSwap {m t : ℕ} {i : Fin (2 ^ m)} {j₁ j₂ : Fin m}
    (hi : i ∈ weightSlice m t) (hj₁ : Nat.testBit i.1 j₁.1 = true)
    (hj₂ : Nat.testBit i.1 j₂.1 = false) :
    monomialEquivFin m (insert j₂ ((natToMonomial i).erase j₁)) ∈
      weightSlice m t := by
  let S : Finset (Fin m) := natToMonomial i
  have hj₁_mem : j₁ ∈ S := mem_natToMonomial_iff.mpr hj₁
  have hj₂_not_erase : j₂ ∉ S.erase j₁ :=
    fun h ↦ not_mem_natToMonomial_of_testBit_false hj₂ (Finset.erase_subset j₁ S h)
  rw [mem_weightSlice_iff, monomialEquivFin_apply, natToMonomial_monomialToNat,
    Finset.card_insert_of_notMem hj₂_not_erase, Finset.card_erase_of_mem hj₁_mem]
  have hcard : S.card = t := mem_weightSlice_iff.mp hi
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨j₁, hj₁_mem⟩
  omega

/-- Maximum polarization weight $\mathrm{PW}_{\max}^{(t)}$ over sub-channels of Hamming weight
$t$ in length $2^m$. -/
def maxPW (m t : ℕ) (β : ℝ) : ℝ := ∑ j ∈ Finset.Ico (m - t) m, β ^ j

/-- Definitional formula for `maxPW`. -/
theorem maxPW_def (m t : ℕ) (β : ℝ) : maxPW m t β = ∑ j ∈ Finset.Ico (m - t) m, β ^ j := (rfl)

/-- Evaluation formula for `maxPW`. -/
@[simp, grind =]
theorem maxPW_apply (m t : ℕ) (β : ℝ) : maxPW m t β = ∑ j ∈ Finset.Ico (m - t) m, β ^ j := (rfl)

/-- Sub-channel index in $\mathcal{S}_t$ with all `1`-bits in the highest positions
`m - t, ..., m - 1`. -/
def maxPWIndex (m t : ℕ) : Fin (2 ^ m) :=
  monomialEquivFin m (Finset.univ.filter fun j : Fin m ↦ m - t ≤ j.1)

/-- Definitional formula for `maxPWIndex`. -/
theorem maxPWIndex_def (m t : ℕ) :
    maxPWIndex m t =
      monomialEquivFin m (Finset.univ.filter fun j : Fin m ↦ m - t ≤ j.1) := (rfl)

/-- Evaluation formula for `maxPWIndex`. -/
@[simp, grind =]
theorem maxPWIndex_apply (m t : ℕ) :
    maxPWIndex m t =
      monomialEquivFin m (Finset.univ.filter fun j : Fin m ↦ m - t ≤ j.1) := (rfl)

private lemma image_val_filter_ge (m a : ℕ) :
    (Finset.univ.filter fun j : Fin m ↦ a ≤ j.1).image Fin.val = Finset.Ico a m := by
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨⟨x, h2⟩, h1, rfl⟩⟩
  rintro ⟨j, hj, rfl⟩
  exact ⟨hj, j.2⟩

private lemma image_val_filter_lt {m t : ℕ} (htm : t ≤ m) :
    (Finset.univ.filter fun j : Fin m ↦ j.1 < t).image Fin.val = Finset.range t := by
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
  refine ⟨?_, fun hx ↦ ⟨⟨x, lt_of_lt_of_le hx htm⟩, hx, rfl⟩⟩
  rintro ⟨j, hj, rfl⟩
  exact hj

/-- For `t ≤ m`, `maxPWIndex m t` belongs to `weightSlice m t`. -/
theorem maxPWIndex_mem_weightSlice {m t : ℕ} (htm : t ≤ m) :
    maxPWIndex m t ∈ weightSlice m t := by
  rw [mem_weightSlice_iff, maxPWIndex_apply, monomialEquivFin_apply,
    natToMonomial_monomialToNat,
    ← Finset.card_image_of_injective _ Fin.val_injective, image_val_filter_ge, Nat.card_Ico]
  omega

/-- Polarization weight of `maxPWIndex m t` equals `maxPW m t β`. -/
theorem polarizationWeight_maxPWIndex (m t : ℕ) (β : ℝ) :
    polarizationWeight m β (maxPWIndex m t) = maxPW m t β := by
  rw [maxPWIndex_apply, polarizationWeight_monomialEquivFin,
    ← Finset.sum_image (fun a _ b _ h ↦ Fin.ext h), image_val_filter_ge, maxPW_apply]

private lemma card_filter_lt_eq (m k : ℕ) :
    (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < k).card = min k m := by
  have himg :
      (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < k) =
        Finset.univ.image (Fin.castLE (Nat.min_le_right k m)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hj ↦ ⟨⟨j.1, lt_min hj j.2⟩, rfl⟩, fun ⟨i, hi⟩ ↦ ?_⟩
    rw [← hi, Fin.val_castLE]
    exact lt_of_lt_of_le i.2 (Nat.min_le_left k m)
  rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_univ,
    Fintype.card_fin]

private lemma card_filter_ge_eq (m k : ℕ) :
    (Finset.univ.filter fun j : Fin m ↦ k ≤ (j : ℕ)).card = m - min k m := by
  have hsdiff :
      (Finset.univ.filter fun j : Fin m ↦ k ≤ (j : ℕ)) =
        Finset.univ \ (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    omega
  rw [hsdiff, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    card_filter_lt_eq]

private lemma sum_orderEmbOfFin {m n : ℕ} (s : Finset (Fin m)) (h : s.card = n)
    (f : Fin m → ℝ) :
    ∑ i ∈ s, f i = ∑ k : Fin n, f (s.orderEmbOfFin h k) := by
  rw [← Finset.sum_coe_sort s f]
  exact (Fintype.sum_equiv (s.orderIsoOfFin h).toEquiv _ _ fun _ ↦ rfl).symm

private lemma orderEmbOfFin_bounds {m t : ℕ} (htm : t ≤ m) (s : Finset (Fin m))
    (hs : s.card = t) (k : Fin t) :
    k.1 ≤ (s.orderEmbOfFin hs k : ℕ) ∧ (s.orderEmbOfFin hs k : ℕ) ≤ m - t + k.1 := by
  let φ : Fin t ↪o Fin m := s.orderEmbOfFin hs
  have hk_lt : k.1 < t := k.2
  have hφ_lt : (φ k : ℕ) < m := (φ k).2
  have hsub_lt :
      (Finset.univ.filter fun k' : Fin t ↦ (k' : ℕ) < k.1).image φ ⊆
        Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < (φ k : ℕ) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨k', hk', rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
    exact Fin.lt_def.mp (φ.lt_iff_lt.mpr (Fin.lt_def.mpr hk'))
  have hlow : k.1 ≤ (φ k : ℕ) := by
    have hcard :=
      (Finset.card_image_of_injective _ φ.injective).symm.trans_le (Finset.card_le_card hsub_lt)
    rw [card_filter_lt_eq, card_filter_lt_eq] at hcard
    omega
  have hsub_ge :
      (Finset.univ.filter fun k' : Fin t ↦ k.1 ≤ (k' : ℕ)).image φ ⊆
        Finset.univ.filter fun j : Fin m ↦ (φ k : ℕ) ≤ (j : ℕ) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨k', hk', rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
    exact Fin.le_def.mp (φ.le_iff_le.mpr (Fin.le_def.mpr hk'))
  have hhigh : (φ k : ℕ) ≤ m - t + k.1 := by
    have hcard :=
      (Finset.card_image_of_injective _ φ.injective).symm.trans_le (Finset.card_le_card hsub_ge)
    rw [card_filter_ge_eq, card_filter_ge_eq] at hcard
    omega
  exact ⟨hlow, hhigh⟩

private lemma maxPW_eq_sum_fin {m t : ℕ} (htm : t ≤ m) (β : ℝ) :
    maxPW m t β = ∑ k : Fin t, β ^ (m - t + k.1) := by
  rw [maxPW_apply, Finset.sum_Ico_eq_sum_range, Nat.sub_sub_self htm,
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ β ^ (m - t + k)) t]

/-- For `1 < β` and `t ≤ m`, `maxPW m t β` bounds `polarizationWeight m β i` for all
`i ∈ weightSlice m t`. -/
theorem polarizationWeight_le_maxPW {m t : ℕ} {β : ℝ} (hβ : 1 < β) (htm : t ≤ m)
    {i : Fin (2 ^ m)} (hi : i ∈ weightSlice m t) :
    polarizationWeight m β i ≤ maxPW m t β := by
  have hS : (natToMonomial i).card = t := mem_weightSlice_iff.mp hi
  rw [polarizationWeight_eq_sum_natToMonomial,
    sum_orderEmbOfFin (natToMonomial i) hS (fun j : Fin m ↦ β ^ (j : ℕ)),
    maxPW_eq_sum_fin htm β]
  exact Finset.sum_le_sum fun k _ ↦
    pow_le_pow_right₀ hβ.le (orderEmbOfFin_bounds htm (natToMonomial i) hS k).2

/-- For `1 < β` and `t ≤ m`, `polarizationWeight m β i = maxPW m t β` on `weightSlice m t` if and
only if `i = maxPWIndex m t`. -/
theorem polarizationWeight_eq_maxPW_iff {m t : ℕ} {β : ℝ} (hβ : 1 < β) (htm : t ≤ m)
    {i : Fin (2 ^ m)} (hi : i ∈ weightSlice m t) :
    polarizationWeight m β i = maxPW m t β ↔ i = maxPWIndex m t := by
  refine ⟨fun heq ↦ ?_, fun hidx ↦ hidx ▸ polarizationWeight_maxPWIndex m t β⟩
  have hS : (natToMonomial i).card = t := mem_weightSlice_iff.mp hi
  let φ : Fin t ↪o Fin m := (natToMonomial i).orderEmbOfFin hS
  have hsum_eq : ∑ k : Fin t, β ^ (φ k : ℕ) = ∑ k : Fin t, β ^ (m - t + k.1) := by
    rw [← sum_orderEmbOfFin (natToMonomial i) hS (fun j : Fin m ↦ β ^ (j : ℕ)),
      ← polarizationWeight_eq_sum_natToMonomial, ← maxPW_eq_sum_fin htm β, heq]
  have hk_eq : ∀ k : Fin t, (φ k : ℕ) = m - t + k.1 := fun k ↦ by
    by_contra hne
    have hlt := lt_of_le_of_ne (orderEmbOfFin_bounds htm (natToMonomial i) hS k).2 hne
    have hsum_lt : ∑ k' : Fin t, β ^ (φ k' : ℕ) < ∑ k' : Fin t, β ^ (m - t + k'.1) :=
      Finset.sum_lt_sum
        (fun k' _ ↦ pow_le_pow_right₀ hβ.le
          (orderEmbOfFin_bounds htm (natToMonomial i) hS k').2)
        ⟨k, Finset.mem_univ k, pow_lt_pow_right₀ hβ hlt⟩
    exact hsum_lt.ne hsum_eq
  refine eq_of_natToMonomial_eq ?_
  ext j
  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin (natToMonomial i) hS, Set.mem_range]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, fun hj ↦ ?_⟩
  · rintro ⟨k, rfl⟩
    rw [hk_eq k]
    omega
  · have hmem : j.1 - (m - t) < t := by omega
    refine ⟨⟨j.1 - (m - t), hmem⟩, Fin.ext ?_⟩
    change (φ ⟨j.1 - (m - t), hmem⟩ : ℕ) = j.1
    rw [hk_eq]
    dsimp
    omega

/-- Minimum polarization weight $\mathrm{PW}_{\min}^{(t)}$ over sub-channels of Hamming weight
$t$ in length $2^m$. -/
def minPW (m t : ℕ) (β : ℝ) : ℝ := (fun _ : ℕ ↦ ∑ j ∈ Finset.range t, β ^ j) m

/-- Definitional formula for `minPW`. -/
theorem minPW_def (m t : ℕ) (β : ℝ) : minPW m t β = ∑ j ∈ Finset.range t, β ^ j := (rfl)

/-- Evaluation formula for `minPW`. -/
@[simp, grind =]
theorem minPW_apply (m t : ℕ) (β : ℝ) : minPW m t β = ∑ j ∈ Finset.range t, β ^ j := (rfl)

/-- Sub-channel index in $\mathcal{S}_t$ with all `1`-bits in the lowest positions
`0, ..., t - 1`. -/
def minPWIndex (m t : ℕ) : Fin (2 ^ m) :=
  monomialEquivFin m (Finset.univ.filter fun j : Fin m ↦ j.1 < t)

/-- Definitional formula for `minPWIndex`. -/
theorem minPWIndex_def (m t : ℕ) :
    minPWIndex m t = monomialEquivFin m (Finset.univ.filter fun j : Fin m ↦ j.1 < t) :=
  (rfl)

/-- Evaluation formula for `minPWIndex`. -/
@[simp, grind =]
theorem minPWIndex_apply (m t : ℕ) :
    minPWIndex m t = monomialEquivFin m (Finset.univ.filter fun j : Fin m ↦ j.1 < t) :=
  (rfl)

/-- For `t ≤ m`, `minPWIndex m t` belongs to `weightSlice m t`. -/
theorem minPWIndex_mem_weightSlice {m t : ℕ} (htm : t ≤ m) :
    minPWIndex m t ∈ weightSlice m t := by
  rw [mem_weightSlice_iff, minPWIndex_apply, monomialEquivFin_apply,
    natToMonomial_monomialToNat,
    ← Finset.card_image_of_injective _ Fin.val_injective, image_val_filter_lt htm,
    Finset.card_range]

/-- For `t ≤ m`, polarization weight of `minPWIndex m t` equals `minPW m t β`. -/
theorem polarizationWeight_minPWIndex {m t : ℕ} (htm : t ≤ m) (β : ℝ) :
    polarizationWeight m β (minPWIndex m t) = minPW m t β := by
  rw [minPWIndex_apply, polarizationWeight_monomialEquivFin,
    ← Finset.sum_image (fun a _ b _ h ↦ Fin.ext h), image_val_filter_lt htm, minPW_apply]

private lemma minPW_eq_sum_fin (m t : ℕ) (β : ℝ) :
    minPW m t β = ∑ k : Fin t, β ^ (k : ℕ) := by
  rw [minPW_apply, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ β ^ k) t]

/-- For `1 < β` and `t ≤ m`, `minPW m t β` lower-bounds `polarizationWeight m β i` for all
`i ∈ weightSlice m t`. -/
theorem minPW_le_polarizationWeight {m t : ℕ} {β : ℝ} (hβ : 1 < β) (htm : t ≤ m)
    {i : Fin (2 ^ m)} (hi : i ∈ weightSlice m t) :
    minPW m t β ≤ polarizationWeight m β i := by
  have hS : (natToMonomial i).card = t := mem_weightSlice_iff.mp hi
  rw [polarizationWeight_eq_sum_natToMonomial,
    sum_orderEmbOfFin (natToMonomial i) hS (fun j : Fin m ↦ β ^ (j : ℕ)),
    minPW_eq_sum_fin m t β]
  exact Finset.sum_le_sum fun k _ ↦
    pow_le_pow_right₀ hβ.le (orderEmbOfFin_bounds htm (natToMonomial i) hS k).1

/-- For `1 < β` and `t ≤ m`, `polarizationWeight m β i = minPW m t β` on `weightSlice m t` if and
only if `i = minPWIndex m t`. -/
theorem polarizationWeight_eq_minPW_iff {m t : ℕ} {β : ℝ} (hβ : 1 < β) (htm : t ≤ m)
    {i : Fin (2 ^ m)} (hi : i ∈ weightSlice m t) :
    polarizationWeight m β i = minPW m t β ↔ i = minPWIndex m t := by
  refine ⟨fun heq ↦ ?_, fun hidx ↦ hidx ▸ polarizationWeight_minPWIndex htm β⟩
  have hS : (natToMonomial i).card = t := mem_weightSlice_iff.mp hi
  let φ : Fin t ↪o Fin m := (natToMonomial i).orderEmbOfFin hS
  have hsum_eq : ∑ k : Fin t, β ^ (k : ℕ) = ∑ k : Fin t, β ^ (φ k : ℕ) := by
    rw [← sum_orderEmbOfFin (natToMonomial i) hS (fun j : Fin m ↦ β ^ (j : ℕ)),
      ← polarizationWeight_eq_sum_natToMonomial, ← minPW_eq_sum_fin m t β, heq]
  have hk_eq : ∀ k : Fin t, (φ k : ℕ) = k.1 := fun k ↦ by
    by_contra hne
    have hlt := lt_of_le_of_ne (orderEmbOfFin_bounds htm (natToMonomial i) hS k).1
      (Ne.symm hne)
    have hsum_lt : ∑ k' : Fin t, β ^ (k' : ℕ) < ∑ k' : Fin t, β ^ (φ k' : ℕ) :=
      Finset.sum_lt_sum
        (fun k' _ ↦ pow_le_pow_right₀ hβ.le
          (orderEmbOfFin_bounds htm (natToMonomial i) hS k').1)
        ⟨k, Finset.mem_univ k, pow_lt_pow_right₀ hβ hlt⟩
    exact hsum_lt.ne hsum_eq
  refine eq_of_natToMonomial_eq ?_
  ext j
  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin (natToMonomial i) hS, Set.mem_range]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext (hk_eq ⟨j.1, hj⟩)⟩⟩
  rintro ⟨k, rfl⟩
  rw [hk_eq k]
  exact k.2

private lemma maxPWIndex_eq_of_sum {m t k : ℕ} (hk : k < 2 ^ m)
    (hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - t ≤ j.1), 2 ^ (j : ℕ) = k) :
    maxPWIndex m t = ⟨k, hk⟩ := by
  ext
  rw [maxPWIndex_apply, monomialEquivFin_apply, monomialToNat_val, hsum]

private lemma minPWIndex_eq_of_sum {m t k : ℕ} (hk : k < 2 ^ m)
    (hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < t), 2 ^ (j : ℕ) = k) :
    minPWIndex m t = ⟨k, hk⟩ := by
  ext
  rw [minPWIndex_apply, monomialEquivFin_apply, monomialToNat_val, hsum]

private lemma pwBeta_lower : (1189 : ℝ) / 1000 < pwBeta :=
  lt_of_pow_lt_pow_left₀ 4 pwBeta_pos.le (by rw [pwBeta_pow_four]; norm_num)

private lemma pwBeta_upper : pwBeta < (119 : ℝ) / 100 :=
  lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by rw [pwBeta_pow_four]; norm_num)

private lemma pwBeta_sq_lower : (1414 : ℝ) / 1000 < pwBeta ^ 2 :=
  lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [← pow_mul, pwBeta_pow_four]; norm_num)

private lemma pwBeta_sq_upper : pwBeta ^ 2 < (1415 : ℝ) / 1000 :=
  lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [← pow_mul, pwBeta_pow_four]; norm_num)

private lemma pwBeta_cube_lower : (1681 : ℝ) / 1000 < pwBeta ^ 3 :=
  lt_of_pow_lt_pow_left₀ 4 (pow_nonneg pwBeta_pos.le 3)
    (by rw [← pow_mul, mul_comm 3 4, pow_mul, pwBeta_pow_four]; norm_num)

private lemma pwBeta_cube_upper : pwBeta ^ 3 < (1682 : ℝ) / 1000 :=
  lt_of_pow_lt_pow_left₀ 4 (by norm_num)
    (by rw [← pow_mul, mul_comm 3 4, pow_mul, pwBeta_pow_four]; norm_num)

/-- Concrete maximum-PW sub-channel index for $m = 8, t = 4$: $240 = 11110000_2$. -/
theorem exampleMaxPWIndex_eight_four : maxPWIndex 8 4 = ⟨240, by omega⟩ :=
  maxPWIndex_eq_of_sum (by omega) (by decide)

/-- Concrete minimum-PW sub-channel index for $m = 8, t = 4$: $15 = 00001111_2$. -/
theorem exampleMinPWIndex_eight_four : minPWIndex 8 4 = ⟨15, by omega⟩ :=
  minPWIndex_eq_of_sum (by omega) (by decide)

private lemma minPW_eight_four_expand :
    minPW 8 4 pwBeta = 1 + pwBeta + pwBeta ^ 2 + pwBeta ^ 3 := by
  rw [minPW_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  ring

/-- For $m = 8, t = 4$ and $\beta = 2^{1/4}$, `maxPW 8 4 pwBeta = 2 * minPW 8 4 pwBeta`. -/
theorem maxPW_eight_four_eq : maxPW 8 4 pwBeta = 2 * minPW 8 4 pwBeta := by
  rw [maxPW_apply, Finset.sum_Ico_eq_sum_range]
  have hsub : 8 - (8 - 4) = 4 := by decide
  rw [hsub, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, minPW_eight_four_expand]
  have h4 : pwBeta ^ (8 - 4 + 0) = 2 := by simpa using pwBeta_pow_four
  have h5 : pwBeta ^ (8 - 4 + 1) = 2 * pwBeta := by
    rw [show 8 - 4 + 1 = 4 + 1 by decide, pow_add, pwBeta_pow_four, pow_one]
  have h6 : pwBeta ^ (8 - 4 + 2) = 2 * pwBeta ^ 2 := by
    rw [show 8 - 4 + 2 = 4 + 2 by decide, pow_add, pwBeta_pow_four]
  have h7 : pwBeta ^ (8 - 4 + 3) = 2 * pwBeta ^ 3 := by
    rw [show 8 - 4 + 3 = 4 + 3 by decide, pow_add, pwBeta_pow_four]
  rw [h4, h5, h6, h7]
  ring

/-- Numerical enclosure `5.28 < minPW 8 4 pwBeta ∧ minPW 8 4 pwBeta < 5.29`. -/
theorem minPW_eight_four_bounds :
    5.28 < minPW 8 4 pwBeta ∧ minPW 8 4 pwBeta < 5.29 := by
  rw [minPW_eight_four_expand]
  constructor <;> linarith [pwBeta_lower, pwBeta_upper, pwBeta_sq_lower, pwBeta_sq_upper,
    pwBeta_cube_lower, pwBeta_cube_upper]

/-- Numerical enclosure `10.56 < maxPW 8 4 pwBeta ∧ maxPW 8 4 pwBeta < 10.58`. -/
theorem maxPW_eight_four_bounds :
    10.56 < maxPW 8 4 pwBeta ∧ maxPW 8 4 pwBeta < 10.58 := by
  rw [maxPW_eight_four_eq]
  obtain ⟨hl, hu⟩ := minPW_eight_four_bounds
  constructor <;> linarith

end SameDegreeDistribution

/-! ### 3. Inter-degree reliability overlap gap and closest sub-channel -/

section OverlapGap

/-- Inter-degree reliability overlap gap
$\Delta^{(t)} = \mathrm{PW}_{\max}^{(t-1)} - \mathrm{PW}_{\min}^{(t)}$ between Hamming weights
$t - 1$ and $t$ in length $2^m$. -/
def pwOverlapGap (m t : ℕ) (β : ℝ) : ℝ := maxPW m (t - 1) β - minPW m t β

/-- Definitional formula for `pwOverlapGap`. -/
theorem pwOverlapGap_def (m t : ℕ) (β : ℝ) :
    pwOverlapGap m t β = maxPW m (t - 1) β - minPW m t β := (rfl)

/-- Evaluation formula for `pwOverlapGap`. -/
@[simp, grind =]
theorem pwOverlapGap_apply (m t : ℕ) (β : ℝ) :
    pwOverlapGap m t β = maxPW m (t - 1) β - minPW m t β := (rfl)

/-- Explicit sum representation of `pwOverlapGap m t β` for `1 ≤ t` and `t ≤ m`. -/
theorem pwOverlapGap_eq_sum {m t : ℕ} (ht : 1 ≤ t) (htm : t ≤ m) (β : ℝ) :
    pwOverlapGap m t β =
      ∑ j ∈ Finset.Ico (m - t + 1) m, β ^ j - ∑ j ∈ Finset.range t, β ^ j := by
  have hsub : m - (t - 1) = m - t + 1 := by omega
  rw [pwOverlapGap_apply, maxPW_apply, minPW_apply, hsub]

/-- For `1 < β`, `2 ≤ t`, and `t ≤ m`, `pwOverlapGap m t β` is strictly increasing in `m`. -/
theorem pwOverlapGap_strictMono_m {m t : ℕ} {β : ℝ} (hβ : 1 < β) (ht : 2 ≤ t)
    (htm : t ≤ m) :
    pwOverlapGap m t β < pwOverlapGap (m + 1) t β := by
  rw [pwOverlapGap_eq_sum (by omega) htm β, pwOverlapGap_eq_sum (by omega) (by omega) β]
  have hsub1 : m + 1 - t + 1 = m - t + 2 := by omega
  rw [hsub1]
  have hbot :
      ∑ j ∈ Finset.Ico (m - t + 1) m, β ^ j =
        β ^ (m - t + 1) + ∑ j ∈ Finset.Ico (m - t + 2) m, β ^ j :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega) (fun j ↦ β ^ j)
  have htop :
      ∑ j ∈ Finset.Ico (m - t + 2) (m + 1), β ^ j =
        (∑ j ∈ Finset.Ico (m - t + 2) m, β ^ j) + β ^ m :=
    Finset.sum_Ico_succ_top (by omega) (fun j ↦ β ^ j)
  have hpow : β ^ (m - t + 1) < β ^ m := pow_lt_pow_right₀ hβ (by omega)
  linarith

/-- Exact step difference `pwOverlapGap m (t + 1) β - pwOverlapGap m t β = β ^ (m - t) - β ^ t`
for `1 ≤ t` and `t + 1 ≤ m`. -/
theorem pwOverlapGap_succ_sub {m t : ℕ} (ht : 1 ≤ t) (htm : t + 1 ≤ m) (β : ℝ) :
    pwOverlapGap m (t + 1) β - pwOverlapGap m t β = β ^ (m - t) - β ^ t := by
  rw [pwOverlapGap_eq_sum (by omega) htm β, pwOverlapGap_eq_sum ht (by omega) β]
  have hsub : m - (t + 1) + 1 = m - t := by omega
  rw [hsub]
  have hbot :
      ∑ j ∈ Finset.Ico (m - t) m, β ^ j =
        β ^ (m - t) + ∑ j ∈ Finset.Ico (m - t + 1) m, β ^ j :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega) (fun j ↦ β ^ j)
  have htop :
      ∑ j ∈ Finset.range (t + 1), β ^ j = (∑ j ∈ Finset.range t, β ^ j) + β ^ t :=
    Finset.sum_range_succ (fun j ↦ β ^ j) t
  linarith

/-- On the upper half `m < 2 * t` (with `t + 1 ≤ m`) and `1 < β`, `pwOverlapGap m t β` is
strictly decreasing in `t`. -/
theorem pwOverlapGap_strictAnti_t {m t : ℕ} {β : ℝ} (hβ : 1 < β) (hm2t : m < 2 * t)
    (htm : t + 1 ≤ m) :
    pwOverlapGap m (t + 1) β < pwOverlapGap m t β := by
  have hdiff := pwOverlapGap_succ_sub (by omega : 1 ≤ t) htm β
  have hpow : β ^ (m - t) < β ^ t := pow_lt_pow_right₀ hβ (by omega)
  linarith

/-- On the lower half `2 * t < m` (with `1 ≤ t`) and `1 < β`, `pwOverlapGap m t β` is strictly
increasing in `t`. -/
theorem pwOverlapGap_strictMono_t {m t : ℕ} {β : ℝ} (hβ : 1 < β) (ht : 1 ≤ t)
    (htm : 2 * t < m) :
    pwOverlapGap m t β < pwOverlapGap m (t + 1) β := by
  have hdiff := pwOverlapGap_succ_sub ht (by omega : t + 1 ≤ m) β
  have hpow : β ^ t < β ^ (m - t) := pow_lt_pow_right₀ hβ (by omega)
  linarith

/-- At the midpoint `m = 2 * t` (with `1 ≤ t`), `pwOverlapGap m (t + 1) β = pwOverlapGap m t β`. -/
theorem pwOverlapGap_succ_eq_of_two_mul {m t : ℕ} (ht : 1 ≤ t) (hm : m = 2 * t) (β : ℝ) :
    pwOverlapGap m (t + 1) β = pwOverlapGap m t β := by
  have hdiff := pwOverlapGap_succ_sub ht (by omega : t + 1 ≤ m) β
  have heq : m - t = t := by omega
  rw [heq, sub_self] at hdiff
  exact sub_eq_zero.mp hdiff

/-- A sub-channel index `k ∈ weightSlice m (t - 1)` minimizing
`|polarizationWeight m β k - minPW m t β|`. -/
noncomputable def closestPrevWeightChannel (m t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m) (β : ℝ) :
    Fin (2 ^ m) :=
  Classical.choose <| Finset.exists_min_image (weightSlice m (t - 1))
    (fun k ↦ |polarizationWeight m β k - minPW m t β|)
    ⟨minPWIndex m (t - 1), minPWIndex_mem_weightSlice
      (Nat.le_of_lt (lt_of_lt_of_le (Nat.sub_lt ht Nat.zero_lt_one) htm))⟩

/-- Definitional formula for `closestPrevWeightChannel`. -/
theorem closestPrevWeightChannel_def (m t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m) (β : ℝ) :
    closestPrevWeightChannel m t ht htm β =
      Classical.choose (Finset.exists_min_image (weightSlice m (t - 1))
        (fun k ↦ |polarizationWeight m β k - minPW m t β|)
        ⟨minPWIndex m (t - 1), minPWIndex_mem_weightSlice
          (Nat.le_of_lt (lt_of_lt_of_le (Nat.sub_lt ht Nat.zero_lt_one) htm))⟩) :=
  (rfl)

/-- `closestPrevWeightChannel m t ht htm β` belongs to `weightSlice m (t - 1)`. -/
theorem closestPrevWeightChannel_mem (m t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m) (β : ℝ) :
    closestPrevWeightChannel m t ht htm β ∈ weightSlice m (t - 1) :=
  (Classical.choose_spec <| Finset.exists_min_image (weightSlice m (t - 1))
    (fun k ↦ |polarizationWeight m β k - minPW m t β|)
    ⟨minPWIndex m (t - 1), minPWIndex_mem_weightSlice
      (Nat.le_of_lt (lt_of_lt_of_le (Nat.sub_lt ht Nat.zero_lt_one) htm))⟩).1

/-- Minimizing property of `closestPrevWeightChannel m t ht htm β` over `weightSlice m (t - 1)`. -/
theorem closestPrevWeightChannel_spec (m t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m) (β : ℝ)
    {j : Fin (2 ^ m)} (hj : j ∈ weightSlice m (t - 1)) :
    |polarizationWeight m β (closestPrevWeightChannel m t ht htm β) - minPW m t β| ≤
      |polarizationWeight m β j - minPW m t β| :=
  (Classical.choose_spec <| Finset.exists_min_image (weightSlice m (t - 1))
    (fun k ↦ |polarizationWeight m β k - minPW m t β|)
    ⟨minPWIndex m (t - 1), minPWIndex_mem_weightSlice
      (Nat.le_of_lt (lt_of_lt_of_le (Nat.sub_lt ht Nat.zero_lt_one) htm))⟩).2 j hj

private lemma pwOverlapGap_five_three_eq :
    pwOverlapGap 5 3 pwBeta = pwBeta ^ 3 + 1 - pwBeta - pwBeta ^ 2 := by
  rw [pwOverlapGap_eq_sum (by decide) (by decide) pwBeta]
  have hsub : 5 - 3 + 1 = 3 := by decide
  rw [hsub, Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide),
    Finset.Ico_self, Finset.sum_empty, zero_add, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pwBeta_pow_four]
  ring

private lemma pwOverlapGap_six_three_eq :
    pwOverlapGap 6 3 pwBeta = 1 + pwBeta - pwBeta ^ 2 := by
  rw [pwOverlapGap_eq_sum (by decide) (by decide) pwBeta]
  have hsub : 6 - 3 + 1 = 4 := by decide
  rw [hsub, Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide),
    Finset.Ico_self, Finset.sum_empty, zero_add, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pwBeta_pow_four, pwBeta_pow_five]
  ring

/-- Positivity of the $m = 5, t = 3$ overlap gap `0 < pwOverlapGap 5 3 pwBeta`. -/
theorem pwOverlapGap_five_three_pos : 0 < pwOverlapGap 5 3 pwBeta := by
  rw [pwOverlapGap_five_three_eq]
  linarith [pwBeta_upper, pwBeta_sq_upper, pwBeta_cube_lower]

/-- Strict growth of the $t = 3$ overlap gap from $m = 5$ to $m = 6$. -/
theorem pwOverlapGap_five_three_lt_six_three :
    pwOverlapGap 5 3 pwBeta < pwOverlapGap 6 3 pwBeta :=
  pwOverlapGap_strictMono_m one_lt_pwBeta (by decide) (by decide)

/-- Numerical enclosure `0.77 < pwOverlapGap 6 3 pwBeta ∧ pwOverlapGap 6 3 pwBeta < 0.78`. -/
theorem pwOverlapGap_six_three_bounds :
    0.77 < pwOverlapGap 6 3 pwBeta ∧ pwOverlapGap 6 3 pwBeta < 0.78 := by
  rw [pwOverlapGap_six_three_eq]
  constructor <;> linarith [pwBeta_lower, pwBeta_upper, pwBeta_sq_lower, pwBeta_sq_upper]

private lemma mem_weightSlice_of_card_filter {m t k : ℕ} (hk : k < 2 ^ m)
    (hcard : (Finset.univ.filter fun j : Fin m ↦ Nat.testBit k j.1).card = t) :
    (⟨k, hk⟩ : Fin (2 ^ m)) ∈ weightSlice m t := by
  rw [mem_weightSlice_iff, natToMonomial_eq_filter]
  exact hcard

/-- Maximum-PW index in $\mathcal{S}_3$ for $m = 6$: $56 = 111000_2$. -/
theorem figMaxPWIndex_six_three : maxPWIndex 6 3 = ⟨56, by omega⟩ :=
  maxPWIndex_eq_of_sum (by omega) (by decide)

/-- Minimum-PW index in $\mathcal{S}_3$ for $m = 6$: $7 = 000111_2$. -/
theorem figMinPWIndex_six_three : minPWIndex 6 3 = ⟨7, by omega⟩ :=
  minPWIndex_eq_of_sum (by omega) (by decide)

/-- Maximum-PW index in $\mathcal{S}_2$ for $m = 6$: $48 = 110000_2$. -/
theorem figMaxPWIndex_six_two : maxPWIndex 6 2 = ⟨48, by omega⟩ :=
  maxPWIndex_eq_of_sum (by omega) (by decide)

/-- Minimum-PW index in $\mathcal{S}_2$ for $m = 6$: $3 = 000011_2$. -/
theorem figMinPWIndex_six_two : minPWIndex 6 2 = ⟨3, by omega⟩ :=
  minPWIndex_eq_of_sum (by omega) (by decide)

/-- Maximum-PW index in $\mathcal{S}_3$ for $m = 5$: $28 = 11100_2$. -/
theorem figMaxPWIndex_five_three : maxPWIndex 5 3 = ⟨28, by omega⟩ :=
  maxPWIndex_eq_of_sum (by omega) (by decide)

/-- Minimum-PW index in $\mathcal{S}_3$ for $m = 5$: $7 = 00111_2$. -/
theorem figMinPWIndex_five_three : minPWIndex 5 3 = ⟨7, by omega⟩ :=
  minPWIndex_eq_of_sum (by omega) (by decide)

/-- Maximum-PW index in $\mathcal{S}_2$ for $m = 5$: $24 = 11000_2$. -/
theorem figMaxPWIndex_five_two : maxPWIndex 5 2 = ⟨24, by omega⟩ :=
  maxPWIndex_eq_of_sum (by omega) (by decide)

/-- Minimum-PW index in $\mathcal{S}_2$ for $m = 5$: $3 = 00011_2$. -/
theorem figMinPWIndex_five_two : minPWIndex 5 2 = ⟨3, by omega⟩ :=
  minPWIndex_eq_of_sum (by omega) (by decide)

/-- Sub-channel $52 = 110100_2$ belongs to $\mathcal{S}_3$ for $m = 6$. -/
theorem figSubchannel_fiftytwo_mem : (⟨52, by omega⟩ : Fin (2 ^ 6)) ∈ weightSlice 6 3 :=
  mem_weightSlice_of_card_filter (by omega) (by decide)

/-- Sub-channel $11 = 001011_2$ belongs to $\mathcal{S}_3$ for $m = 6$. -/
theorem figSubchannel_eleven_mem : (⟨11, by omega⟩ : Fin (2 ^ 6)) ∈ weightSlice 6 3 :=
  mem_weightSlice_of_card_filter (by omega) (by decide)

/-- Sub-channel $40 = 101000_2$ belongs to $\mathcal{S}_2$ for $m = 6$. -/
theorem figSubchannel_forty_mem : (⟨40, by omega⟩ : Fin (2 ^ 6)) ∈ weightSlice 6 2 :=
  mem_weightSlice_of_card_filter (by omega) (by decide)

/-- Sub-channel $5 = 000101_2$ belongs to $\mathcal{S}_2$ for $m = 6$. -/
theorem figSubchannel_five_mem : (⟨5, by omega⟩ : Fin (2 ^ 6)) ∈ weightSlice 6 2 :=
  mem_weightSlice_of_card_filter (by omega) (by decide)

private lemma eq_fin_of_natToMonomial_eq {m k : ℕ} (hk : k < 2 ^ m) {j : Fin (2 ^ m)}
    {S : Finset (Fin m)} (h : natToMonomial j = S)
    (hsum : ∑ x ∈ S, 2 ^ (x : ℕ) = k) : j = ⟨k, hk⟩ := by
  rw [eq_of_natToMonomial_eq h]
  ext
  rw [monomialEquivFin_apply, monomialToNat_val, hsum]

private lemma polarizationWeight_pair_le_sq_add_two {m : ℕ} {j : Fin (2 ^ m)}
    (hj : j ∈ weightSlice m 2) (hx₀ : ∃ x ∈ natToMonomial j, x.1 ≤ 2)
    (hy₄ : ∀ y ∈ natToMonomial j, y.1 ≤ 4) :
    polarizationWeight m pwBeta j ≤ pwBeta ^ 2 + 2 := by
  let S := natToMonomial j
  rcases hx₀ with ⟨x₀, hx₀_mem, hx₀_le⟩
  rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hx₀_mem, mem_weightSlice_iff.mp hj])
    with ⟨y₀, hy₀⟩
  have hy₀_mem : y₀ ∈ S := Finset.erase_subset x₀ S (hy₀ ▸ Finset.mem_singleton_self y₀)
  have hsum : polarizationWeight m pwBeta j = pwBeta ^ (x₀ : ℕ) + pwBeta ^ (y₀ : ℕ) := by
    rw [polarizationWeight_eq_sum_natToMonomial, ← Finset.add_sum_erase S _ hx₀_mem, hy₀,
      Finset.sum_singleton]
  have hx_pow := pow_le_pow_right₀ one_lt_pwBeta.le hx₀_le
  have hy_pow := pow_le_pow_right₀ one_lt_pwBeta.le (hy₄ y₀ hy₀_mem)
  rw [hsum, ← pwBeta_pow_four]
  linarith

private lemma exists_le_two_of_ne_three_four {m : ℕ} (hm : 5 ≤ m) {S : Finset (Fin m)}
    (hS : S.card = 2) (h4 : ∀ x ∈ S, x.1 ≤ 4)
    (hne : S ≠ ({⟨3, by omega⟩, ⟨4, by omega⟩} : Finset (Fin m))) :
    ∃ x ∈ S, x.1 ≤ 2 := by
  by_contra hall
  push Not at hall
  have hsub : S ⊆ ({⟨3, by omega⟩, ⟨4, by omega⟩} : Finset (Fin m)) := by
    intro x hx
    have hx3 := hall x hx
    have hx4 := h4 x hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases (by omega : x.1 = 3 ∨ x.1 = 4) with h3 | h4'
    · exact Or.inl (Fin.ext h3)
    · exact Or.inr (Fin.ext h4')
  have hcard : ({⟨3, by omega⟩, ⟨4, by omega⟩} : Finset (Fin m)).card = 2 :=
    Finset.card_pair (by simp [Fin.ext_iff])
  exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))

private lemma minPW_three_expand (m : ℕ) : minPW m 3 pwBeta = 1 + pwBeta + pwBeta ^ 2 := by
  rw [minPW_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- For $m = 5, t = 3$ and $\beta = 2^{1/4}$, the closest weight-$2$ sub-channel to
`minPWIndex 5 3` is `24 = 11000_2 = maxPWIndex 5 2`. -/
theorem closestPrevWeightChannel_five_three :
    closestPrevWeightChannel 5 3 (by decide) (by decide) pwBeta = ⟨24, by omega⟩ := by
  by_contra hne
  let k := closestPrevWeightChannel 5 3 (by decide) (by decide) pwBeta
  have hmem := closestPrevWeightChannel_mem 5 3 (by decide) (by decide) pwBeta
  have hspec := closestPrevWeightChannel_spec 5 3 (by decide) (by decide) pwBeta
    (figMaxPWIndex_five_two ▸ maxPWIndex_mem_weightSlice (by decide))
  have hne34 : natToMonomial k ≠ ({3, 4} : Finset (Fin 5)) :=
    fun h ↦ hne (eq_fin_of_natToMonomial_eq (by omega) h (by decide))
  have hex := exists_le_two_of_ne_three_four (by decide) (mem_weightSlice_iff.mp hmem)
    (fun y _ ↦ by omega) hne34
  have hk_bound := polarizationWeight_pair_le_sq_add_two hmem hex (fun y _ ↦ by omega)
  have hmin53 := minPW_three_expand 5
  have h1l := pwBeta_lower
  have hk_lt : polarizationWeight 5 pwBeta k < minPW 5 3 pwBeta := by linarith
  have hk_abs : (189 : ℝ) / 1000 < |polarizationWeight 5 pwBeta k - minPW 5 3 pwBeta| := by
    rw [abs_of_neg (sub_neg.mpr hk_lt)]
    linarith
  have h24_eq :
      polarizationWeight 5 pwBeta ⟨24, by omega⟩ - minPW 5 3 pwBeta = pwOverlapGap 5 3 pwBeta := by
    rw [← figMaxPWIndex_five_two, polarizationWeight_maxPWIndex, pwOverlapGap_apply]
  have h24_abs :
      |polarizationWeight 5 pwBeta ⟨24, by omega⟩ - minPW 5 3 pwBeta| < (79 : ℝ) / 1000 := by
    rw [h24_eq, abs_of_pos pwOverlapGap_five_three_pos, pwOverlapGap_five_three_eq]
    linarith [pwBeta_sq_lower, pwBeta_cube_upper]
  linarith

private lemma polarizationWeight_six_two_dist {j : Fin (2 ^ 6)} (hj : j ∈ weightSlice 6 2)
    (hne : j ≠ ⟨34, by omega⟩) :
    (76 : ℝ) / 1000 < |polarizationWeight 6 pwBeta j - minPW 6 3 pwBeta| := by
  let S := natToMonomial j
  have hS : S.card = 2 := mem_weightSlice_iff.mp hj
  have hmin63 := minPW_three_expand 6
  by_cases h5 : (5 : Fin 6) ∈ S
  · rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem h5, hS]) with ⟨y, hy⟩
    have hsum : polarizationWeight 6 pwBeta j = pwBeta ^ (y : ℕ) + 2 * pwBeta := by
      rw [polarizationWeight_eq_sum_natToMonomial, ← Finset.add_sum_erase S _ h5, hy,
        Finset.sum_singleton]
      change pwBeta ^ 5 + pwBeta ^ (y : ℕ) = _
      rw [pwBeta_pow_five]
      ring
    have hy1 : y.1 ≠ 1 := fun hy1_eq ↦ by
      have hSeq : natToMonomial j = ({5, 1} : Finset (Fin 6)) := by
        change S = _
        rw [← Finset.insert_erase h5, hy, (Fin.ext hy1_eq : y = 1)]
      exact hne (eq_fin_of_natToMonomial_eq (by omega) hSeq (by decide))
    rcases lt_trichotomy y.1 1 with hy0 | hy1' | hy2
    · rw [hsum, (by omega : y.1 = 0), pow_zero, hmin63,
        abs_of_neg (by linarith [pwBeta_upper, pwBeta_sq_lower])]
      linarith [pwBeta_upper, pwBeta_sq_lower]
    · exact False.elim (hy1 hy1')
    · have hy_pow := pow_le_pow_right₀ one_lt_pwBeta.le hy2
      rw [abs_of_pos (by linarith [pwBeta_lower])]
      linarith [pwBeta_lower]
  · have hy₄ : ∀ y ∈ S, y.1 ≤ 4 := fun y hy ↦ by
      have hy_lt : y.1 < 6 := y.2
      have hy_ne5 : y.1 ≠ 5 := fun h ↦ h5 ((Fin.ext h : y = 5) ▸ hy)
      omega
    by_cases htop : S = ({3, 4} : Finset (Fin 6))
    · have hsum : polarizationWeight 6 pwBeta j = pwBeta ^ 3 + 2 := by
        rw [polarizationWeight_eq_sum_natToMonomial]
        change ∑ x ∈ S, pwBeta ^ (x : ℕ) = pwBeta ^ 3 + 2
        rw [htop, Finset.sum_pair (by decide : (3 : Fin 6) ≠ 4)]
        change pwBeta ^ 3 + pwBeta ^ 4 = pwBeta ^ 3 + 2
        rw [pwBeta_pow_four]
      rw [abs_of_pos (by linarith [pwBeta_cube_lower, pwBeta_upper, pwBeta_sq_upper])]
      linarith [pwBeta_cube_lower, pwBeta_upper, pwBeta_sq_upper]
    · have hj_le := polarizationWeight_pair_le_sq_add_two hj
        (exists_le_two_of_ne_three_four (by decide) hS hy₄ htop) hy₄
      rw [abs_of_neg (by linarith [pwBeta_lower])]
      linarith [pwBeta_lower]

/-- For $m = 6, t = 3$ and $\beta = 2^{1/4}$, the closest weight-$2$ sub-channel to
`minPWIndex 6 3` is `34 = 100010_2`. -/
theorem closestPrevWeightChannel_six_three :
    closestPrevWeightChannel 6 3 (by decide) (by decide) pwBeta = ⟨34, by omega⟩ := by
  by_contra hne
  let k := closestPrevWeightChannel 6 3 (by decide) (by decide) pwBeta
  have hmem := closestPrevWeightChannel_mem 6 3 (by decide) (by decide) pwBeta
  have h34_mem : (⟨34, by omega⟩ : Fin (2 ^ 6)) ∈ weightSlice 6 2 :=
    mem_weightSlice_of_card_filter (by omega) (by decide)
  have hspec := closestPrevWeightChannel_spec 6 3 (by decide) (by decide) pwBeta h34_mem
  have hk_dist := polarizationWeight_six_two_dist hmem hne
  have h34_S :
      natToMonomial (⟨34, by omega⟩ : Fin (2 ^ 6)) = ({1, 5} : Finset (Fin 6)) := by
    rw [natToMonomial_eq_filter]
    decide
  have h34_pw : polarizationWeight 6 pwBeta ⟨34, by omega⟩ = 3 * pwBeta := by
    rw [polarizationWeight_eq_sum_natToMonomial, h34_S,
      Finset.sum_pair (by decide : (1 : Fin 6) ≠ 5)]
    change pwBeta ^ 1 + pwBeta ^ 5 = 3 * pwBeta
    rw [pow_one, pwBeta_pow_five]
    ring
  have h34_sq :
      minPW 6 3 pwBeta - polarizationWeight 6 pwBeta ⟨34, by omega⟩ = (pwBeta - 1) ^ 2 := by
    rw [minPW_three_expand 6, h34_pw]
    ring
  have h34_pos : 0 < minPW 6 3 pwBeta - polarizationWeight 6 pwBeta ⟨34, by omega⟩ := by
    rw [h34_sq]
    exact sq_pos_of_pos (sub_pos.mpr one_lt_pwBeta)
  have h34_abs :
      |polarizationWeight 6 pwBeta ⟨34, by omega⟩ - minPW 6 3 pwBeta| < (38 : ℝ) / 1000 := by
    rw [abs_sub_comm, abs_of_pos h34_pos]
    linarith [pwBeta_lower, pwBeta_sq_upper]
  linarith

end OverlapGap

/-! ### 4. Complementary weight symmetry -/

section ComplementarySymmetry

/-- Bitwise complement $\bar{i} = 2^m - 1 - i$ of a sub-channel index $i \in \mathrm{Fin}(2^m)$. -/
def bitComplement (m : ℕ) (i : Fin (2 ^ m)) : Fin (2 ^ m) :=
  ⟨2 ^ m - 1 - i.1, by
    have hi : i.1 < 2 ^ m := i.2
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega⟩

/-- Definitional formula for `bitComplement`. -/
theorem bitComplement_def (m : ℕ) (i : Fin (2 ^ m)) :
    bitComplement m i = ⟨2 ^ m - 1 - i.1, (bitComplement m i).2⟩ := (rfl)

/-- Underlying natural-number formula `(bitComplement m i).1 = 2 ^ m - 1 - i.1`. -/
@[simp, grind =]
theorem bitComplement_val (m : ℕ) (i : Fin (2 ^ m)) :
    (bitComplement m i).1 = 2 ^ m - 1 - i.1 := (rfl)

/-- Bridge between `bitComplement` and `InformationTheory.subchannelIndex`. -/
theorem bitComplement_eq_subchannelIndex (m : ℕ) (i : Fin (2 ^ m)) :
    bitComplement m i = subchannelIndex (natToMonomial i) := by
  ext
  rw [bitComplement_val, subchannelIndex_val, monomialToNat_natToMonomial]

/-- Bridge expressing `InformationTheory.subchannelIndex S` as
`bitComplement m (InformationTheory.monomialEquivFin m S)`. -/
theorem subchannelIndex_eq_bitComplement (m : ℕ) (S : Finset (Fin m)) :
    subchannelIndex S = bitComplement m (monomialEquivFin m S) := by
  rw [bitComplement_eq_subchannelIndex, monomialEquivFin_apply,
    natToMonomial_monomialToNat]

/-- Monomial support of `bitComplement m i` is `Finset.univ \ InformationTheory.natToMonomial i`. -/
theorem natToMonomial_bitComplement (m : ℕ) (i : Fin (2 ^ m)) :
    natToMonomial (bitComplement m i) = Finset.univ \ natToMonomial i := by
  rw [bitComplement_eq_subchannelIndex, subchannelIndex_def,
    monomialEquivFin_apply, natToMonomial_monomialToNat]

/-- Bitwise complementation `bitComplement m` is an involution. -/
theorem bitComplement_involutive (m : ℕ) : Function.Involutive (bitComplement m) := by
  intro i
  simpa [bitComplement_eq_subchannelIndex] using subchannelIndex_involutive i

/-- Simplification of `bitComplement m (bitComplement m i)`. -/
@[simp]
theorem bitComplement_bitComplement (m : ℕ) (i : Fin (2 ^ m)) :
    bitComplement m (bitComplement m i) = i := bitComplement_involutive m i

/-- For `t ≤ m`, `bitComplement m i` has Hamming weight `m - t` if and only if `i` has Hamming
weight `t`. -/
theorem mem_weightSlice_bitComplement {m t : ℕ} (htm : t ≤ m) (i : Fin (2 ^ m)) :
    bitComplement m i ∈ weightSlice m (m - t) ↔ i ∈ weightSlice m t := by
  rw [mem_weightSlice_iff, mem_weightSlice_iff, natToMonomial_bitComplement,
    Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hle : (natToMonomial i).card ≤ m := by
    simpa using Finset.card_le_univ (natToMonomial i)
  omega

/-- Geometric series sum $S_m = \sum_{j=0}^{m-1} \beta^j$ of full polarization weights. -/
def pwGeomSum (m : ℕ) (β : ℝ) : ℝ := ∑ j ∈ Finset.range m, β ^ j

/-- Definitional formula for `pwGeomSum`. -/
theorem pwGeomSum_def (m : ℕ) (β : ℝ) : pwGeomSum m β = ∑ j ∈ Finset.range m, β ^ j := (rfl)

/-- Evaluation formula for `pwGeomSum`. -/
@[simp, grind =]
theorem pwGeomSum_apply (m : ℕ) (β : ℝ) : pwGeomSum m β = ∑ j ∈ Finset.range m, β ^ j := (rfl)

/-- Telescoping identity `(β - 1) * pwGeomSum m β = β ^ m - 1`. -/
theorem mul_pwGeomSum (m : ℕ) (β : ℝ) : (β - 1) * pwGeomSum m β = β ^ m - 1 := by
  rw [pwGeomSum_apply, mul_comm]
  exact geom_sum_mul β m

/-- Closed-form geometric series identity `pwGeomSum m β = (β ^ m - 1) / (β - 1)` for `β ≠ 1`. -/
theorem pwGeomSum_eq_div {m : ℕ} {β : ℝ} (hβ : β ≠ 1) :
    pwGeomSum m β = (β ^ m - 1) / (β - 1) :=
  geom_sum_eq hβ m

/-- Complementary polarization weight identity
$\mathrm{PW}(\bar{i}) = S_m - \mathrm{PW}(i)$. -/
theorem polarizationWeight_bitComplement (m : ℕ) (β : ℝ) (i : Fin (2 ^ m)) :
    polarizationWeight m β (bitComplement m i) = pwGeomSum m β - polarizationWeight m β i := by
  rw [polarizationWeight_eq_sum_natToMonomial, polarizationWeight_eq_sum_natToMonomial,
    natToMonomial_bitComplement, eq_sub_iff_add_eq,
    Finset.sum_sdiff (Finset.subset_univ (natToMonomial i)), pwGeomSum_apply,
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ β ^ j) m]

/-- Midpoint reflection symmetry of `polarizationWeight` around `pwGeomSum m β / 2`. -/
theorem polarizationWeight_bitComplement_midpoint (m : ℕ) (β : ℝ) (i : Fin (2 ^ m)) :
    polarizationWeight m β (bitComplement m i) - pwGeomSum m β / 2 =
      -(polarizationWeight m β i - pwGeomSum m β / 2) := by
  rw [polarizationWeight_bitComplement]
  ring

/-- For `t ≤ m`, bitwise complement sends `minPWIndex m t` to `maxPWIndex m (m - t)`. -/
theorem bitComplement_minPWIndex {m t : ℕ} (htm : t ≤ m) :
    bitComplement m (minPWIndex m t) = maxPWIndex m (m - t) := by
  apply (monomialEquivFin m).symm.injective
  rw [monomialEquivFin_symm_apply, monomialEquivFin_symm_apply,
    natToMonomial_bitComplement, minPWIndex_apply, maxPWIndex_apply,
    monomialEquivFin_apply, monomialEquivFin_apply,
    natToMonomial_monomialToNat, natToMonomial_monomialToNat]
  ext j
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- For `t ≤ m`, bitwise complement sends `maxPWIndex m t` to `minPWIndex m (m - t)`. -/
theorem bitComplement_maxPWIndex {m t : ℕ} (htm : t ≤ m) :
    bitComplement m (maxPWIndex m t) = minPWIndex m (m - t) := by
  have h := congrArg (bitComplement m) (bitComplement_minPWIndex (Nat.sub_le m t))
  rw [bitComplement_bitComplement, Nat.sub_sub_self htm] at h
  exact h.symm

/-- For `t ≤ m`, `maxPW m (m - t) β = pwGeomSum m β - minPW m t β`. -/
theorem maxPW_compl_eq {m t : ℕ} (htm : t ≤ m) (β : ℝ) :
    maxPW m (m - t) β = pwGeomSum m β - minPW m t β := by
  rw [← polarizationWeight_maxPWIndex, ← bitComplement_minPWIndex htm,
    polarizationWeight_bitComplement, polarizationWeight_minPWIndex htm]

/-- Complementary symmetry of the overlap gap: `pwOverlapGap m (m + 1 - t) β = pwOverlapGap m t β`
for `1 ≤ t` and `t ≤ m`. -/
theorem pwOverlapGap_symm {m t : ℕ} (ht : 1 ≤ t) (htm : t ≤ m) (β : ℝ) :
    pwOverlapGap m (m + 1 - t) β = pwOverlapGap m t β := by
  rw [pwOverlapGap_apply, pwOverlapGap_apply]
  have h1 : m + 1 - t - 1 = m - t := by omega
  have h2 : m - (m + 1 - t) = t - 1 := by omega
  have hmin : minPW m (m + 1 - t) β = pwGeomSum m β - maxPW m (t - 1) β := by
    have hcomp := maxPW_compl_eq (by omega : m + 1 - t ≤ m) β
    rw [h2] at hcomp
    linarith
  rw [h1, maxPW_compl_eq htm β, hmin]
  ring

end ComplementarySymmetry

end Papers.arxiv_2506_15467
