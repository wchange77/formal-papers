module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Tsur, Carol Xuan Long, Claudio Mayrink
   Verdun, Hsiang Hsu, Chen-Fu Chen, Haim Permuter, Sajani Vithana, Flavio P. Calmon,
   "HeavyWater and SimplexWater: Distortion-Free LLM Watermarks for Low-Entropy Next-Token
   Predictions", arXiv:2506.06409 (v1), https://arxiv.org/abs/2506.06409v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.PlotkinGriesmer
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2506_06409.Defs
public import Papers.arxiv_2506_06409.SpikeReduction

/-!
# Binary Score Detection Gaps and the Plotkin Converse Bound

This module establishes the exact two-token optimal-transport detection gap for binary score
functions $f : \mathcal{X} \times \mathcal{S} \to \{0, 1\}$, together with the repaired
characterizations corresponding to Proposition 1 (`prop:simplified_HD`) and Theorem 1
(`thm:converse_upperbound_binary`) of Tsur et al., `arXiv:2506.06409v1`.

For distinct tokens $i \neq j$ and disagreement counts
$m_+^{i,j} = |\{s : f(i, s) = 1 \wedge f(j, s) = 0\}|$ and
$m_-^{i,j} = |\{s : f(i, s) = 0 \wedge f(j, s) = 1\}|$ over $|\mathcal{S}| = k$, the exact
detection gap at the two-token spike distribution $p^{\lambda}_{i,j}$ ($\lambda \in [0, 1]$) is
$$\Psi_f(p^{\lambda}_{i,j}) = \min\!\Bigl(
  \frac{(1 - \lambda) m_+^{i,j} + \lambda m_-^{i,j}}{k},\;
  \lambda\!\left(1 - \frac{m_+^{i,j} - m_-^{i,j}}{k}\right),\;
  (1 - \lambda)\!\left(1 + \frac{m_+^{i,j} - m_-^{i,j}}{k}\right)\Bigr).$$
Symmetrizing over $(i, j)$ and $(j, i)$ and applying the Plotkin bound
(`TauCeti.plotkin_mul_sub_one_le`) yields the universal upper bound
$$D_{\mathrm{gap}}(m, k, \lambda, \mathcal{F}_{\mathsf{bin}})
  \le \min\!\left(\frac{m}{4(m - 1)},\, 1 - \lambda\right)$$
for all $\lambda \in [1/2, 1]$, recovering the exact bound
$\frac{m(1 - \lambda)}{2(m - 1)}$ at $\lambda = 1/2$.

## Main declarations

- `posDiffCount`, `negDiffCount`, `posDiffCount_swap`,
  `posDiffCount_add_negDiffCount_eq_hammingDist`, `posDiffCount_add_negDiffCount_le_card`:
  directed binary disagreement counts and their relation to `hammingDist`.
- `binaryPairGap`, `detectionGapAt_spike_binary`: exact closed-form evaluation of
  $\Psi_f(p^{\lambda}_{i,j})$ for all $\lambda \in [0, 1]$.
- `worstCaseDetectionGap_binary_eq`, `le_worstCaseDetectionGap_binary_iff`,
  `worstCaseDetectionGap_binary_le`, `detectionGapAt_spike_binary_of_balanced`,
  `detectionGapAt_spike_binary_half_of_le`:
  repaired Proposition 1 (`prop:simplified_HD`) and its balanced / $\lambda = 1/2$ cases.
- `min_detectionGapAt_spike_binary_le`, `exists_pair_hammingDist_le_plotkin`,
  `maxBinaryDetectionGap_le`, `maxBinaryDetectionGap_half_le`:
  Plotkin converse and repaired Theorem 1 (`thm:converse_upperbound_binary`).

## Source correspondence

- `neurips_2025.tex` Section 3 (`sec:binary`): Proposition 1 (`prop:simplified_HD`,
  lines 950–957) and Theorem 1 (`thm:converse_upperbound_binary`, lines 976–981).
- `appendix.tex` Section B.1 (`app:prop_HD`, lines 266–358) and Section B.2
  (`apdx:proof_thm_1`, lines 364–378).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2506_06409/ErrataCounterexamples.lean`
for the boundary refinements to Proposition 1, Theorem 1 ($\lambda > 1/2$), and Appendix B.1.1
Edge Cases 1 and 2.
-/

@[expose] public section

namespace Papers.arxiv_2506_06409

open scoped BigOperators ENNReal NNReal
open TauCeti

/-! ### Directed disagreement counts for binary scores -/

section DiffCounts

variable {ι κ : Type*} [Fintype κ]

/-- Number of side-information symbols `s` with `f i s = true` and `f j s = false`, denoted
$m_+^{i,j}$ in `appendix.tex:296`. -/
def posDiffCount (f : ι → κ → Bool) (i j : ι) : ℕ :=
  (Finset.univ.filter fun s ↦ f i s = true ∧ f j s = false).card

lemma posDiffCount_def (f : ι → κ → Bool) (i j : ι) :
    posDiffCount f i j = (Finset.univ.filter fun s ↦ f i s = true ∧ f j s = false).card := rfl

/-- Number of side-information symbols `s` with `f i s = false` and `f j s = true`, denoted
$m_-^{i,j}$ in `appendix.tex:296`. -/
def negDiffCount (f : ι → κ → Bool) (i j : ι) : ℕ :=
  (Finset.univ.filter fun s ↦ f i s = false ∧ f j s = true).card

lemma negDiffCount_def (f : ι → κ → Bool) (i j : ι) :
    negDiffCount f i j = (Finset.univ.filter fun s ↦ f i s = false ∧ f j s = true).card := rfl

lemma posDiffCount_swap (f : ι → κ → Bool) (i j : ι) :
    posDiffCount f j i = negDiffCount f i j := by
  simp only [posDiffCount_def, negDiffCount_def, and_comm]

lemma negDiffCount_swap (f : ι → κ → Bool) (i j : ι) :
    negDiffCount f j i = posDiffCount f i j :=
  (posDiffCount_swap f j i).symm

/-- The positive and negative disagreement counts sum to the Hamming distance `hammingDist`. -/
theorem posDiffCount_add_negDiffCount_eq_hammingDist (f : ι → κ → Bool) (i j : ι) :
    posDiffCount f i j + negDiffCount f i j = hammingDist (f i) (f j) := by
  classical
  rw [posDiffCount_def, negDiffCount_def, hammingDist]
  have hdisj :
      Disjoint (Finset.univ.filter fun s : κ ↦ f i s = true ∧ f j s = false)
        (Finset.univ.filter fun s : κ ↦ f i s = false ∧ f j s = true) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    have h1 := (Finset.mem_filter.mp hs1).2.1
    have h2 := (Finset.mem_filter.mp hs2).2.1
    rw [h1] at h2
    exact Bool.noConfusion h2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext s
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  cases f i s <;> cases f j s <;> simp

lemma posDiffCount_add_negDiffCount_le_card (f : ι → κ → Bool) (i j : ι) :
    posDiffCount f i j + negDiffCount f i j ≤ Fintype.card κ := by
  rw [posDiffCount_add_negDiffCount_eq_hammingDist]
  exact hammingDist_le_card_fintype

end DiffCounts

/-! ### Exact two-token binary detection gap -/

/-- Exact two-token optimal-transport detection gap for a binary score with directed disagreement
counts `mPlus` and `mMinus`, shared-randomness cardinality `k`, and spike weight `lam`. -/
noncomputable def binaryPairGap (mPlus mMinus k : ℕ) (lam : ℝ) : ℝ :=
  min (((1 - lam) * mPlus + lam * mMinus) / k)
    (min (lam * (1 - ((mPlus : ℝ) - mMinus) / k))
      ((1 - lam) * (1 + ((mPlus : ℝ) - mMinus) / k)))

lemma binaryPairGap_def (mPlus mMinus k : ℕ) (lam : ℝ) :
    binaryPairGap mPlus mMinus k lam =
      min (((1 - lam) * mPlus + lam * mMinus) / k)
        (min (lam * (1 - ((mPlus : ℝ) - mMinus) / k))
          ((1 - lam) * (1 + ((mPlus : ℝ) - mMinus) / k))) := rfl

section BinarySpikeGap

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]

private lemma sum_eq_add_of_eq_zero_ne {i j : ι} (hij : i ≠ j) {g : ι → ℝ}
    (hzero : ∀ x : ι, x ≠ i → x ≠ j → g x = 0) :
    ∑ x : ι, g x = g i + g j := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hj_mem : j ∈ (Finset.univ : Finset ι).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ hj_mem]
  have hrest : ∑ x ∈ ((Finset.univ : Finset ι).erase i).erase j, g x = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    exact hzero x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1
  rw [hrest, add_zero]

private lemma spike_col_sum {i j : ι} (hij : i ≠ j) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (A : TransportMatrix (spikeDist i j hij lam h0 h1) (PMF.uniformFintype κ)) (s : κ) :
    A.toRealFun (i, s) + A.toRealFun (j, s) = (Fintype.card κ : ℝ)⁻¹ := by
  have hs := A.sum_toRealFun_col s
  rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast] at hs
  rw [sum_eq_add_of_eq_zero_ne hij] at hs
  · exact hs
  · intro x hxi hxj
    have hle := le_toReal_fst_of_mem_realPlans A.toRealFun_mem_realPlans (x, s)
    rw [spikeDist_toReal_of_ne i j hij lam h0 h1 hxi hxj] at hle
    exact le_antisymm hle (A.toRealFun_nonneg (x, s))

private lemma couplingGap_spike_binary_eq (f : ι → κ → Bool) {i j : ι} (hij : i ≠ j)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (A : TransportMatrix (spikeDist i j hij lam h0 h1) (PMF.uniformFintype κ)) :
    let Spos := Finset.univ.filter fun s : κ ↦ f i s = true ∧ f j s = false
    let Sneg := Finset.univ.filter fun s : κ ↦ f i s = false ∧ f j s = true
    couplingGap (boolScore f) A =
      (∑ s ∈ Spos, A.toRealFun (i, s)) - (∑ s ∈ Sneg, A.toRealFun (i, s)) -
        lam * ((posDiffCount f i j : ℝ) - negDiffCount f i j) / Fintype.card κ := by
  classical
  set k : ℝ := (Fintype.card κ : ℝ)
  have hzero : ∀ x : ι, x ≠ i → x ≠ j → ∀ s : κ, A.toRealFun (x, s) = 0 := by
    intro x hxi hxj s
    have hle := le_toReal_fst_of_mem_realPlans A.toRealFun_mem_realPlans (x, s)
    rw [spikeDist_toReal_of_ne i j hij lam h0 h1 hxi hxj] at hle
    exact le_antisymm hle (A.toRealFun_nonneg (x, s))
  have hq_val : ∀ s : κ, (PMF.uniformFintype κ s).toReal = k⁻¹ := fun s ↦ by
    simp [k, PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hscore : scoreExp (boolScore f) A =
      ∑ s : κ, (boolScore f i s * A.toRealFun (i, s) +
        boolScore f j s * A.toRealFun (j, s)) := by
    rw [scoreExp_eq_sum, sum_eq_add_of_eq_zero_ne hij, Finset.sum_add_distrib]
    intro x hxi hxj
    exact Finset.sum_eq_zero fun s _ ↦ by rw [hzero x hxi hxj s, mul_zero]
  have hindep : indepScoreExp (boolScore f) (spikeDist i j hij lam h0 h1)
      (PMF.uniformFintype κ) =
      ∑ s : κ, (boolScore f i s * (lam * k⁻¹) + boolScore f j s * ((1 - lam) * k⁻¹)) := by
    rw [indepScoreExp_eq_sum, sum_eq_add_of_eq_zero_ne hij, Finset.sum_add_distrib]
    · congr 1
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [spikeDist_toReal_left, hq_val s]
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [spikeDist_toReal_right, hq_val s]
    · intro x hxi hxj
      exact Finset.sum_eq_zero fun s _ ↦ by
        rw [spikeDist_toReal_of_ne i j hij lam h0 h1 hxi hxj, zero_mul, mul_zero]
  have hgap_sum : couplingGap (boolScore f) A =
      ∑ s : κ, (A.toRealFun (i, s) - lam * k⁻¹) * (boolScore f i s - boolScore f j s) := by
    rw [couplingGap_def, hscore, hindep, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hjs : A.toRealFun (j, s) = k⁻¹ - A.toRealFun (i, s) := by
      linarith [spike_col_sum hij h0 h1 A s]
    rw [hjs]
    ring
  dsimp only
  set Spos := Finset.univ.filter fun s : κ ↦ f i s = true ∧ f j s = false
  set Sneg := Finset.univ.filter fun s : κ ↦ f i s = false ∧ f j s = true
  have hterm : ∀ s : κ,
      (A.toRealFun (i, s) - lam * k⁻¹) * (boolScore f i s - boolScore f j s) =
        (if s ∈ Spos then A.toRealFun (i, s) - lam * k⁻¹ else 0) -
          (if s ∈ Sneg then A.toRealFun (i, s) - lam * k⁻¹ else 0) := by
    intro s
    simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and, boolScore_apply]
    cases f i s <;> cases f j s <;> simp
  rw [hgap_sum]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  change (∑ s ∈ Spos, A.toRealFun (i, s)) - (posDiffCount f i j : ℝ) * (lam * k⁻¹) -
      ((∑ s ∈ Sneg, A.toRealFun (i, s)) - (negDiffCount f i j : ℝ) * (lam * k⁻¹)) =
    (∑ s ∈ Spos, A.toRealFun (i, s)) - (∑ s ∈ Sneg, A.toRealFun (i, s)) -
      lam * ((posDiffCount f i j : ℝ) - negDiffCount f i j) / k
  rw [div_eq_mul_inv]
  ring

private noncomputable def spikeTransportOfFn {i j : ι} (hij : i ≠ j) {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (b : κ → ℝ) (hb0 : ∀ s, 0 ≤ b s)
    (hb_le : ∀ s, b s ≤ (Fintype.card κ : ℝ)⁻¹) (hb_sum : ∑ s : κ, b s = lam) :
    TransportMatrix (spikeDist i j hij lam h0 h1) (PMF.uniformFintype κ) := by
  classical
  set k : ℝ := (Fintype.card κ : ℝ)
  have hk_ne : k ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let g : ι × κ → ℝ := fun z ↦
    if z.1 = i then b z.2 else if z.1 = j then k⁻¹ - b z.2 else 0
  refine TransportMatrix.ofRealFun (f := g) ⟨?_, ?_, ?_⟩
  · rintro ⟨x, s⟩
    simp only [g]
    split_ifs
    · exact hb0 s
    · exact sub_nonneg.mpr (hb_le s)
    · exact le_rfl
  · intro x
    by_cases hxi : x = i
    · subst hxi
      simp only [g, ↓reduceIte, spikeDist_toReal_left, hb_sum]
    · by_cases hxj : x = j
      · subst hxj
        simp only [g, hxi, ↓reduceIte, spikeDist_toReal_right, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hb_sum]
        change k * k⁻¹ - lam = 1 - lam
        rw [mul_inv_cancel₀ hk_ne]
      · simp only [g, hxi, hxj, ↓reduceIte, Finset.sum_const_zero,
          spikeDist_toReal_of_ne i j hij lam h0 h1 hxi hxj]
  · intro s
    rw [sum_eq_add_of_eq_zero_ne hij (g := fun x ↦ g (x, s))]
    · simp only [g, ↓reduceIte, hij.symm, PMF.uniformFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
      change b s + (k⁻¹ - b s) = k⁻¹
      ring
    · intro x hxi hxj
      simp [g, hxi, hxj]

private lemma spikeTransportOfFn_sum_left {i j : ι} (hij : i ≠ j) {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (b : κ → ℝ) (hb0 : ∀ s, 0 ≤ b s)
    (hb_le : ∀ s, b s ≤ (Fintype.card κ : ℝ)⁻¹) (hb_sum : ∑ s : κ, b s = lam)
    (S : Finset κ) :
    ∑ s ∈ S, (spikeTransportOfFn hij h0 h1 b hb0 hb_le hb_sum).toRealFun (i, s) =
      ∑ s ∈ S, b s := by
  classical
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [spikeTransportOfFn, hb0 s]

/-- Exact closed-form evaluation of the optimal-transport detection gap $\Psi_f(p^{\lambda}_{i,j})$
for any binary score function `f`, distinct tokens `i ≠ j`, and $\lambda \in [0, 1]$
(`appendix.tex:266-358`, repairing the edge-case omission in Appendix B.1.1). -/
theorem detectionGapAt_spike_binary (f : ι → κ → Bool) {i j : ι} (hij : i ≠ j)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    detectionGapAt (boolScore f) (spikeDist i j hij lam h0 h1) =
      binaryPairGap (posDiffCount f i j) (negDiffCount f i j) (Fintype.card κ) lam := by
  classical
  set Spos := Finset.univ.filter fun s : κ ↦ f i s = true ∧ f j s = false
  set Sneg := Finset.univ.filter fun s : κ ↦ f i s = false ∧ f j s = true
  set mP : ℝ := (posDiffCount f i j : ℝ)
  set mN : ℝ := (negDiffCount f i j : ℝ)
  set k : ℝ := (Fintype.card κ : ℝ)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr Fintype.card_pos
  have hk_ne : k ≠ 0 := hk_pos.ne'
  have hSpos_card : (Spos.card : ℝ) = mP := rfl
  have hSneg_card : (Sneg.card : ℝ) = mN := rfl
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    have h1' := (Finset.mem_filter.mp hs1).2.1
    have h2' := (Finset.mem_filter.mp hs2).2.1
    rw [h1'] at h2'
    exact Bool.noConfusion h2'
  apply le_antisymm
  · rw [detectionGapAt_le_iff]
    intro A
    have hgap := couplingGap_spike_binary_eq f hij h0 h1 A
    dsimp only at hgap
    have hBpos_le_card : ∑ s ∈ Spos, A.toRealFun (i, s) ≤ mP / k := by
      calc ∑ s ∈ Spos, A.toRealFun (i, s)
          ≤ ∑ _s ∈ Spos, k⁻¹ := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            have hle := le_toReal_snd_of_mem_realPlans A.toRealFun_mem_realPlans (i, s)
            simpa [k, PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
              using hle
        _ = mP / k := by simp [hSpos_card, div_eq_mul_inv]
    have hBpos_le_lam : ∑ s ∈ Spos, A.toRealFun (i, s) ≤ lam := by
      calc ∑ s ∈ Spos, A.toRealFun (i, s)
          ≤ ∑ s : κ, A.toRealFun (i, s) :=
            Finset.sum_le_univ_sum_of_nonneg fun s ↦ A.toRealFun_nonneg (i, s)
        _ = lam := by rw [A.sum_toRealFun_row i, spikeDist_toReal_left]
    have hBneg_nonneg : 0 ≤ ∑ s ∈ Sneg, A.toRealFun (i, s) :=
      Finset.sum_nonneg fun s _ ↦ A.toRealFun_nonneg (i, s)
    have hC_bound :
        (∑ s ∈ Spos, A.toRealFun (i, s)) - (∑ s ∈ Sneg, A.toRealFun (i, s)) ≤
          1 - lam + (mP - mN) / k := by
      have hCpos : 0 ≤ ∑ s ∈ Spos, A.toRealFun (j, s) :=
        Finset.sum_nonneg fun s _ ↦ A.toRealFun_nonneg (j, s)
      have hCneg : ∑ s ∈ Sneg, A.toRealFun (j, s) ≤ 1 - lam := by
        calc ∑ s ∈ Sneg, A.toRealFun (j, s)
            ≤ ∑ s : κ, A.toRealFun (j, s) :=
              Finset.sum_le_univ_sum_of_nonneg fun s ↦ A.toRealFun_nonneg (j, s)
          _ = 1 - lam := by rw [A.sum_toRealFun_row j, spikeDist_toReal_right]
      have hsum_pos :
          (∑ s ∈ Spos, A.toRealFun (i, s)) + (∑ s ∈ Spos, A.toRealFun (j, s)) = mP / k := by
        rw [← Finset.sum_add_distrib]
        simp_rw [spike_col_sum hij h0 h1 A]
        simp [hSpos_card, k, div_eq_mul_inv]
      have hsum_neg :
          (∑ s ∈ Sneg, A.toRealFun (i, s)) + (∑ s ∈ Sneg, A.toRealFun (j, s)) = mN / k := by
        rw [← Finset.sum_add_distrib]
        simp_rw [spike_col_sum hij h0 h1 A]
        simp [hSneg_card, k, div_eq_mul_inv]
      rw [sub_div]
      linarith
    rw [binaryPairGap_def, hgap]
    refine le_min ?_ (le_min ?_ ?_)
    · have : mP / k - lam * (mP - mN) / k = ((1 - lam) * mP + lam * mN) / k := by
        field_simp; ring
      linarith
    · have : lam - lam * (mP - mN) / k = lam * (1 - (mP - mN) / k) := by
        field_simp
      linarith
    · have : 1 - lam + (mP - mN) / k - lam * (mP - mN) / k =
          (1 - lam) * (1 + (mP - mN) / k) := by
        field_simp; ring
      linarith
  · by_cases hB : k * lam < mP
    · have hmP_pos : 0 < mP := by nlinarith
      let b : κ → ℝ := fun s ↦ if s ∈ Spos then lam / mP else 0
      have hb0 : ∀ s, 0 ≤ b s := fun s ↦ by
        simp only [b]; split_ifs
        · exact div_nonneg h0 hmP_pos.le
        · exact le_rfl
      have hb_le : ∀ s, b s ≤ k⁻¹ := fun s ↦ by
        simp only [b]; split_ifs
        · rw [div_le_iff₀ hmP_pos, inv_mul_eq_div, le_div_iff₀ hk_pos]
          linarith
        · exact inv_nonneg.mpr hk_pos.le
      have hb_sum : ∑ s : κ, b s = lam := by
        simp only [b, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          hSpos_card]
        exact mul_div_cancel₀ lam hmP_pos.ne'
      let A := spikeTransportOfFn hij h0 h1 b hb0 hb_le hb_sum
      have hgap := couplingGap_spike_binary_eq f hij h0 h1 A
      dsimp only at hgap
      rw [spikeTransportOfFn_sum_left, spikeTransportOfFn_sum_left] at hgap
      have hSpos_sum : ∑ s ∈ Spos, b s = lam := by
        simp [b, hSpos_card, mul_div_cancel₀ lam hmP_pos.ne']
      have hSneg_sum : ∑ s ∈ Sneg, b s = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by simp [b, Finset.disjoint_right.mp hdisj hs]
      rw [hSpos_sum, hSneg_sum, sub_zero] at hgap
      have hE2 : lam - lam * (mP - mN) / k = lam * (1 - (mP - mN) / k) := by
        field_simp
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans
        (by rw [← hE2, ← hgap]; exact couplingGap_le_detectionGapAt _ _ A)
    · by_cases hC : k * (1 - lam) < mN
      · have hmN_pos : 0 < mN := by nlinarith
        let b : κ → ℝ := fun s ↦ if s ∈ Sneg then k⁻¹ - (1 - lam) / mN else k⁻¹
        have hb0 : ∀ s, 0 ≤ b s := fun s ↦ by
          simp only [b]; split_ifs
          · rw [sub_nonneg, div_le_iff₀ hmN_pos, inv_mul_eq_div, le_div_iff₀ hk_pos]
            linarith
          · exact inv_nonneg.mpr hk_pos.le
        have hb_le : ∀ s, b s ≤ k⁻¹ := fun s ↦ by
          simp only [b]; split_ifs
          · linarith [div_nonneg (sub_nonneg.mpr h1) hmN_pos.le]
          · exact le_rfl
        have hb_sum : ∑ s : κ, b s = lam := by
          have hterm : ∀ s : κ, b s = k⁻¹ - (if s ∈ Sneg then (1 - lam) / mN else 0) := by
            intro s; simp only [b]; split_ifs <;> ring
          simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hSneg_card]
          change k * k⁻¹ - mN * ((1 - lam) / mN) = lam
          rw [mul_inv_cancel₀ hk_ne, mul_div_cancel₀ (1 - lam) hmN_pos.ne']
          ring
        let A := spikeTransportOfFn hij h0 h1 b hb0 hb_le hb_sum
        have hgap := couplingGap_spike_binary_eq f hij h0 h1 A
        dsimp only at hgap
        rw [spikeTransportOfFn_sum_left, spikeTransportOfFn_sum_left] at hgap
        have hSpos_sum : ∑ s ∈ Spos, b s = mP / k := by
          calc ∑ s ∈ Spos, b s = ∑ _s ∈ Spos, k⁻¹ :=
                Finset.sum_congr rfl fun s hs ↦ by simp [b, Finset.disjoint_left.mp hdisj hs]
            _ = mP / k := by simp [hSpos_card, div_eq_mul_inv]
        have hSneg_sum : ∑ s ∈ Sneg, b s = mN / k - (1 - lam) := by
          calc ∑ s ∈ Sneg, b s = ∑ _s ∈ Sneg, (k⁻¹ - (1 - lam) / mN) :=
                Finset.sum_congr rfl fun s hs ↦ by simp [b, hs]
            _ = mN / k - (1 - lam) := by
                simp only [Finset.sum_const, nsmul_eq_mul, hSneg_card, mul_sub]
                rw [mul_div_cancel₀ (1 - lam) hmN_pos.ne', div_eq_mul_inv]
        rw [hSpos_sum, hSneg_sum] at hgap
        have hE3 : mP / k - (mN / k - (1 - lam)) - lam * (mP - mN) / k =
            (1 - lam) * (1 + (mP - mN) / k) := by
          field_simp; ring
        exact ((min_le_right _ _).trans (min_le_right _ _)).trans
          (by rw [← hE3, ← hgap]; exact couplingGap_le_detectionGapAt _ _ A)
      · push Not at hB hC
        set Szero := Finset.univ \ (Spos ∪ Sneg)
        have hSzero_card : (Szero.card : ℝ) = k - mP - mN := by
          have hle : (Spos ∪ Sneg).card ≤ (Finset.univ : Finset κ).card :=
            Finset.card_le_card (Finset.subset_univ _)
          have hcard : Szero.card = Fintype.card κ - (Spos.card + Sneg.card) := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
              Finset.card_union_of_disjoint hdisj]
          have hle' : Spos.card + Sneg.card ≤ Fintype.card κ := by
            rwa [Finset.card_union_of_disjoint hdisj, Finset.card_univ] at hle
          rw [hcard, Nat.cast_sub hle', Nat.cast_add]
          linarith
        let t : ℝ := if Szero.card = 0 then 0 else (lam - mP / k) / (Szero.card : ℝ)
        have ht0 : 0 ≤ t := by
          simp only [t]; split_ifs with hz
          · exact le_rfl
          · have hpos : (0 : ℝ) < Szero.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
            refine div_nonneg ?_ hpos.le
            rw [sub_nonneg, div_le_iff₀ hk_pos]
            linarith
        have ht_le : t ≤ k⁻¹ := by
          simp only [t]; split_ifs with hz
          · exact inv_nonneg.mpr hk_pos.le
          · have hpos : (0 : ℝ) < Szero.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
            rw [div_le_iff₀ hpos, inv_mul_eq_div, sub_le_iff_le_add, ← add_div,
              le_div_iff₀ hk_pos, hSzero_card]
            linarith
        let b : κ → ℝ := fun s ↦ if s ∈ Spos then k⁻¹ else if s ∈ Sneg then 0 else t
        have hb0 : ∀ s, 0 ≤ b s := fun s ↦ by
          simp only [b]; split_ifs
          · exact inv_nonneg.mpr hk_pos.le
          · exact le_rfl
          · exact ht0
        have hb_le : ∀ s, b s ≤ k⁻¹ := fun s ↦ by
          simp only [b]; split_ifs
          · exact le_rfl
          · exact inv_nonneg.mpr hk_pos.le
          · exact ht_le
        have h1s : ∑ s ∈ Spos, b s = mP / k := by
          calc ∑ s ∈ Spos, b s = ∑ _s ∈ Spos, k⁻¹ :=
                Finset.sum_congr rfl fun s hs ↦ by simp [b, hs]
            _ = mP / k := by simp [hSpos_card, div_eq_mul_inv]
        have h2s : ∑ s ∈ Sneg, b s = 0 :=
          Finset.sum_eq_zero fun s hs ↦ by simp [b, Finset.disjoint_right.mp hdisj hs, hs]
        have hb_sum : ∑ s : κ, b s = lam := by
          have hunion : Spos ∪ Sneg ∪ Szero = Finset.univ := by
            simp [Szero, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
          rw [← hunion, Finset.sum_union disjoint_sdiff_self_right, Finset.sum_union hdisj,
            h1s, h2s, add_zero]
          have h3s : ∑ s ∈ Szero, b s = (Szero.card : ℝ) * t := by
            calc ∑ s ∈ Szero, b s = ∑ _s ∈ Szero, t := Finset.sum_congr rfl fun s hs ↦ by
                  have hnot : s ∉ Spos ∪ Sneg := (Finset.mem_sdiff.mp hs).2
                  rw [Finset.mem_union, not_or] at hnot
                  simp [b, hnot.1, hnot.2]
              _ = (Szero.card : ℝ) * t := by simp
          rw [h3s]
          by_cases hz : Szero.card = 0
          · have hmk : mP = k * lam := by
              have hzR : (Szero.card : ℝ) = 0 := by exact_mod_cast hz
              linarith
            rw [hz, Nat.cast_zero, zero_mul, add_zero, hmk, mul_div_cancel_left₀ _ hk_ne]
          · have hneR : (Szero.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hz
            simp only [t, hz, ↓reduceIte, mul_div_cancel₀ _ hneR]
            ring
        let A := spikeTransportOfFn hij h0 h1 b hb0 hb_le hb_sum
        have hgap := couplingGap_spike_binary_eq f hij h0 h1 A
        dsimp only at hgap
        rw [spikeTransportOfFn_sum_left, spikeTransportOfFn_sum_left, h1s, h2s, sub_zero] at hgap
        have hE1 : mP / k - lam * (mP - mN) / k = ((1 - lam) * mP + lam * mN) / k := by
          field_simp; ring
        exact (min_le_left _ _).trans
          (by rw [← hE1, ← hgap]; exact couplingGap_le_detectionGapAt _ _ A)

/-! ### Repaired Proposition 1 (`prop:simplified_HD`) -/

/-- Exact worst-case detection gap for a binary score function over $\mathcal{P}_\lambda$
($\lambda \in [1/2, 1]$), repairing Proposition 1 (`prop:simplified_HD`). -/
theorem worstCaseDetectionGap_binary_eq [Nontrivial ι] (f : ι → κ → Bool) {lam : ℝ}
    (hlo : (1 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 1) :
    worstCaseDetectionGap (boolScore f) lam =
      sInf {r : ℝ | ∃ i j : ι, i ≠ j ∧
        r = binaryPairGap (posDiffCount f i j) (negDiffCount f i j) (Fintype.card κ) lam} := by
  rw [worstCaseDetectionGap_eq_inf_spike (boolScore f) hlo hhi]
  congr 1
  ext r
  constructor
  · rintro ⟨_, ⟨i, j, hij, h0, h1, rfl⟩, rfl⟩
    exact ⟨i, j, hij, detectionGapAt_spike_binary f hij h0 h1⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨spikeDist i j hij lam (by linarith) hhi,
      ⟨i, j, hij, by linarith, hhi, rfl⟩, detectionGapAt_spike_binary f hij (by linarith) hhi⟩

/-- Lower-bound characterization of `worstCaseDetectionGap (boolScore f) lam` via
`binaryPairGap`. -/
theorem le_worstCaseDetectionGap_binary_iff [Nontrivial ι] (f : ι → κ → Bool) {lam : ℝ}
    (hlo : (1 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 1) (r : ℝ) :
    r ≤ worstCaseDetectionGap (boolScore f) lam ↔
      ∀ i j : ι, i ≠ j →
        r ≤ binaryPairGap (posDiffCount f i j) (negDiffCount f i j) (Fintype.card κ) lam := by
  rw [le_worstCaseDetectionGap_iff (boolScore f) hlo hhi]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun hij ↦ ?_
  rw [detectionGapAt_spike_binary f hij (by linarith) hhi]

/-- Upper bound on `worstCaseDetectionGap (boolScore f) lam` from any ordered distinct pair
`(i, j)`. -/
theorem worstCaseDetectionGap_binary_le (f : ι → κ → Bool) {lam : ℝ}
    (hlo : (1 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 1) {i j : ι} (hij : i ≠ j) :
    worstCaseDetectionGap (boolScore f) lam ≤
      binaryPairGap (posDiffCount f i j) (negDiffCount f i j) (Fintype.card κ) lam := by
  rw [← detectionGapAt_spike_binary f hij (by linarith) hhi]
  exact worstCaseDetectionGap_le (boolScore f) (spikeDist_mem_lowEntropySet i j hij hlo hhi)

/-- Balanced-pair evaluation (repaired Proposition 1 for balanced binary codewords): when
$m_+^{i,j} = m_-^{i,j}$ and $\lambda \in [1/2, 1]$, the spike detection gap equals
$\min(d_H(f_i, f_j) / (2k),\, 1 - \lambda)$. -/
theorem detectionGapAt_spike_binary_of_balanced (f : ι → κ → Bool) {i j : ι} (hij : i ≠ j)
    (hbal : posDiffCount f i j = negDiffCount f i j) {lam : ℝ}
    (hlo : (1 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 1) :
    detectionGapAt (boolScore f) (spikeDist i j hij lam (by linarith) hhi) =
      min ((hammingDist (f i) (f j) : ℝ) / (2 * Fintype.card κ)) (1 - lam) := by
  rw [detectionGapAt_spike_binary f hij (by linarith) hhi, binaryPairGap_def]
  have hd : (hammingDist (f i) (f j) : ℝ) = 2 * (posDiffCount f i j : ℝ) := by
    have hnat := posDiffCount_add_negDiffCount_eq_hammingDist f i j
    rw [← hbal] at hnat
    have hcast : ((posDiffCount f i j + posDiffCount f i j : ℕ) : ℝ) =
        (hammingDist (f i) (f j) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith
  have hk_ne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hbal, sub_self, zero_div, sub_zero, add_zero, mul_one, mul_one,
    min_eq_right (by linarith : 1 - lam ≤ lam)]
  congr 1
  rw [hd, hbal]
  field_simp
  ring

/-- Exact Proposition 1 at $\lambda = 1/2$ under the non-boundary condition
$2 m_+^{i,j} \le k$ and $2 m_-^{i,j} \le k$. -/
theorem detectionGapAt_spike_binary_half_of_le (f : ι → κ → Bool) {i j : ι} (hij : i ≠ j)
    (hpos : 2 * posDiffCount f i j ≤ Fintype.card κ)
    (hneg : 2 * negDiffCount f i j ≤ Fintype.card κ) :
    detectionGapAt (boolScore f) (spikeDist i j hij (1 / 2) (by norm_num) (by norm_num)) =
      (1 - (1 / 2 : ℝ)) * hammingDist (f i) (f j) / Fintype.card κ := by
  rw [detectionGapAt_spike_binary f hij (by norm_num) (by norm_num), binaryPairGap_def]
  set mP : ℝ := (posDiffCount f i j : ℝ)
  set mN : ℝ := (negDiffCount f i j : ℝ)
  set k : ℝ := (Fintype.card κ : ℝ)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr Fintype.card_pos
  have hposR : 2 * mP ≤ k := by dsimp only [mP, k]; exact_mod_cast hpos
  have hnegR : 2 * mN ≤ k := by dsimp only [mN, k]; exact_mod_cast hneg
  have hd : (hammingDist (f i) (f j) : ℝ) = mP + mN := by
    dsimp only [mP, mN]
    exact_mod_cast (posDiffCount_add_negDiffCount_eq_hammingDist f i j).symm
  have h1 : ((1 - (1 / 2 : ℝ)) * mP + (1 / 2 : ℝ) * mN) / k ≤
      (1 / 2 : ℝ) * (1 - (mP - mN) / k) := by
    rw [div_le_iff₀ hk_pos]
    have hmul : (1 / 2 : ℝ) * (1 - (mP - mN) / k) * k = (1 / 2 : ℝ) * (k - (mP - mN)) := by
      field_simp
    rw [hmul]
    linarith
  have h2 : ((1 - (1 / 2 : ℝ)) * mP + (1 / 2 : ℝ) * mN) / k ≤
      (1 - (1 / 2 : ℝ)) * (1 + (mP - mN) / k) := by
    rw [div_le_iff₀ hk_pos]
    have hmul : (1 - (1 / 2 : ℝ)) * (1 + (mP - mN) / k) * k =
        (1 / 2 : ℝ) * (k + (mP - mN)) := by
      field_simp; ring
    rw [hmul]
    linarith
  rw [min_eq_left (le_min h1 h2), hd]
  ring

/-! ### Pairwise symmetrization, Plotkin converse, and repaired Theorem 1 -/

/-- Symmetrizing over $(i, j)$ and $(j, i)$ eliminates directional imbalance: the smaller of the
two spike gaps is bounded by $\min(d_H(f_i, f_j)/(2k),\, 1 - \lambda)$. -/
theorem min_detectionGapAt_spike_binary_le (f : ι → κ → Bool) {i j : ι} (hij : i ≠ j)
    {lam : ℝ} (hlo : (1 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 1) :
    min (detectionGapAt (boolScore f) (spikeDist i j hij lam (by linarith) hhi))
        (detectionGapAt (boolScore f) (spikeDist j i hij.symm lam (by linarith) hhi)) ≤
      min ((hammingDist (f i) (f j) : ℝ) / (2 * Fintype.card κ)) (1 - lam) := by
  rw [detectionGapAt_spike_binary f hij (by linarith) hhi,
    detectionGapAt_spike_binary f hij.symm (by linarith) hhi,
    posDiffCount_swap f i j, negDiffCount_swap f i j]
  set mP : ℝ := (posDiffCount f i j : ℝ)
  set mN : ℝ := (negDiffCount f i j : ℝ)
  set k : ℝ := (Fintype.card κ : ℝ)
  have hk_ne : k ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd : (hammingDist (f i) (f j) : ℝ) = mP + mN := by
    dsimp only [mP, mN]
    exact_mod_cast (posDiffCount_add_negDiffCount_eq_hammingDist f i j).symm
  refine le_min ?_ ?_
  · have ha : binaryPairGap (posDiffCount f i j) (negDiffCount f i j) (Fintype.card κ) lam ≤
        ((1 - lam) * mP + lam * mN) / k := min_le_left _ _
    have hb : binaryPairGap (negDiffCount f i j) (posDiffCount f i j) (Fintype.card κ) lam ≤
        ((1 - lam) * mN + lam * mP) / k := min_le_left _ _
    have havg :
        ((((1 - lam) * mP + lam * mN) / k) + (((1 - lam) * mN + lam * mP) / k)) / 2 =
          (hammingDist (f i) (f j) : ℝ) / (2 * k) := by
      rw [hd]
      field_simp
      ring
    linarith [min_le_left (((1 - lam) * mP + lam * mN) / k) (((1 - lam) * mN + lam * mP) / k),
      min_le_right (((1 - lam) * mP + lam * mN) / k) (((1 - lam) * mN + lam * mP) / k),
      min_le_min ha hb]
  · have ha : binaryPairGap (posDiffCount f i j) (negDiffCount f i j) (Fintype.card κ) lam ≤
        (1 - lam) * (1 + (mP - mN) / k) := (min_le_right _ _).trans (min_le_right _ _)
    have hb : binaryPairGap (negDiffCount f i j) (posDiffCount f i j) (Fintype.card κ) lam ≤
        (1 - lam) * (1 + (mN - mP) / k) := (min_le_right _ _).trans (min_le_right _ _)
    have havg :
        ((1 - lam) * (1 + (mP - mN) / k) + (1 - lam) * (1 + (mN - mP) / k)) / 2 = 1 - lam := by
      field_simp
      ring
    linarith [min_le_left ((1 - lam) * (1 + (mP - mN) / k)) ((1 - lam) * (1 + (mN - mP) / k)),
      min_le_right ((1 - lam) * (1 + (mP - mN) / k)) ((1 - lam) * (1 + (mN - mP) / k)),
      min_le_min ha hb]

/-- Plotkin bound on the minimum normalized pairwise Hamming distance of any binary codebook
`f : ι → κ → Bool`, derived from `TauCeti.plotkin_mul_sub_one_le`. -/
theorem exists_pair_hammingDist_le_plotkin [Nontrivial ι] (f : ι → κ → Bool) :
    ∃ i j : ι, i ≠ j ∧
      (hammingDist (f i) (f j) : ℝ) / Fintype.card κ ≤
        (Fintype.card ι : ℝ) / (2 * ((Fintype.card ι : ℝ) - 1)) := by
  have hm2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hm_sub_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hm2
    linarith
  have hk_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos (α := κ)
  by_cases hinj : Function.Injective f
  · set C : Set (κ → Bool) := Set.range f
    have hC_card : Nat.card C = Fintype.card ι := by
      rw [Nat.card_congr (Equiv.ofInjective f hinj).symm, Nat.card_eq_fintype_card]
    have hC_nontriv : C.Nontrivial := by
      obtain ⟨i, j, hij⟩ := exists_pair_ne ι
      exact ⟨f i, ⟨i, rfl⟩, f j, ⟨j, rfl⟩, hinj.ne hij⟩
    obtain ⟨x, ⟨i, rfl⟩, y, ⟨j, rfl⟩, hxy, hmin⟩ :=
      Set.exists_hammingDist_eq_hammingMinDist hC_nontriv
    have hij : i ≠ j := fun heq ↦ hxy (heq ▸ rfl)
    refine ⟨i, j, hij, ?_⟩
    have hplot := TauCeti.plotkin_mul_sub_one_le C
    simp only [Fintype.card_bool, hC_card, ← hmin] at hplot
    have hplot' : 2 * hammingDist (f i) (f j) * (Fintype.card ι - 1) ≤
        Fintype.card κ * Fintype.card ι := by
      simpa using hplot
    have hplotR :
        (2 : ℝ) * (hammingDist (f i) (f j) : ℝ) * ((Fintype.card ι : ℝ) - 1) ≤
          (Fintype.card κ : ℝ) * (Fintype.card ι : ℝ) := by
      have hcast :
          ((2 * hammingDist (f i) (f j) * (Fintype.card ι - 1) : ℕ) : ℝ) ≤
            ((Fintype.card κ * Fintype.card ι : ℕ) : ℝ) := by exact_mod_cast hplot'
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card ι),
        Nat.cast_ofNat, Nat.cast_one] at hcast
      exact hcast
    rw [div_le_div_iff₀ hk_pos (by positivity)]
    linarith
  · rw [Function.Injective] at hinj
    push Not at hinj
    obtain ⟨i, j, hfeq, hij⟩ := hinj
    refine ⟨i, j, hij, ?_⟩
    rw [hfeq, hammingDist_self, Nat.cast_zero, zero_div]
    exact div_nonneg (Nat.cast_nonneg _) (by positivity)

/-- **Repaired Theorem 1** (`thm:converse_upperbound_binary`, `neurips_2025.tex:976-981`):
for every finite vocabulary $\mathcal{X}$ with $|\mathcal{X}| \ge 2$, every nonempty finite
side-information set $\mathcal{S}$, and every $\lambda \in [1/2, 1]$, the minimax binary
detection gap satisfies
$D_{\mathrm{gap}}(m, k, \lambda, \mathcal{F}_{\mathsf{bin}}) \le
\min(m / (4(m - 1)),\, 1 - \lambda)$. -/
theorem maxBinaryDetectionGap_le [Nontrivial ι] {lam : ℝ}
    (hlo : (1 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 1) :
    maxBinaryDetectionGap ι κ lam ≤
      min ((Fintype.card ι : ℝ) / (4 * ((Fintype.card ι : ℝ) - 1))) (1 - lam) := by
  have hm_sub_ne : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := ι))
    linarith
  rw [maxBinaryDetectionGap_le_iff]
  intro f
  obtain ⟨i, j, hij, hplot⟩ := exists_pair_hammingDist_le_plotkin f
  have h1 : worstCaseDetectionGap (boolScore f) lam ≤
      detectionGapAt (boolScore f) (spikeDist i j hij lam (by linarith) hhi) :=
    worstCaseDetectionGap_le (boolScore f) (spikeDist_mem_lowEntropySet i j hij hlo hhi)
  have h2 : worstCaseDetectionGap (boolScore f) lam ≤
      detectionGapAt (boolScore f) (spikeDist j i hij.symm lam (by linarith) hhi) :=
    worstCaseDetectionGap_le (boolScore f) (spikeDist_mem_lowEntropySet j i hij.symm hlo hhi)
  have hmin := (le_min h1 h2).trans (min_detectionGapAt_spike_binary_le f hij hlo hhi)
  refine hmin.trans (min_le_min ?_ le_rfl)
  have hhalf : (hammingDist (f i) (f j) : ℝ) / (2 * Fintype.card κ) =
      ((hammingDist (f i) (f j) : ℝ) / Fintype.card κ) / 2 := by ring
  have hrhs : (Fintype.card ι : ℝ) / (4 * ((Fintype.card ι : ℝ) - 1)) =
      ((Fintype.card ι : ℝ) / (2 * ((Fintype.card ι : ℝ) - 1))) / 2 := by
    field_simp
    ring
  rw [hhalf, hrhs]
  exact div_le_div_of_nonneg_right hplot (by norm_num)

/-- **Exact Theorem 1 at $\lambda = 1/2$**: at the boundary $\lambda = 1/2$, the verbatim upper
bound $\frac{m(1 - \lambda)}{2(m - 1)}$ of Theorem 1 holds unconditionally. -/
theorem maxBinaryDetectionGap_half_le [Nontrivial ι] :
    maxBinaryDetectionGap ι κ (1 / 2) ≤
      (Fintype.card ι : ℝ) * (1 - 1 / 2) / (2 * ((Fintype.card ι : ℝ) - 1)) := by
  have hm_sub_ne : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := ι))
    linarith
  have h := (maxBinaryDetectionGap_le (ι := ι) (κ := κ) (lam := 1 / 2)
    (by norm_num) (by norm_num)).trans (min_le_left _ _)
  convert h using 1
  field_simp
  ring

end BinarySpikeGap

end Papers.arxiv_2506_06409
