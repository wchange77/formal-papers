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

public import Mathlib.Probability.CDF
public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2506_06409.Defs
public import Papers.arxiv_2506_06409.SpikeReduction
public import TauCeti.Probability.Quantile

import Mathlib.Data.Fin.Tuple.Sort

/-!
# HeavyWater Asymptotic Detection Gap and Tail-Ordering Monotonicity

This module formalizes Section 4 (`thm:detection-lb-informal`) and Appendix B.5
(`apdx:proof_thm_4`) of Tsur, Long, Mayrink Verdun, Hsu, Chen, Permuter, Vithana, and Calmon,
*"HeavyWater and SimplexWater: Distortion-Free LLM Watermarks for Low-Entropy Next-Token
Predictions"*, `arXiv:2506.06409v1`:

1. **Two-token optimal coupling lemma** (`appendix.tex:739-789`): sorting the score differences
   $\Delta_s = f(i, s) - f(j, s)$ in descending order yields an explicit optimal sequential
   coupling `twoTokenOptCoupling`, exact sorted-sum formula `detectionGapAt_spike_eq_sorted_sum`,
   and Rockafellar–Uryasev finite CVaR duality `detectionGapAt_spike_eq_iInf_cvar`.
2. **Population CVaR / quantile tail-integral identity**: for any integrable probability law
   $\mu$ on $\mathbb{R}$ and $\lambda \in (0, 1)$,
   $\inf_{t \in \mathbb{R}} (\lambda t + \int (x - t)_+\,d\mu(x)) =
   \int_{1-\lambda}^1 Q_\mu(u)\,du$, attained at $t^* = Q_\mu(1 - \lambda)$.
3. **Theorem 4 (`thm:detection-lb-informal` / `thm:detection_gap_asymptotic`)**: for random i.i.d.
   integrable score matrices and $\lambda \in [1/2, 1)$, the worst-case detection gap converges
   almost surely to $\int_{1-\lambda}^1 Q_{\Delta}(u)\,du$ as $k \to \infty$.
4. **Heavier-tail monotonicity** (`appendix.tex:893-914`): heavier right tails
   $1 - F_1(x) \le 1 - F_2(x)$ (equivalently $F_2(x) \le F_1(x)$) imply larger quantile tail
   integrals $\int_{1-\lambda}^1 Q_1(u)\,du \le \int_{1-\lambda}^1 Q_2(u)\,du$.

## Main declarations

- `twoTokenOptCoupling`, `detectionGapAt_spike_eq_sorted_sum`, `detectionGapAt_spike_eq_iInf_cvar`
- `quantileTailIntegral`, `isLeast_cvar_quantileTailIntegral`,
  `iInf_cvar_eq_quantile_tail_integral`
- `tendsto_twoToken_detectionGap_ae`, `sampleMatrix`, `tendsto_worstCaseDetectionGap_ae`,
  `tendsto_worstCaseDetectionGap_ae_of_iid`
- `quantileTailIntegral_mono_of_cdf_le`, `quantileTailIntegral_mono_of_tail_le`,
  `quantileTailIntegral_mono_of_upper_tail`

## Source correspondence

- `neurips_2025.tex` Section 4: Theorem 4 (`thm:detection-lb-informal`, lines 1271–1277).
- `appendix.tex` Section B.5 (`apdx:proof_thm_4`): Theorem `thm:detection_gap_asymptotic`
  (lines 722–890), two-token optimal coupling Lemma (lines 739–758), and heavier-tail monotonicity
  (lines 893–914). Non-asymptotic finite-$k$ bounds (Remark `thm:detection-lb`) live in
  `Papers/arxiv_2506_06409/HeavyWaterNonAsymptotic.lean`.

## Formalization Notes

In `appendix.tex:895`, the inequality defining right-heavier-tailed distributions is written
with a reversed sign ($1 - F_2(x) \le 1 - F_1(x)$ instead of $1 - F_1(x) \le 1 - F_2(x)$); the
monotone quantile conclusion (`appendix.tex:897-905`) holds under the standard right-tail order
$1 - F_1(x) \le 1 - F_2(x)$ (equivalently $F_2(x) \le F_1(x)$). See
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2506_06409

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set TauCeti

/-! ### Two-token optimal coupling and finite CVaR duality -/

section TwoTokenOptimalCoupling

variable {ι : Type*} [Fintype ι]

lemma sum_eq_pair_of_ne_zero {M : Type*} [AddCommMonoid M] {i j : ι} (hij : i ≠ j)
    (g : ι → M) (hzero : ∀ x, x ≠ i → x ≠ j → g x = 0) :
    ∑ x : ι, g x = g i + g j := by
  classical
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) g
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hrest : ∑ x ∈ (Finset.univ.erase i).erase j, g x = 0 :=
    Finset.sum_eq_zero fun x hx ↦
      hzero x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1
  rw [hrest, add_zero]

lemma card_filter_fin_lt {k r : ℕ} (hr : r ≤ k) :
    (Finset.univ.filter fun t : Fin k ↦ t.1 < r).card = r := by
  have hbij : Finset.univ.filter (fun t : Fin k ↦ t.1 < r) =
      Finset.univ.map ⟨fun u : Fin r ↦ ⟨u.1, u.2.trans_le hr⟩,
        fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun ht ↦ ⟨⟨t.1, ht⟩, rfl⟩, fun ⟨u, hu⟩ ↦ hu ▸ u.2⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

lemma floor_mul_lt {k : ℕ} (hk : 0 < k) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    Nat.floor (lam * (k : ℝ)) < k := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [Nat.floor_lt (mul_nonneg h0 hkR.le)]
  nlinarith

/-- Sequential weight assigned to token `i` at side-information index `s : Fin k` under ordering
`σ : Fin k ≃ Fin k` (`appendix.tex:749-758`). -/
noncomputable def twoTokenOptWeight {k : ℕ} (lam : ℝ) (σ : Fin k ≃ Fin k) (s : Fin k) : ℝ :=
  let r := Nat.floor (lam * (k : ℝ))
  let t := σ.symm s
  if t.1 < r then (k : ℝ)⁻¹
  else if t.1 = r then lam - (r : ℝ) / (k : ℝ)
  else 0

lemma twoTokenOptWeight_def {k : ℕ} (lam : ℝ) (σ : Fin k ≃ Fin k) (s : Fin k) :
    twoTokenOptWeight lam σ s =
      if (σ.symm s).1 < Nat.floor (lam * (k : ℝ)) then (k : ℝ)⁻¹
      else if (σ.symm s).1 = Nat.floor (lam * (k : ℝ)) then
        lam - (Nat.floor (lam * (k : ℝ)) : ℝ) / (k : ℝ)
      else 0 := rfl

lemma twoTokenOptWeight_nonneg {k : ℕ} [NeZero k] {lam : ℝ} (h0 : 0 ≤ lam)
    (σ : Fin k ≃ Fin k) (s : Fin k) : 0 ≤ twoTokenOptWeight lam σ s := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  rw [twoTokenOptWeight_def]
  split_ifs
  · positivity
  · rw [sub_nonneg, div_le_iff₀ hkR]
    exact Nat.floor_le (mul_nonneg h0 hkR.le)
  · exact le_rfl

lemma twoTokenOptWeight_le_inv {k : ℕ} [NeZero k] {lam : ℝ} (σ : Fin k ≃ Fin k) (s : Fin k) :
    twoTokenOptWeight lam σ s ≤ (k : ℝ)⁻¹ := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  rw [twoTokenOptWeight_def]
  split_ifs
  · exact le_rfl
  · rw [sub_le_iff_le_add, ← one_div, ← add_div, le_div_iff₀ hkR]
    linarith [Nat.lt_floor_add_one (lam * (k : ℝ))]
  · positivity

lemma sum_mul_twoTokenOptWeight {k : ℕ} [NeZero k] {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1)
    (σ : Fin k ≃ Fin k) (g : Fin k → ℝ) :
    let r := Nat.floor (lam * (k : ℝ))
    have hr : r < k := floor_mul_lt (NeZero.pos k) h0 h1
    ∑ s : Fin k, g s * twoTokenOptWeight lam σ s =
      (k : ℝ)⁻¹ * (∑ t ∈ Finset.univ.filter (fun t : Fin k ↦ t.1 < r), g (σ t)) +
        (lam - (r : ℝ) / (k : ℝ)) * g (σ ⟨r, hr⟩) := by
  intro r hr
  rw [← Equiv.sum_comp σ (fun s ↦ g s * twoTokenOptWeight lam σ s)]
  have hterm : ∀ t : Fin k, g (σ t) * twoTokenOptWeight lam σ (σ t) =
      (if t.1 < r then (k : ℝ)⁻¹ * g (σ t) else 0) +
        (if t = ⟨r, hr⟩ then (lam - (r : ℝ) / (k : ℝ)) * g (σ ⟨r, hr⟩) else 0) := by
    intro t
    rw [twoTokenOptWeight_def, Equiv.symm_apply_apply]
    change g (σ t) * (if t.1 < r then (k : ℝ)⁻¹
      else if t.1 = r then lam - (r : ℝ) / (k : ℝ) else 0) = _
    by_cases hlt : t.1 < r
    · simp [hlt, show t ≠ ⟨r, hr⟩ from fun h ↦ by simp [h] at hlt, mul_comm]
    · by_cases heq : t.1 = r
      · simp [show t = ⟨r, hr⟩ from Fin.ext heq, mul_comm]
      · simp [hlt, heq, show t ≠ ⟨r, hr⟩ from fun h ↦ heq (congrArg Fin.val h)]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.mul_sum]

lemma sum_twoTokenOptWeight {k : ℕ} [NeZero k] {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1)
    (σ : Fin k ≃ Fin k) : ∑ s : Fin k, twoTokenOptWeight lam σ s = lam := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have h := sum_mul_twoTokenOptWeight h0 h1 σ (fun _ ↦ (1 : ℝ))
  simp only [one_mul, mul_one, Finset.sum_const, nsmul_eq_mul,
    card_filter_fin_lt (floor_mul_lt (NeZero.pos k) h0 h1).le] at h
  rw [h]; field_simp; ring

/-- Explicit sequential optimal transport coupling for a two-token spike distribution
$p^{\lambda}_{i,j}$ against $\mathrm{Unif}(\mathrm{Fin}\,k)$ (`appendix.tex:749-758`). -/
noncomputable def twoTokenOptCoupling {k : ℕ} [NeZero k] (i j : ι) (hij : i ≠ j)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) (σ : Fin k ≃ Fin k) :
    TransportMatrix (spikeDist i j hij lam h0 h1.le) (PMF.uniformFintype (Fin k)) := by
  classical
  refine TransportMatrix.ofRealFun (f := fun p : ι × Fin k ↦
    if p.1 = i then twoTokenOptWeight lam σ p.2
    else if p.1 = j then (k : ℝ)⁻¹ - twoTokenOptWeight lam σ p.2 else 0) ?_
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  refine ⟨fun ⟨x, s⟩ ↦ by
      dsimp only; split_ifs
      · exact twoTokenOptWeight_nonneg h0 σ s
      · exact sub_nonneg.mpr (twoTokenOptWeight_le_inv σ s)
      · exact le_rfl,
    fun x ↦ by
      by_cases hxi : x = i
      · subst hxi; simp [spikeDist_toReal_left, sum_twoTokenOptWeight h0 h1 σ]
      · by_cases hxj : x = j
        · subst hxj
          simp only [hxi, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, sum_twoTokenOptWeight h0 h1 σ, spikeDist_toReal_right]
          rw [mul_inv_cancel₀ hkR.ne']
        · simp [hxi, hxj, spikeDist_toReal_of_ne i j hij lam h0 h1.le hxi hxj],
    fun s ↦ by
      rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin,
        sum_eq_pair_of_ne_zero hij _ (fun x hxi hxj ↦ by simp [hxi, hxj])]
      simp [hij.symm]⟩

lemma twoTokenOptCoupling_toRealFun_left {k : ℕ} [NeZero k] (i j : ι) (hij : i ≠ j)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) (σ : Fin k ≃ Fin k) (s : Fin k) :
    (twoTokenOptCoupling i j hij lam h0 h1 σ).toRealFun (i, s) = twoTokenOptWeight lam σ s := by
  classical
  simp [twoTokenOptCoupling, twoTokenOptWeight_nonneg h0 σ s]

/-- Exact reduction of `couplingGap f A` at a two-token spike distribution to a linear functional
of the first row `A.toRealFun (i, ·)` against the score difference `f i s - f j s`
(`appendix.tex:762-777`). -/
theorem couplingGap_spike_eq {κ : Type*} [Fintype κ] [Nonempty κ]
    (f : ι → κ → ℝ) (i j : ι) (hij : i ≠ j) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (A : TransportMatrix (spikeDist i j hij lam h0 h1) (PMF.uniformFintype κ)) :
    couplingGap f A =
      (∑ s : κ, (f i s - f j s) * A.toRealFun (i, s)) -
        lam * (((Fintype.card κ : ℝ)⁻¹) * ∑ s : κ, (f i s - f j s)) := by
  have hzero : ∀ x : ι, x ≠ i → x ≠ j → ∀ s : κ, A.toRealFun (x, s) = 0 := fun x hxi hxj s ↦ by
    have hle := le_toReal_fst_of_mem_realPlans A.toRealFun_mem_realPlans (x, s)
    rw [spikeDist_toReal_of_ne i j hij lam h0 h1 hxi hxj] at hle
    exact le_antisymm hle (A.toRealFun_nonneg (x, s))
  have hcol : ∀ s : κ, A.toRealFun (j, s) = (Fintype.card κ : ℝ)⁻¹ - A.toRealFun (i, s) := by
    intro s
    have hc := A.sum_toRealFun_col s
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      sum_eq_pair_of_ne_zero hij _ (fun x hxi hxj ↦ hzero x hxi hxj s)] at hc
    linarith
  have hscore : scoreExp f A =
      ((Fintype.card κ : ℝ)⁻¹) * ∑ s : κ, f j s +
        ∑ s : κ, (f i s - f j s) * A.toRealFun (i, s) := by
    rw [scoreExp_eq_sum, sum_eq_pair_of_ne_zero hij _ (fun x hxi hxj ↦
      Finset.sum_eq_zero fun s _ ↦ by rw [hzero x hxi hxj s, mul_zero]),
      ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [hcol s]; ring
  have hindep : indepScoreExp f (spikeDist i j hij lam h0 h1) (PMF.uniformFintype κ) =
      ((Fintype.card κ : ℝ)⁻¹) * ∑ s : κ, f j s +
        lam * (((Fintype.card κ : ℝ)⁻¹) * ∑ s : κ, (f i s - f j s)) := by
    rw [indepScoreExp_uniform, sum_eq_pair_of_ne_zero hij _ (fun x hxi hxj ↦ by
      rw [spikeDist_toReal_of_ne i j hij lam h0 h1 hxi hxj, zero_mul]),
      spikeDist_toReal_left, spikeDist_toReal_right, Finset.sum_sub_distrib]
    ring
  rw [couplingGap_def, hscore, hindep]; ring

/-- Weak CVaR upper bound: for any coupling `A` of a two-token spike distribution and any
threshold `t : ℝ`, `couplingGap f A` is bounded above by the finite Rockafellar–Uryasev objective
minus $\lambda$ times the mean score difference. -/
theorem couplingGap_spike_le_cvar {κ : Type*} [Fintype κ] [Nonempty κ]
    (f : ι → κ → ℝ) (i j : ι) (hij : i ≠ j) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (A : TransportMatrix (spikeDist i j hij lam h0 h1) (PMF.uniformFintype κ)) (t : ℝ) :
    couplingGap f A ≤
      (lam * t + ((Fintype.card κ : ℝ)⁻¹) * ∑ s : κ, max (f i s - f j s - t) 0) -
        lam * (((Fintype.card κ : ℝ)⁻¹) * ∑ s : κ, (f i s - f j s)) := by
  rw [couplingGap_spike_eq]
  refine sub_le_sub_right ?_ _
  have hrow : ∑ s : κ, A.toRealFun (i, s) = lam := by
    rw [A.sum_toRealFun_row i, spikeDist_toReal_left]
  have hcol_le : ∀ s : κ, A.toRealFun (i, s) ≤ (Fintype.card κ : ℝ)⁻¹ := fun s ↦ by
    have h := le_toReal_snd_of_mem_realPlans A.toRealFun_mem_realPlans (i, s)
    rwa [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast] at h
  have hdecomp : ∑ s : κ, (f i s - f j s) * A.toRealFun (i, s) =
      lam * t + ∑ s : κ, (f i s - f j s - t) * A.toRealFun (i, s) := by
    calc ∑ s : κ, (f i s - f j s) * A.toRealFun (i, s)
        = ∑ s : κ, (t * A.toRealFun (i, s) + (f i s - f j s - t) * A.toRealFun (i, s)) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = lam * t + ∑ s : κ, (f i s - f j s - t) * A.toRealFun (i, s) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hrow, mul_comm]
  rw [hdecomp, Finset.mul_sum]
  refine add_le_add_right (Finset.sum_le_sum fun s _ ↦ ?_) _
  calc (f i s - f j s - t) * A.toRealFun (i, s)
      ≤ max (f i s - f j s - t) 0 * A.toRealFun (i, s) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (A.toRealFun_nonneg (i, s))
    _ ≤ max (f i s - f j s - t) 0 * (Fintype.card κ : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (hcol_le s) (le_max_right _ _)
    _ = (Fintype.card κ : ℝ)⁻¹ * max (f i s - f j s - t) 0 := mul_comm _ _

private lemma cvar_at_sorted_quantile {k : ℕ} [NeZero k] {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1)
    (Δ : Fin k → ℝ) (σ : Fin k ≃ Fin k) (hσ : Antitone (Δ ∘ σ)) :
    let r := Nat.floor (lam * (k : ℝ))
    have hr : r < k := floor_mul_lt (NeZero.pos k) h0 h1
    let tStar := Δ (σ ⟨r, hr⟩)
    lam * tStar + (k : ℝ)⁻¹ * ∑ s : Fin k, max (Δ s - tStar) 0 =
      (k : ℝ)⁻¹ * (∑ t ∈ Finset.univ.filter (fun t : Fin k ↦ t.1 < r), Δ (σ t)) +
        (lam - (r : ℝ) / (k : ℝ)) * tStar := by
  intro r hr tStar
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  rw [← Equiv.sum_comp σ (fun s ↦ max (Δ s - tStar) 0)]
  have hmax : ∀ t : Fin k, max (Δ (σ t) - tStar) 0 = if t.1 < r then Δ (σ t) - tStar else 0 := by
    intro t
    by_cases hlt : t.1 < r
    · simp only [hlt, ↓reduceIte]
      exact max_eq_left (sub_nonneg.mpr (hσ (show t ≤ ⟨r, hr⟩ from Fin.le_def.mpr hlt.le)))
    · simp only [hlt, ↓reduceIte]
      exact max_eq_right
        (sub_nonpos.mpr (hσ (show ⟨r, hr⟩ ≤ t from Fin.le_def.mpr (Nat.le_of_not_lt hlt))))
  simp_rw [hmax]
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, card_filter_fin_lt hr.le]
  field_simp
  ring

lemma couplingGap_twoTokenOptCoupling {k : ℕ} [NeZero k] (f : ι → Fin k → ℝ)
    (i j : ι) (hij : i ≠ j) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (σ : Fin k ≃ Fin k) :
    let Δ : Fin k → ℝ := fun s ↦ f i s - f j s
    let r := Nat.floor (lam * (k : ℝ))
    have hr : r < k := floor_mul_lt (NeZero.pos k) h0 h1
    couplingGap f (twoTokenOptCoupling i j hij lam h0 h1 σ) =
      (k : ℝ)⁻¹ * (∑ t ∈ Finset.univ.filter (fun t : Fin k ↦ t.1 < r), Δ (σ t)) +
        (lam - (r : ℝ) / (k : ℝ)) * Δ (σ ⟨r, hr⟩) -
        lam * ((k : ℝ)⁻¹ * ∑ s : Fin k, Δ s) := by
  intro Δ r hr
  rw [couplingGap_spike_eq, Fintype.card_fin]
  simp_rw [twoTokenOptCoupling_toRealFun_left]
  rw [sum_mul_twoTokenOptWeight h0 h1 σ Δ]

/-- Exact optimality of `twoTokenOptCoupling` (`appendix.tex:739-789`): when `σ` sorts
$\Delta_s = f(i, s) - f(j, s)$ in descending order, the sequential coupling achieves
`detectionGapAt f (spikeDist i j hij lam h0 h1.le)` with the explicit sorted-sum formula. -/
theorem detectionGapAt_spike_eq_sorted_sum {k : ℕ} [NeZero k] (f : ι → Fin k → ℝ)
    (i j : ι) (hij : i ≠ j) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1)
    (σ : Fin k ≃ Fin k) (hσ : Antitone (fun t ↦ f i (σ t) - f j (σ t))) :
    let Δ : Fin k → ℝ := fun s ↦ f i s - f j s
    let r := Nat.floor (lam * (k : ℝ))
    have hr : r < k := floor_mul_lt (NeZero.pos k) h0 h1
    detectionGapAt f (spikeDist i j hij lam h0 h1.le) =
      (k : ℝ)⁻¹ * (∑ t ∈ Finset.univ.filter (fun t : Fin k ↦ t.1 < r), Δ (σ t)) +
        (lam - (r : ℝ) / (k : ℝ)) * Δ (σ ⟨r, hr⟩) -
        lam * ((k : ℝ)⁻¹ * ∑ s : Fin k, Δ s) := by
  intro Δ r hr
  apply le_antisymm
  · rw [detectionGapAt_le_iff]
    intro A
    have hle := couplingGap_spike_le_cvar f i j hij h0 h1.le A (Δ (σ ⟨r, hr⟩))
    rw [Fintype.card_fin] at hle
    exact hle.trans_eq (by rw [cvar_at_sorted_quantile h0 h1 Δ σ hσ])
  · rw [← couplingGap_twoTokenOptCoupling f i j hij h0 h1 σ]
    exact couplingGap_le_detectionGapAt f _ (twoTokenOptCoupling i j hij lam h0 h1 σ)

private lemma detectionGapAt_comp_equiv_le {κ κ' : Type*} [Fintype κ] [Nonempty κ]
    [Fintype κ'] [Nonempty κ'] (f : ι → κ → ℝ) (e : κ' ≃ κ) (p : PMF ι) :
    detectionGapAt (fun x s ↦ f x (e s)) p ≤ detectionGapAt f p := by
  have hcard : Fintype.card κ' = Fintype.card κ := Fintype.card_congr e
  have hindep : indepScoreExp (fun x s ↦ f x (e s)) p (PMF.uniformFintype κ') =
      indepScoreExp f p (PMF.uniformFintype κ) := by
    simp only [indepScoreExp_uniform, hcard]
    exact congrArg _ (Finset.sum_congr rfl fun x _ ↦ congrArg _ (Equiv.sum_comp e (f x)))
  rw [detectionGapAt_le_iff]
  intro B
  let A : TransportMatrix p (PMF.uniformFintype κ) :=
    { matrix := Matrix.of fun x s ↦ B x (e.symm s)
      row_sum := fun x ↦ by simp only [Matrix.of_apply]; rw [Equiv.sum_comp e.symm, B.row_sum x]
      col_sum := fun s ↦ by
        simp only [Matrix.of_apply]
        rw [B.col_sum (e.symm s), PMF.uniformFintype_apply, PMF.uniformFintype_apply, hcard] }
  have hgap : couplingGap (fun x s ↦ f x (e s)) B = couplingGap f A := by
    rw [couplingGap_def, couplingGap_def, hindep, scoreExp_eq_sum, scoreExp_eq_sum]
    refine congrArg (· - _) (Finset.sum_congr rfl fun x _ ↦ ?_)
    rw [← Equiv.sum_comp e.symm (fun s' ↦ f x (e s') * B.toRealFun (x, s'))]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [A]
  rw [hgap]
  exact couplingGap_le_detectionGapAt f p A

/-- Reindexing the side-information alphabet along an equivalence preserves `detectionGapAt`. -/
theorem detectionGapAt_comp_equiv {κ κ' : Type*} [Fintype κ] [Nonempty κ]
    [Fintype κ'] [Nonempty κ'] (f : ι → κ → ℝ) (e : κ' ≃ κ) (p : PMF ι) :
    detectionGapAt (fun x s ↦ f x (e s)) p = detectionGapAt f p := by
  apply le_antisymm (detectionGapAt_comp_equiv_le f e p)
  simpa using detectionGapAt_comp_equiv_le (fun x s ↦ f x (e s)) e.symm p

/-- Rockafellar–Uryasev finite CVaR duality for the two-token spike detection gap over any
nonempty finite side-information alphabet `κ`. -/
theorem detectionGapAt_spike_eq_iInf_cvar {κ : Type*} [Fintype κ] [Nonempty κ]
    (f : ι → κ → ℝ) (i j : ι) (hij : i ≠ j) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    detectionGapAt f (spikeDist i j hij lam h0 h1) =
      (⨅ t : ℝ, (lam * t + ((Fintype.card κ : ℝ)⁻¹) * ∑ s : κ, max (f i s - f j s - t) 0)) -
        lam * (((Fintype.card κ : ℝ)⁻¹) * ∑ s : κ, (f i s - f j s)) := by
  let Δ : κ → ℝ := fun s ↦ f i s - f j s
  let meanΔ : ℝ := ((Fintype.card κ : ℝ)⁻¹) * ∑ s : κ, Δ s
  let g : ℝ → ℝ := fun t ↦ lam * t + ((Fintype.card κ : ℝ)⁻¹) * ∑ s : κ, max (Δ s - t) 0
  have hlb : ∀ t : ℝ, detectionGapAt f (spikeDist i j hij lam h0 h1) + lam * meanΔ ≤ g t := by
    intro t
    have hle : detectionGapAt f (spikeDist i j hij lam h0 h1) ≤ g t - lam * meanΔ :=
      (detectionGapAt_le_iff _ _).mpr fun A ↦ couplingGap_spike_le_cvar f i j hij h0 h1 A t
    linarith
  have hgoal : ∃ t₀ : ℝ, g t₀ = detectionGapAt f (spikeDist i j hij lam h0 h1) + lam * meanΔ := by
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · refine ⟨Finset.univ.inf' Finset.univ_nonempty Δ, ?_⟩
      have hne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hgap0 : detectionGapAt f (spikeDist i j hij 1 h0 le_rfl) = 0 := by
        apply le_antisymm _ (detectionGapAt_nonneg f _)
        rw [detectionGapAt_le_iff]
        intro A
        rw [couplingGap_spike_eq]
        have hcol : ∀ u : κ, A.toRealFun (i, u) ≤ (Fintype.card κ : ℝ)⁻¹ := fun u ↦ by
          have h := le_toReal_snd_of_mem_realPlans A.toRealFun_mem_realPlans (i, u)
          rwa [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast] at h
        have hsum : ∑ u : κ, ((Fintype.card κ : ℝ)⁻¹ - A.toRealFun (i, u)) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            A.sum_toRealFun_row i, spikeDist_toReal_left, mul_inv_cancel₀ hne, sub_self]
        have hrow : ∀ s : κ, A.toRealFun (i, s) = (Fintype.card κ : ℝ)⁻¹ := fun s ↦ by
          linarith [(Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ sub_nonneg.mpr (hcol u)).mp
            hsum s (Finset.mem_univ s)]
        simp_rw [hrow, mul_comm (f i _ - f j _), ← Finset.mul_sum, one_mul, sub_self]
        exact le_rfl
      rw [hgap0, zero_add, one_mul]
      have hmax : ∀ s : κ, max (Δ s - Finset.univ.inf' Finset.univ_nonempty Δ) 0 =
          Δ s - Finset.univ.inf' Finset.univ_nonempty Δ := fun s ↦
        max_eq_left (sub_nonneg.mpr (Finset.inf'_le Δ (Finset.mem_univ s)))
      simp only [g, hmax, one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, meanΔ]
      field_simp
      ring
    · set k := Fintype.card κ
      have : NeZero k := ⟨Fintype.card_ne_zero⟩
      let e : Fin k ≃ κ := (Fintype.equivFin κ).symm
      let f' : ι → Fin k → ℝ := fun x s ↦ f x (e s)
      let Δ' : Fin k → ℝ := fun s ↦ f' i s - f' j s
      let σ : Fin k ≃ Fin k := Tuple.sortDesc Δ'
      have hσ : Antitone (Δ' ∘ σ) := Tuple.antitone_sortDesc Δ'
      set r := Nat.floor (lam * (k : ℝ))
      have hr : r < k := floor_mul_lt (NeZero.pos k) h0 hlt
      refine ⟨Δ' (σ ⟨r, hr⟩), ?_⟩
      have hgap := detectionGapAt_spike_eq_sorted_sum f' i j hij h0 hlt σ hσ
      rw [detectionGapAt_comp_equiv f e] at hgap
      have hg_eval : g (Δ' (σ ⟨r, hr⟩)) =
          lam * Δ' (σ ⟨r, hr⟩) + (k : ℝ)⁻¹ * ∑ s : Fin k, max (Δ' s - Δ' (σ ⟨r, hr⟩)) 0 := by
        simp only [g, k]
        rw [← Equiv.sum_comp e (fun s ↦ max (Δ s - Δ' (σ ⟨r, hr⟩)) 0)]
      rw [hg_eval, cvar_at_sorted_quantile h0 hlt Δ' σ hσ, hgap]
      have hmean : meanΔ = (k : ℝ)⁻¹ * ∑ s : Fin k, Δ' s := by
        simp only [meanΔ, k]
        rw [← Equiv.sum_comp e Δ]
      rw [hmean]
      ring
  obtain ⟨t₀, ht₀⟩ := hgoal
  have hiInf : (⨅ t : ℝ, g t) =
      detectionGapAt f (spikeDist i j hij lam h0 h1) + lam * meanΔ := by
    rw [← sInf_range]
    exact IsLeast.csInf_eq ⟨⟨t₀, ht₀⟩, by rintro _ ⟨t, rfl⟩; exact hlb t⟩
  change detectionGapAt f (spikeDist i j hij lam h0 h1) = (⨅ t : ℝ, g t) - lam * meanΔ
  rw [hiInf]
  ring

end TwoTokenOptimalCoupling

/-! ### Population CVaR / quantile tail-integral identity -/

section PopulationCVaR

/-- Upper-$\lambda$ quantile tail integral $\int_{1-\lambda}^1 Q_\mu(u)\,du$ of a real law `μ`
(`neurips_2025.tex:1274`, `appendix.tex:725`). -/
noncomputable def quantileTailIntegral (μ : Measure ℝ) (lam : ℝ) : ℝ :=
  ∫ u in Set.Ioo (1 - lam) 1, μ.quantile u

lemma quantileTailIntegral_def (μ : Measure ℝ) (lam : ℝ) :
    quantileTailIntegral μ lam = ∫ u in Set.Ioo (1 - lam) 1, μ.quantile u := rfl

/-- The quantile function of an integrable real probability measure is integrable on
`(1 - lam, 1)` for every `lam ∈ (0, 1)`. -/
theorem integrableOn_quantile_Ioo_sub (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn μ.quantile (Set.Ioo (1 - lam) 1) volume :=
  ((μ.integrableOn_quantile_iff).mpr hint).mono_set
    (Set.Ioo_subset_Ioo (by linarith [hlam.2]) le_rfl)

private lemma integral_max_sub_eq_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    ∫ x, max (x - t) 0 ∂μ = ∫ u in Set.Ioo (0 : ℝ) 1, max (μ.quantile u - t) 0 := by
  have hcont : Continuous fun x : ℝ ↦ max (x - t) 0 :=
    (continuous_id.sub continuous_const).max continuous_const
  conv_lhs => rw [← μ.map_quantile_volume_Ioo]
  exact integral_map μ.measurable_quantile.aemeasurable hcont.aestronglyMeasurable

/-- Evaluating the population CVaR objective at $t^* = Q_\mu(1 - \lambda)$ recovers
`quantileTailIntegral μ lam`. -/
theorem cvarPop_at_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    lam * μ.quantile (1 - lam) + ∫ x, max (x - μ.quantile (1 - lam)) 0 ∂μ =
      quantileTailIntegral μ lam := by
  set tStar := μ.quantile (1 - lam)
  have hq_full := (μ.integrableOn_quantile_iff).mpr hint
  have hq_tail := integrableOn_quantile_Ioo_sub μ hint hlam
  have hvol : volume.real (Set.Ioo (1 - lam) 1) = lam := by
    rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [hlam.1])]
    ring
  have hint_pos : IntegrableOn (fun u ↦ max (μ.quantile u - tStar) 0)
      (Set.Ioo (0 : ℝ) 1) volume :=
    (hq_full.sub (integrableOn_const (by simp))).sup (integrableOn_const (by simp))
  have hsplit : Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 (1 - lam) ∪ Set.Ico (1 - lam) 1 := by
    ext u
    simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]
    exact ⟨fun ⟨a, b⟩ ↦ (lt_or_ge u (1 - lam)).imp (fun c ↦ ⟨a, c⟩) (fun c ↦ ⟨c, b⟩),
      fun h ↦ h.elim (fun ⟨a, b⟩ ↦ ⟨a, by linarith [hlam.1]⟩)
        (fun ⟨a, b⟩ ↦ ⟨by linarith [hlam.2], b⟩)⟩
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) (1 - lam)) (Set.Ico (1 - lam) 1) := by
    rw [Set.disjoint_left]; intro u h1 h2; linarith [h1.2, h2.1]
  rw [integral_max_sub_eq_quantile μ tStar, hsplit, setIntegral_union hdisj measurableSet_Ico
    (hint_pos.mono_set (Set.Ioo_subset_Ioo le_rfl (by linarith [hlam.1])))
    (hint_pos.mono_set fun u hu ↦ ⟨by linarith [hlam.2, hu.1], hu.2⟩)]
  have hleft : ∫ u in Set.Ioo (0 : ℝ) (1 - lam), max (μ.quantile u - tStar) 0 = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ max_eq_right (sub_nonpos.mpr
      (μ.monotoneOn_quantile ⟨hu.1, by linarith [hlam.1, hu.2]⟩
        ⟨by linarith [hlam.2], by linarith [hlam.1]⟩ hu.2.le))
  rw [hleft, zero_add, MeasureTheory.integral_Ico_eq_integral_Ioo]
  have hcongr : ∫ u in Set.Ioo (1 - lam) 1, max (μ.quantile u - tStar) 0 =
      ∫ u in Set.Ioo (1 - lam) 1, (μ.quantile u - tStar) :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ max_eq_left (sub_nonneg.mpr
      (μ.monotoneOn_quantile ⟨by linarith [hlam.2], by linarith [hlam.1]⟩
        ⟨by linarith [hlam.2, hu.1], hu.2⟩ hu.1.le))
  rw [hcongr, integral_sub hq_tail (integrableOn_const (by simp)), setIntegral_const, smul_eq_mul,
    hvol, quantileTailIntegral_def]
  ring

/-- Population Rockafellar–Uryasev CVaR duality: for any integrable probability measure `μ` on `ℝ`
and `lam ∈ (0, 1)`, $t \mapsto \lambda t + \int (x - t)_+\,d\mu(x)$ attains its minimum
`quantileTailIntegral μ lam` at $t^* = Q_\mu(1 - \lambda)$. -/
theorem isLeast_cvar_quantileTailIntegral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    IsLeast (Set.range fun t : ℝ ↦ lam * t + ∫ x, max (x - t) 0 ∂μ)
      (quantileTailIntegral μ lam) := by
  refine ⟨⟨μ.quantile (1 - lam), cvarPop_at_quantile μ hint hlam⟩, ?_⟩
  rintro _ ⟨t, rfl⟩
  dsimp only
  have hq_full := (μ.integrableOn_quantile_iff).mpr hint
  have hq_tail := integrableOn_quantile_Ioo_sub μ hint hlam
  have hint_pos : IntegrableOn (fun u ↦ max (μ.quantile u - t) 0) (Set.Ioo (0 : ℝ) 1) volume :=
    (hq_full.sub (integrableOn_const (by simp))).sup (integrableOn_const (by simp))
  have hsub_set : Set.Ioo (1 - lam) 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
    Set.Ioo_subset_Ioo (by linarith [hlam.2]) le_rfl
  have hmono1 : ∫ u in Set.Ioo (1 - lam) 1, max (μ.quantile u - t) 0 ≤
      ∫ u in Set.Ioo (0 : ℝ) 1, max (μ.quantile u - t) 0 :=
    setIntegral_mono_set hint_pos (ae_of_all _ fun _ ↦ le_max_right _ _)
      (Eventually.of_forall hsub_set)
  have hmono2 : ∫ u in Set.Ioo (1 - lam) 1, (μ.quantile u - t) ≤
      ∫ u in Set.Ioo (1 - lam) 1, max (μ.quantile u - t) 0 :=
    setIntegral_mono (hq_tail.sub (integrableOn_const (by simp)))
      (hint_pos.mono_set hsub_set) (fun _ ↦ le_max_left _ _)
  have hvol : volume.real (Set.Ioo (1 - lam) 1) = lam := by
    rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [hlam.1])]
    ring
  have heval : ∫ u in Set.Ioo (1 - lam) 1, (μ.quantile u - t) =
      quantileTailIntegral μ lam - lam * t := by
    rw [integral_sub hq_tail (integrableOn_const (by simp)), setIntegral_const, smul_eq_mul,
      hvol, quantileTailIntegral_def]
  rw [integral_max_sub_eq_quantile μ t]
  linarith

/-- Infimum form of population CVaR / quantile tail-integral duality. -/
theorem iInf_cvar_eq_quantile_tail_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    (⨅ t : ℝ, (lam * t + ∫ x, max (x - t) 0 ∂μ)) = quantileTailIntegral μ lam := by
  rw [← sInf_range]
  exact (isLeast_cvar_quantileTailIntegral μ hint hlam).csInf_eq

end PopulationCVaR

/-! ### Theorem 4: Asymptotic detection gap for random i.i.d. scores -/

section AsymptoticDetectionGap

private lemma abs_max_sub_le_sub (x t₁ t₂ : ℝ) (h : t₂ ≤ t₁) :
    -(t₁ - t₂) ≤ max (x - t₁) 0 - max (x - t₂) 0 ∧ max (x - t₁) 0 - max (x - t₂) 0 ≤ 0 := by
  have h1 : max (x - t₂) 0 ≤ max (x - t₁) 0 + (t₁ - t₂) :=
    max_le (by linarith [le_max_left (x - t₁) 0]) (by linarith [le_max_right (x - t₁) 0])
  exact ⟨by linarith, sub_nonpos.mpr (max_le_max_right 0 (by linarith))⟩

private lemma cvarEmp_lip {k : ℕ} (hk : 0 < k) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (v : Fin k → ℝ) (t₁ t₂ : ℝ) :
    |(lam * t₁ + (k : ℝ)⁻¹ * ∑ s : Fin k, max (v s - t₁) 0) -
        (lam * t₂ + (k : ℝ)⁻¹ * ∑ s : Fin k, max (v s - t₂) 0)| ≤ |t₁ - t₂| := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  wlog hle : t₂ ≤ t₁ generalizing t₁ t₂
  · rw [abs_sub_comm, abs_sub_comm t₁ t₂]; exact this t₂ t₁ (le_of_not_ge hle)
  have hdiff : (lam * t₁ + (k : ℝ)⁻¹ * ∑ s : Fin k, max (v s - t₁) 0) -
        (lam * t₂ + (k : ℝ)⁻¹ * ∑ s : Fin k, max (v s - t₂) 0) =
      lam * (t₁ - t₂) + (k : ℝ)⁻¹ * ∑ s : Fin k, (max (v s - t₁) 0 - max (v s - t₂) 0) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hdiff, abs_of_nonneg (sub_nonneg.mpr hle), abs_le]
  have hlo : -((k : ℝ) * (t₁ - t₂)) ≤ ∑ s : Fin k, (max (v s - t₁) 0 - max (v s - t₂) 0) :=
    (by simp; ring : -((k : ℝ) * (t₁ - t₂)) = ∑ _s : Fin k, -(t₁ - t₂)) ▸
      Finset.sum_le_sum fun s _ ↦ (abs_max_sub_le_sub (v s) t₁ t₂ hle).1
  have hhi : ∑ s : Fin k, (max (v s - t₁) 0 - max (v s - t₂) 0) ≤ 0 :=
    (Finset.sum_le_sum fun s _ ↦ (abs_max_sub_le_sub (v s) t₁ t₂ hle).2).trans (by simp)
  have havg_lo : -(t₁ - t₂) ≤ (k : ℝ)⁻¹ * ∑ s : Fin k, (max (v s - t₁) 0 - max (v s - t₂) 0) :=
    (by field_simp : -(t₁ - t₂) = (k : ℝ)⁻¹ * -((k : ℝ) * (t₁ - t₂))) ▸
      mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hkR.le)
  have havg_hi : (k : ℝ)⁻¹ * ∑ s : Fin k, (max (v s - t₁) 0 - max (v s - t₂) 0) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hkR.le) hhi
  exact ⟨by nlinarith, by nlinarith⟩

private lemma cvarPop_lip (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (t₁ t₂ : ℝ) :
    |(lam * t₁ + ∫ x, max (x - t₁) 0 ∂μ) - (lam * t₂ + ∫ x, max (x - t₂) 0 ∂μ)| ≤
      |t₁ - t₂| := by
  wlog hle : t₂ ≤ t₁ generalizing t₁ t₂
  · rw [abs_sub_comm, abs_sub_comm t₁ t₂]; exact this t₂ t₁ (le_of_not_ge hle)
  have hi1 : Integrable (fun x : ℝ ↦ max (x - t₁) 0) μ :=
    (hint.sub (integrable_const t₁)).sup (integrable_const 0)
  have hi2 : Integrable (fun x : ℝ ↦ max (x - t₂) 0) μ :=
    (hint.sub (integrable_const t₂)).sup (integrable_const 0)
  have hdiff : (lam * t₁ + ∫ x, max (x - t₁) 0 ∂μ) - (lam * t₂ + ∫ x, max (x - t₂) 0 ∂μ) =
      lam * (t₁ - t₂) + ∫ x, (max (x - t₁) 0 - max (x - t₂) 0) ∂μ := by
    rw [integral_sub hi1 hi2]; ring
  rw [hdiff, abs_of_nonneg (sub_nonneg.mpr hle), abs_le]
  have hlo : -(t₁ - t₂) ≤ ∫ x, (max (x - t₁) 0 - max (x - t₂) 0) ∂μ := by
    simpa using integral_mono (integrable_const _) (hi1.sub hi2) fun x ↦
      (abs_max_sub_le_sub x t₁ t₂ hle).1
  have hhi : ∫ x, (max (x - t₁) 0 - max (x - t₂) 0) ∂μ ≤ 0 := by
    simpa using integral_mono (hi1.sub hi2) (integrable_const _) fun x ↦
      (abs_max_sub_le_sub x t₁ t₂ hle).2
  exact ⟨by nlinarith, by nlinarith⟩

private lemma cvarEmp_convex {k : ℕ} (lam : ℝ) (v : Fin k → ℝ)
    {a b t₁ t₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    lam * (a * t₁ + b * t₂) + (k : ℝ)⁻¹ * ∑ s : Fin k, max (v s - (a * t₁ + b * t₂)) 0 ≤
      a * (lam * t₁ + (k : ℝ)⁻¹ * ∑ s : Fin k, max (v s - t₁) 0) +
        b * (lam * t₂ + (k : ℝ)⁻¹ * ∑ s : Fin k, max (v s - t₂) 0) := by
  have hsum : ∑ s : Fin k, max (v s - (a * t₁ + b * t₂)) 0 ≤
      a * (∑ s : Fin k, max (v s - t₁) 0) + b * (∑ s : Fin k, max (v s - t₂) 0) :=
    (Finset.sum_le_sum fun s _ ↦ max_le (by
      have h : v s - (a * t₁ + b * t₂) = a * (v s - t₁) + b * (v s - t₂) := by
        calc v s - (a * t₁ + b * t₂) = (a + b) * v s - (a * t₁ + b * t₂) := by rw [hab, one_mul]
          _ = a * (v s - t₁) + b * (v s - t₂) := by ring
      rw [h]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
      (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))).trans_eq
      (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
  linarith [mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg k))]

private lemma convex_le_of_between {f : ℝ → ℝ}
    (hconv : ∀ {a b x y : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a * x + b * y) ≤ a * f x + b * f y)
    {x m y : ℝ} (hxm : x < m) (hmy : m < y) (hfm : f x < f m) : f x ≤ f y := by
  have hden : 0 < y - x := by linarith
  let a : ℝ := (y - m) / (y - x); let b : ℝ := (m - x) / (y - x)
  have ha : 0 < a := div_pos (by linarith) hden
  have hb : 0 < b := div_pos (by linarith) hden
  have hab : a + b = 1 := by simp only [a, b]; field_simp; ring
  have hc := hconv ha.le hb.le hab (x := x) (y := y)
  rw [(by simp only [a, b]; field_simp; ring : a * x + b * y = m)] at hc
  have h1 : (a + b) * f x = f x := by rw [hab, one_mul]
  exact le_of_lt (lt_of_mul_lt_mul_left (by linarith : b * f x < b * f y) hb.le)

private lemma tendsto_iInf_of_convex_lip_rat {h : ℝ → ℝ} {hseq : ℕ → ℝ → ℝ} {tStar : ℝ}
    (hmin : ∀ t : ℝ, h tStar ≤ h t)
    (hlip : ∀ t₁ t₂ : ℝ, |h t₁ - h t₂| ≤ |t₁ - t₂|)
    (hklip : ∀ k : ℕ, ∀ t₁ t₂ : ℝ, |hseq k t₁ - hseq k t₂| ≤ |t₁ - t₂|)
    (hconv : ∀ k : ℕ, ∀ {a b t₁ t₂ : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      hseq k (a * t₁ + b * t₂) ≤ a * hseq k t₁ + b * hseq k t₂)
    (hcoerc : ∃ R : ℕ, 0 < R ∧ |tStar| < (R : ℝ) ∧
      h tStar + 2 < h (R : ℝ) ∧ h tStar + 2 < h (-(R : ℝ)))
    (hrat : ∀ q : ℚ, Tendsto (fun k ↦ hseq k (q : ℝ)) atTop (𝓝 (h (q : ℝ)))) :
    Tendsto (fun k ↦ ⨅ t : ℝ, hseq k t) atTop (𝓝 (h tStar)) := by
  obtain ⟨R, _, htR, hhiR, hloR⟩ := hcoerc
  have hunif : ∀ ε > 0, ∀ᶠ k in atTop,
      ∀ t ∈ Set.Icc (-(R : ℝ)) (R : ℝ), |hseq k t - h t| < ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (3 / ε)
    have hMR : (0 : ℝ) < M := ((by positivity : (0 : ℝ) < 3 / ε).trans hM)
    have hinvM : (M : ℝ)⁻¹ < ε / 3 := by
      rw [inv_lt_comm₀ hMR (by positivity), inv_div]; exact hM
    let g : ℕ → ℚ := fun m ↦ -(R : ℚ) + (m : ℚ) / (M : ℚ)
    have hgrid : ∀ᶠ k in atTop, ∀ m ∈ Finset.range (2 * R * M + 1),
        |hseq k (g m : ℝ) - h (g m : ℝ)| < ε / 3 :=
      (Filter.eventually_all_finset _).mpr fun m _ ↦ by
        filter_upwards [(hrat (g m)).eventually
          (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 3))] with k hk
        simpa [Real.dist_eq] using hk
    filter_upwards [hgrid] with k hk t ht
    let m : ℕ := Nat.floor ((t + (R : ℝ)) * (M : ℝ))
    have h0 : 0 ≤ (t + (R : ℝ)) * (M : ℝ) := mul_nonneg (by linarith [ht.1]) hMR.le
    have hm_le : m ≤ 2 * R * M := Nat.floor_le_of_le (by push_cast; nlinarith [ht.2])
    have hdist : |t - (g m : ℝ)| < ε / 3 := by
      have hgm : (g m : ℝ) = -(R : ℝ) + (m : ℝ) / (M : ℝ) := by simp [g]
      rw [hgm]
      have h1 : (m : ℝ) / (M : ℝ) ≤ t + (R : ℝ) := (div_le_iff₀ hMR).mpr (Nat.floor_le h0)
      have h2 := (lt_div_iff₀ hMR).mpr (Nat.lt_floor_add_one ((t + (R : ℝ)) * (M : ℝ)))
      rw [add_div, one_div] at h2
      rw [abs_of_nonneg (by linarith)]
      linarith
    have h1 := hklip k t (g m : ℝ)
    have h2 := hk m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le))
    have h3 : |h (g m : ℝ) - h t| ≤ |t - (g m : ℝ)| := by
      rw [abs_sub_comm t (g m : ℝ)]; exact hlip (g m : ℝ) t
    linarith [abs_sub_le (hseq k t) (hseq k (g m : ℝ)) (h t),
      abs_sub_le (hseq k (g m : ℝ)) (h (g m : ℝ)) (h t)]
  have htStar_mem : tStar ∈ Set.Icc (-(R : ℝ)) (R : ℝ) :=
    ⟨by linarith [(abs_lt.mp htR).1], by linarith [(abs_lt.mp htR).2]⟩
  have hbd_ev : ∀ᶠ k in atTop,
      hseq k tStar < hseq k (-(R : ℝ)) ∧ hseq k tStar < hseq k (R : ℝ) := by
    filter_upwards [hunif 1 zero_lt_one] with k hk
    have h0 := abs_lt.mp (hk tStar htStar_mem)
    have hneg := abs_lt.mp (hk (-(R : ℝ)) ⟨le_rfl, by linarith [Nat.cast_nonneg (α := ℝ) R]⟩)
    have hpos := abs_lt.mp (hk (R : ℝ) ⟨by linarith [Nat.cast_nonneg (α := ℝ) R], le_rfl⟩)
    exact ⟨by linarith, by linarith⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [← Filter.eventually_atTop]
  filter_upwards [hbd_ev, hunif (ε / 2) (half_pos hε)] with k ⟨hneg_gt, hpos_gt⟩ hunif_k
  have hout : ∀ t : ℝ, t ∉ Set.Icc (-(R : ℝ)) (R : ℝ) → hseq k tStar ≤ hseq k t := by
    intro t ht
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht_lo | ht_hi
    · have hc : ∀ {a b x y : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
          hseq k (-(a * x + b * y)) ≤ a * hseq k (-x) + b * hseq k (-y) := by
        intro a b x y ha hb hab
        rw [(by ring : -(a * x + b * y) = a * (-x) + b * (-y))]; exact hconv k ha hb hab
      simpa using convex_le_of_between (f := fun x ↦ hseq k (-x)) hc (x := -tStar) (m := (R : ℝ))
        (y := -t) (by linarith [(abs_lt.mp htR).1]) (by linarith) (by simpa using hneg_gt)
    · exact convex_le_of_between (hconv k) (by linarith [(abs_lt.mp htR).2]) ht_hi hpos_gt
  have hall_lo : ∀ t : ℝ, h tStar - ε / 2 ≤ hseq k t := fun t ↦ by
    by_cases ht : t ∈ Set.Icc (-(R : ℝ)) (R : ℝ)
    · linarith [(abs_lt.mp (hunif_k t ht)).1, hmin t]
    · linarith [(abs_lt.mp (hunif_k tStar htStar_mem)).1, hout t ht]
  have hi_lo : h tStar - ε / 2 ≤ ⨅ t : ℝ, hseq k t := le_ciInf hall_lo
  have hi_hi : (⨅ t : ℝ, hseq k t) ≤ h tStar + ε / 2 :=
    (ciInf_le ⟨h tStar - ε / 2, by rintro _ ⟨t, rfl⟩; exact hall_lo t⟩ tStar).trans
      (by linarith [(abs_lt.mp (hunif_k tStar htStar_mem)).2])
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Pairwise almost-sure convergence of the empirical two-token CVaR detection gap to the
population quantile tail integral `quantileTailIntegral μ lam` (`appendix.tex:786-883`). -/
theorem tendsto_twoToken_detectionGap_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {Δ : ℕ → Ω → ℝ} (hmeas : ∀ s, AEMeasurable (Δ s) P)
    (hmap : ∀ s, P.map (Δ s) = μ)
    (hindep : Pairwise fun s₁ s₂ ↦ IndepFun (Δ s₁) (Δ s₂) P)
    (hint : Integrable id μ) (hmean : ∫ x, x ∂μ = 0)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k : ℕ ↦
        (⨅ t : ℝ, (lam * t + ((k + 1 : ℝ)⁻¹) * ∑ s : Fin (k + 1), max (Δ s.1 ω - t) 0)) -
          lam * (((k + 1 : ℝ)⁻¹) * ∑ s : Fin (k + 1), Δ s.1 ω))
      atTop (𝓝 (quantileTailIntegral μ lam)) := by
  have hint0 : Integrable (Δ 0) P :=
    (integrable_map_measure aestronglyMeasurable_id (hmeas 0)).mp (by rw [hmap 0]; exact hint)
  have hident : ∀ s, IdentDistrib (Δ s) (Δ 0) P P := fun s ↦
    ⟨hmeas s, hmeas 0, by rw [hmap s, hmap 0]⟩
  have hmean0 : ∫ ω, Δ 0 ω ∂P = 0 := by
    rw [← hmean, ← hmap 0]
    exact (integral_map (hmeas 0) aestronglyMeasurable_id).symm
  have hsl_mean : ∀ᵐ ω ∂P, Tendsto
      (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹) * ∑ s : Fin (k + 1), Δ s.1 ω) atTop (𝓝 0) := by
    filter_upwards [strong_law_ae_real Δ hint0 hindep hident] with ω hω
    rw [hmean0] at hω
    refine (hω.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    rw [div_eq_inv_mul, Fin.sum_univ_eq_sum_range (fun s ↦ Δ s ω)]
  have hsl_rat : ∀ q : ℚ, ∀ᵐ ω ∂P, Tendsto
      (fun k : ℕ ↦ lam * (q : ℝ) + ((k + 1 : ℝ)⁻¹) *
        ∑ s : Fin (k + 1), max (Δ s.1 ω - (q : ℝ)) 0)
      atTop (𝓝 (lam * (q : ℝ) + ∫ x, max (x - (q : ℝ)) 0 ∂μ)) := by
    intro q
    let g : ℝ → ℝ := fun x ↦ max (x - (q : ℝ)) 0
    have hg_meas : Measurable g := (measurable_id.sub measurable_const).max measurable_const
    have hg_int0 : Integrable (g ∘ Δ 0) P :=
      (integrable_map_measure hg_meas.aestronglyMeasurable (hmeas 0)).mp (by
        rw [hmap 0]; exact (hint.sub (integrable_const (q : ℝ))).sup (integrable_const 0))
    have hg_mean0 : ∫ ω, (g ∘ Δ 0) ω ∂P = ∫ x, g x ∂μ := by
      rw [← hmap 0, integral_map (hmeas 0) hg_meas.aestronglyMeasurable]
      rfl
    filter_upwards [strong_law_ae_real (fun s ↦ g ∘ Δ s) hg_int0
      (fun _ _ hne ↦ (hindep hne).comp hg_meas hg_meas)
      (fun s ↦ (hident s).comp hg_meas)] with ω hω
    rw [hg_mean0] at hω
    refine ((hω.comp (tendsto_add_atTop_nat 1)).const_add (lam * (q : ℝ))).congr fun k ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, g]
    rw [div_eq_inv_mul, Fin.sum_univ_eq_sum_range (fun s ↦ max (Δ s ω - (q : ℝ)) 0)]
  have hleast := isLeast_cvar_quantileTailIntegral μ hint hlam
  let h : ℝ → ℝ := fun t ↦ lam * t + ∫ x, max (x - t) 0 ∂μ
  let tStar : ℝ := μ.quantile (1 - lam)
  have htStar_eq : h tStar = quantileTailIntegral μ lam := cvarPop_at_quantile μ hint hlam
  have hcoerc_neg : ∀ t : ℝ, -(1 - lam) * t ≤ h t := fun t ↦ by
    have hle : ∫ x, (x - t) ∂μ ≤ ∫ x, max (x - t) 0 ∂μ :=
      integral_mono (hint.sub (integrable_const t))
        ((hint.sub (integrable_const t)).sup (integrable_const 0)) fun _ ↦ le_max_left _ _
    have hev : ∫ x, (x - t) ∂μ = -t := by
      have hint' : Integrable (fun x : ℝ ↦ x) μ := hint
      rw [integral_sub hint' (integrable_const t), integral_const, probReal_univ, one_smul,
        hmean, zero_sub]
    dsimp only [h]
    linarith
  have hcoerc : ∃ R : ℕ, 0 < R ∧ |tStar| < (R : ℝ) ∧
      h tStar + 2 < h (R : ℝ) ∧ h tStar + 2 < h (-(R : ℝ)) := by
    let B : ℝ := max (max (|tStar| + 1) ((h tStar + 3) / lam)) ((h tStar + 3) / (1 - lam))
    obtain ⟨R, hR⟩ := exists_nat_gt (max B 1)
    have hRB : B < R := (le_max_left B 1).trans_lt hR
    refine ⟨R, by exact_mod_cast (zero_lt_one.trans ((le_max_right B 1).trans_lt hR)), ?_, ?_, ?_⟩
    · linarith [(le_max_left _ _).trans (le_max_left _ _) |>.trans_lt hRB]
    · have h1 : h tStar + 3 < (R : ℝ) * lam := (div_lt_iff₀ hlam.1).mp
        (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hRB)
      have hnonneg : 0 ≤ ∫ x, max (x - (R : ℝ)) 0 ∂μ := integral_nonneg fun _ ↦ le_max_right _ _
      dsimp only [h]; linarith
    · have h1 : h tStar + 3 < (R : ℝ) * (1 - lam) :=
        (div_lt_iff₀ (sub_pos.mpr hlam.2)).mp ((le_max_right _ _).trans_lt hRB)
      linarith [hcoerc_neg (-(R : ℝ))]
  filter_upwards [hsl_mean, ae_all_iff.mpr hsl_rat] with ω hω_mean hω_rat
  have hci : Tendsto (fun k : ℕ ↦
      ⨅ t : ℝ, (lam * t + ((k + 1 : ℝ)⁻¹) * ∑ s : Fin (k + 1), max (Δ s.1 ω - t) 0))
      atTop (𝓝 (quantileTailIntegral μ lam)) := by
    rw [← htStar_eq]
    refine tendsto_iInf_of_convex_lip_rat
      (fun t ↦ by rw [htStar_eq]; exact hleast.2 ⟨t, rfl⟩)
      (cvarPop_lip μ hint hlam.1.le hlam.2.le)
      (fun k t₁ t₂ ↦ by
        simpa [Nat.cast_add, Nat.cast_one] using
          cvarEmp_lip (Nat.succ_pos k) hlam.1.le hlam.2.le (fun s : Fin (k + 1) ↦ Δ s.1 ω) t₁ t₂)
      (fun k {_ _ _ _} ha hb hab ↦ by
        simpa [Nat.cast_add, Nat.cast_one] using
          cvarEmp_convex (k := k + 1) lam (fun s : Fin (k + 1) ↦ Δ s.1 ω) ha hb hab)
      hcoerc hω_rat
  simpa using hci.sub (hω_mean.const_mul lam)

/-- Finite $(k + 1)$-column sample score matrix extracted from a random score sequence `Z`. -/
def sampleMatrix {Ω ι : Type*} (Z : ℕ → ι → Ω → ℝ) (k : ℕ) (ω : Ω) : ι → Fin (k + 1) → ℝ :=
  fun i s ↦ Z s.1 i ω

lemma sampleMatrix_def {Ω ι : Type*} (Z : ℕ → ι → Ω → ℝ) (k : ℕ) (ω : Ω) :
    sampleMatrix Z k ω = fun i s ↦ Z s.1 i ω := rfl

/-- **Theorem 4 (`thm:detection-lb-informal` / `thm:detection_gap_asymptotic`,
`neurips_2025.tex:1271-1277`, `appendix.tex:722-890`)**: for any fixed finite vocabulary
with $|\iota| \ge 2$, $\lambda \in [1/2, 1)$, and score matrices with pairwise independent columns
whose pairwise token differences $Z_s(i) - Z_s(j)$ ($i \neq j$) share an integrable law `μΔ`,
the worst-case detection gap converges almost surely to `quantileTailIntegral μΔ lam`. -/
theorem tendsto_worstCaseDetectionGap_ae {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nontrivial ι] {P : Measure Ω} {μΔ : Measure ℝ}
    [IsProbabilityMeasure μΔ] {Z : ℕ → ι → Ω → ℝ}
    (hmeas : ∀ s i, Measurable (Z s i))
    (hindep : Pairwise fun s₁ s₂ ↦ IndepFun (fun ω i ↦ Z s₁ i ω) (fun ω i ↦ Z s₂ i ω) P)
    (hmap : ∀ s i j, i ≠ j → P.map (fun ω ↦ Z s i ω - Z s j ω) = μΔ)
    (hint : Integrable id μΔ) {lam : ℝ} (hlam : lam ∈ Set.Ico (1 / 2 : ℝ) 1) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ worstCaseDetectionGap (sampleMatrix Z k ω) lam)
      atTop (𝓝 (quantileTailIntegral μΔ lam)) := by
  have hlam0 : 0 < lam := by linarith [hlam.1]
  have hlam1 : lam < 1 := hlam.2
  have hmean : ∫ x, x ∂μΔ = 0 := by
    obtain ⟨i₀, j₀, hij₀⟩ := exists_pair_ne ι
    have hm1 : Measurable (fun ω ↦ Z 0 i₀ ω - Z 0 j₀ ω) := (hmeas 0 i₀).sub (hmeas 0 j₀)
    have hm2 : Measurable (fun ω ↦ Z 0 j₀ ω - Z 0 i₀ ω) := (hmeas 0 j₀).sub (hmeas 0 i₀)
    have h1 : ∫ x, x ∂μΔ = ∫ ω, (Z 0 i₀ ω - Z 0 j₀ ω) ∂P := by
      rw [← hmap 0 i₀ j₀ hij₀]
      exact integral_map hm1.aemeasurable aestronglyMeasurable_id
    have h2 : ∫ x, x ∂μΔ = ∫ ω, (Z 0 j₀ ω - Z 0 i₀ ω) ∂P := by
      rw [← hmap 0 j₀ i₀ hij₀.symm]
      exact integral_map hm2.aemeasurable aestronglyMeasurable_id
    have hneg : ∫ ω, (Z 0 j₀ ω - Z 0 i₀ ω) ∂P = -(∫ ω, (Z 0 i₀ ω - Z 0 j₀ ω) ∂P) := by
      rw [← integral_neg]; congr 1; funext ω; ring
    linarith
  have hpair : ∀ (p : ι × ι) (hp : p.1 ≠ p.2), ∀ᵐ ω ∂P, Tendsto
      (fun k : ℕ ↦ detectionGapAt (sampleMatrix Z k ω)
        (spikeDist p.1 p.2 hp lam hlam0.le hlam1.le))
      atTop (𝓝 (quantileTailIntegral μΔ lam)) := by
    intro p hp
    have hφ : Measurable (fun v : ι → ℝ ↦ v p.1 - v p.2) :=
      (measurable_pi_apply p.1).sub (measurable_pi_apply p.2)
    filter_upwards [tendsto_twoToken_detectionGap_ae
      (Δ := fun s ω ↦ Z s p.1 ω - Z s p.2 ω)
      (fun s ↦ ((hmeas s p.1).sub (hmeas s p.2)).aemeasurable)
      (fun s ↦ hmap s p.1 p.2 hp) (fun _ _ hne ↦ (hindep hne).comp hφ hφ)
      hint hmean ⟨hlam0, hlam1⟩] with ω hω
    refine hω.congr fun k ↦ ?_
    rw [detectionGapAt_spike_eq_iInf_cvar]
    simp only [sampleMatrix, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  classical
  let off : Finset (ι × ι) := Finset.offDiag (Finset.univ : Finset ι)
  have hall : ∀ᵐ ω ∂P, ∀ p ∈ off, Tendsto
      (fun k : ℕ ↦ if h : p.1 ≠ p.2 then
          detectionGapAt (sampleMatrix Z k ω) (spikeDist p.1 p.2 h lam hlam0.le hlam1.le)
        else 0)
      atTop (𝓝 (quantileTailIntegral μΔ lam)) :=
    (Filter.eventually_all_finset off).mpr fun p hp ↦ by
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      filter_upwards [hpair p hne] with ω hω
      simpa [hne] using hω
  filter_upwards [hall] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Filter.eventually_all_finset off).mpr fun p hp ↦
    (hω p hp).eventually (Metric.ball_mem_nhds _ hε))
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨i, j, hij, heq, _⟩ :=
    exists_spike_eq_worstCaseDetectionGap (sampleMatrix Z k ω) hlam.1 hlam1.le
  have hd := hN k hk (i, j) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩)
  simpa [hij, heq] using hd

/-- **Theorem 4 (i.i.d. entry specialization)**: when all score entries `Z s i` are mutually
independent and identically distributed with integrable marginal law `P_F`, the worst-case
detection gap converges almost surely to `quantileTailIntegral μΔ lam`, where `μΔ` is the
difference law `(P_F.prod P_F).map (fun p ↦ p.1 - p.2)`. -/
theorem tendsto_worstCaseDetectionGap_ae_of_iid {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nontrivial ι] {P : Measure Ω} [IsProbabilityMeasure P] {P_F : Measure ℝ}
    [IsProbabilityMeasure P_F] {Z : ℕ → ι → Ω → ℝ}
    (hmeas : ∀ s i, Measurable (Z s i))
    (hindep : iIndepFun (fun p : ℕ × ι ↦ Z p.1 p.2) P)
    (hmap : ∀ s i, P.map (Z s i) = P_F)
    (hint : Integrable id P_F) {lam : ℝ} (hlam : lam ∈ Set.Ico (1 / 2 : ℝ) 1) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ worstCaseDetectionGap (sampleMatrix Z k ω) lam)
      atTop (𝓝 (quantileTailIntegral ((P_F.prod P_F).map fun p : ℝ × ℝ ↦ p.1 - p.2) lam)) := by
  classical
  let subMap : ℝ × ℝ → ℝ := fun p ↦ p.1 - p.2
  have hsub_meas : Measurable subMap := measurable_fst.sub measurable_snd
  let μΔ : Measure ℝ := (P_F.prod P_F).map subMap
  have : IsProbabilityMeasure μΔ :=
    (Measure.isProbabilityMeasure_map_iff hsub_meas.aemeasurable).mpr inferInstance
  have hcol_indep : Pairwise fun s₁ s₂ ↦
      IndepFun (fun ω i ↦ Z s₁ i ω) (fun ω i ↦ Z s₂ i ω) P := fun s₁ s₂ hne ↦ by
    let S₁ : Finset (ℕ × ι) := Finset.univ.image fun i : ι ↦ (s₁, i)
    let S₂ : Finset (ℕ × ι) := Finset.univ.image fun i : ι ↦ (s₂, i)
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, h2⟩
      exact hne (congrArg Prod.fst h2).symm
    exact (hindep.indepFun_finset S₁ S₂ hdisj (fun p ↦ hmeas p.1 p.2)).comp
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨(s₁, i),
        Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩ : S₁))
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨(s₂, i),
        Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩ : S₂))
  have hdiff_map : ∀ s i j, i ≠ j → P.map (fun ω ↦ Z s i ω - Z s j ω) = μΔ := fun s i j hij ↦ by
    have hprod : P.map (fun ω ↦ (Z s i ω, Z s j ω)) = P_F.prod P_F := by
      calc P.map (fun ω ↦ (Z s i ω, Z s j ω))
          = (P.map (Z s i)).prod (P.map (Z s j)) :=
            (indepFun_iff_map_prod_eq_prod_map_map (hmeas s i).aemeasurable
              (hmeas s j).aemeasurable).mp
              (hindep.indepFun (show (s, i) ≠ (s, j) from fun h ↦ hij (congrArg Prod.snd h)))
        _ = P_F.prod P_F := by rw [hmap s i, hmap s j]
    change P.map (subMap ∘ fun ω ↦ (Z s i ω, Z s j ω)) = μΔ
    rw [← Measure.map_map hsub_meas ((hmeas s i).prodMk (hmeas s j)), hprod]
  have hint_μΔ : Integrable id μΔ := by
    rw [integrable_map_measure aestronglyMeasurable_id hsub_meas.aemeasurable]
    exact (hint.comp_fst P_F).sub (hint.comp_snd P_F)
  exact tendsto_worstCaseDetectionGap_ae hmeas hcol_indep hdiff_map hint_μΔ hlam

end AsymptoticDetectionGap

/-! ### Heavier-tail monotonicity (`appendix.tex:893-914`) -/

section TailMonotonicity

/-- Reversed CDF order (stochastic dominance) implies pointwise quantile dominance on `(0, 1)`. -/
theorem quantile_le_of_cdf_le {μ₁ μ₂ : Measure ℝ}
    (hcdf : ∀ x : ℝ, cdf μ₂ x ≤ cdf μ₁ x) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    μ₁.quantile u ≤ μ₂.quantile u :=
  (Measure.cdf_le_iff_quantile_le μ₁ μ₂).mp hcdf u hu.1 hu.2

/-- **Heavier-tail monotonicity (`appendix.tex:893-914`)**: if `μ₂` stochastically dominates `μ₁`
($F_{\mu_2}(x) \le F_{\mu_1}(x)$ for all $x$, equivalently $1 - F_{\mu_1}(x) \le 1 - F_{\mu_2}(x)$),
then `quantileTailIntegral μ₁ lam ≤ quantileTailIntegral μ₂ lam` for every `lam ∈ (0, 1)`. -/
theorem quantileTailIntegral_mono_of_cdf_le {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (h1 : Integrable id μ₁) (h2 : Integrable id μ₂)
    (hcdf : ∀ x : ℝ, cdf μ₂ x ≤ cdf μ₁ x) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    quantileTailIntegral μ₁ lam ≤ quantileTailIntegral μ₂ lam := by
  rw [quantileTailIntegral_def, quantileTailIntegral_def]
  exact setIntegral_mono_on (integrableOn_quantile_Ioo_sub μ₁ h1 hlam)
    (integrableOn_quantile_Ioo_sub μ₂ h2 hlam) measurableSet_Ioo fun u hu ↦
      quantile_le_of_cdf_le hcdf ⟨by linarith [hlam.2, hu.1], hu.2⟩

/-- Explicit right-tail formulation of heavier-tail monotonicity:
`1 - cdf μ₁ x ≤ 1 - cdf μ₂ x` implies `quantileTailIntegral μ₁ lam ≤ quantileTailIntegral μ₂ lam`.
-/
theorem quantileTailIntegral_mono_of_tail_le {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (h1 : Integrable id μ₁) (h2 : Integrable id μ₂)
    (htail : ∀ x : ℝ, 1 - cdf μ₁ x ≤ 1 - cdf μ₂ x) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    quantileTailIntegral μ₁ lam ≤ quantileTailIntegral μ₂ lam :=
  quantileTailIntegral_mono_of_cdf_le h1 h2 (fun x ↦ by linarith [htail x]) hlam

/-- Local upper-tail formulation (`appendix.tex:895-905`): right-tail dominance for all
$x \ge Q_{\mu_2}(1 - \lambda)$ already suffices to conclude
$\int_{1-\lambda}^1 Q_{\mu_1}(u)\,du \le \int_{1-\lambda}^1 Q_{\mu_2}(u)\,du$. -/
theorem quantileTailIntegral_mono_of_upper_tail {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (h1 : Integrable id μ₁) (h2 : Integrable id μ₂)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (htail : ∀ x : ℝ, μ₂.quantile (1 - lam) ≤ x → 1 - cdf μ₁ x ≤ 1 - cdf μ₂ x) :
    quantileTailIntegral μ₁ lam ≤ quantileTailIntegral μ₂ lam := by
  rw [quantileTailIntegral_def, quantileTailIntegral_def]
  refine setIntegral_mono_on (integrableOn_quantile_Ioo_sub μ₁ h1 hlam)
    (integrableOn_quantile_Ioo_sub μ₂ h2 hlam) measurableSet_Ioo fun u hu ↦ ?_
  have hu0 : 0 < u := by linarith [hlam.2, hu.1]
  have hge : μ₂.quantile (1 - lam) ≤ μ₂.quantile u :=
    μ₂.monotoneOn_quantile ⟨by linarith [hlam.2], by linarith [hlam.1]⟩ ⟨hu0, hu.2⟩ hu.1.le
  rw [Measure.quantile_le_iff μ₁ hu0 hu.2]
  exact (Measure.le_cdf_quantile μ₂ hu.2).trans (by linarith [htail (μ₂.quantile u) hge])

end TailMonotonicity

end Papers.arxiv_2506_06409
