module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadim A. Mottu, "Real Time Proportional
   Throughput Maximization: How much advance notice should you give your scheduler?",
   arXiv:2511.16023, https://arxiv.org/abs/2511.16023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16023.AlgorithmAOffRefutation
public import Papers.arxiv_2511_16023.Thresh2Alg

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive Competitive Ratio of `thresh2Alg` and Refutation of Corollary 2.4

Proves that the genuine causal online algorithm `thresh2Alg` (constructed in `Thresh2Alg.lean`)
achieves a strictly positive competitive ratio `1 / (3 + 2 * max 2 (1 / t))` for every `t > 0`.
Combined with `algorithmAOff_not_competitive` (showing Algorithm 1 `A_Off` has asymptotic
competitive ratio `0` on `t ∈ (0, 1]`), this refutes Corollary 2.4 (`main.tex:322-324`) of
Nadim A. Mottu, *"Real Time Proportional Throughput Maximization: How much advance notice should you
give your scheduler?"* (`arXiv:2511.16023`), proving `A_Off` strictly suboptimal among causal
online algorithms.

## Main results

- `Papers.arxiv_2511_16023.thresh2Alg_ratio_bound`: for every `t > 0` and every `t`-advance-notice
  job sequence `Js`, `optValue Js ≤ (3 + 2 * max 2 (1 / t)) * algValue thresh2Alg Js`.
- `Papers.arxiv_2511_16023.thresh2Alg_competitive`: `thresh2Alg` achieves competitive ratio
  `1 / (3 + 2 * max 2 (1 / t))` for every `t > 0`.
- `Papers.arxiv_2511_16023.corollary_2_4_strictly_suboptimal`: for every `OfflineOptimalOracle`
  and every `t ∈ (0, 1]`, there exists a causal `OnlineAlgorithm` achieving a strictly positive
  competitive ratio `c > 0` that `algorithmAOff off` fails to achieve, refuting Corollary 2.4
  (`main.tex:322-324`).
- `Papers.arxiv_2511_16023.nonvacuity_thresh2Alg`: unconditional non-degenerate witness on a
  2-job `1`-advance-notice instance.

## References

- Nadim A. Mottu, *Real Time Proportional Throughput Maximization: How much advance notice should
  you give your scheduler?*, `arXiv:2511.16023`.
-/

public section

namespace Papers.arxiv_2511_16023

open MeasureTheory

/-! ### Interval-Covering Region and Lebesgue Measure Bound -/

private noncomputable def thresh2CoverI1 (Js : List Job) (M : ℝ) (final : Fin Js.length → Option ℝ)
    (j : Fin Js.length) : Set ℝ :=
  match final j with
  | none => ∅
  | some s => Set.Ioo (s - M * (Js[j]).p) (s + (1 + M) * (Js[j]).p)

private noncomputable def thresh2CoverI3 (Js : List Job) (final : Fin Js.length → Option ℝ)
    (j : Fin Js.length) : Set ℝ :=
  match final j with
  | none => ∅
  | some s =>
    let τ₁ : ℝ := s + (Js[j]).p
    match thresh2BestReady Js (execBefore final τ₁) τ₁ with
    | none => ∅
    | some j' =>
      match thresh2Blocker Js (execBefore final τ₁) τ₁ j' with
      | none => ∅
      | some k' => Set.Ioc ((Js[k']).r - (Js[k']).p - (Js[j]).p) ((Js[k']).r - (Js[k']).p)

private noncomputable def thresh2CoverU (Js : List Job) (M : ℝ)
    (final : Fin Js.length → Option ℝ) : Set ℝ :=
  ⋃ j : Fin Js.length, (thresh2CoverI1 Js M final j ∪ thresh2CoverI3 Js final j)

private theorem thresh2CoverU_volume_le (Js : List Job) {M : ℝ} (hM : 0 ≤ M)
    (final : Fin Js.length → Option ℝ) :
    volume (thresh2CoverU Js M final) ≤
      ENNReal.ofReal ((2 + 2 * M) * scheduleValue Js final) := by
  classical
  have hsub : volume (thresh2CoverU Js M final) ≤
      ∑ j : Fin Js.length, volume (thresh2CoverI1 Js M final j ∪ thresh2CoverI3 Js final j) := by
    unfold thresh2CoverU
    simpa only [Finset.mem_univ, Set.iUnion_true] using
      measure_biUnion_finset_le (μ := volume) (Finset.univ : Finset (Fin Js.length))
        (fun j ↦ thresh2CoverI1 Js M final j ∪ thresh2CoverI3 Js final j)
  have hterm : ∀ j : Fin Js.length,
      volume (thresh2CoverI1 Js M final j ∪ thresh2CoverI3 Js final j) ≤
      ENNReal.ofReal (if (final j).isSome then (2 + 2 * M) * (Js[j]).p else 0) := by
    intro j
    cases hj : final j with
    | none =>
      simp [thresh2CoverI1, thresh2CoverI3, hj]
    | some s =>
      have h1 : volume (thresh2CoverI1 Js M final j) =
          ENNReal.ofReal ((1 + 2 * M) * (Js[j]).p) := by
        simp only [thresh2CoverI1, hj, Real.volume_Ioo]
        congr 1
        ring
      have h3 : volume (thresh2CoverI3 Js final j) ≤ ENNReal.ofReal ((Js[j]).p) := by
        unfold thresh2CoverI3
        rw [hj]
        dsimp only
        cases thresh2BestReady Js (execBefore final (s + (Js[j]).p)) (s + (Js[j]).p) with
        | none => simp
        | some j' =>
          dsimp only
          cases thresh2Blocker Js (execBefore final (s + (Js[j]).p)) (s + (Js[j]).p) j' with
          | none => simp
          | some k' =>
            dsimp only
            rw [Real.volume_Ioc]
            have heq : ((Js[k']).r - (Js[k']).p) - ((Js[k']).r - (Js[k']).p - (Js[j]).p) =
                (Js[j]).p := by ring
            rw [heq]
      simp only [Option.isSome_some, ↓reduceIte]
      have hrhs : (2 + 2 * M) * (Js[j]).p = (1 + 2 * M) * (Js[j]).p + (Js[j]).p := by ring
      rw [hrhs]
      calc volume (thresh2CoverI1 Js M final j ∪ thresh2CoverI3 Js final j)
          ≤ volume (thresh2CoverI1 Js M final j) + volume (thresh2CoverI3 Js final j) :=
            measure_union_le _ _
        _ ≤ ENNReal.ofReal ((1 + 2 * M) * (Js[j]).p) + ENNReal.ofReal ((Js[j]).p) :=
            add_le_add (le_of_eq h1) h3
        _ = ENNReal.ofReal ((1 + 2 * M) * (Js[j]).p + (Js[j]).p) := by
            rw [← ENNReal.ofReal_add (by nlinarith [(Js[j]).hp]) (Js[j]).hp]
  have hsum_le : (∑ j : Fin Js.length,
      volume (thresh2CoverI1 Js M final j ∪ thresh2CoverI3 Js final j)) ≤
      ∑ j : Fin Js.length,
        ENNReal.ofReal (if (final j).isSome then (2 + 2 * M) * (Js[j]).p else 0) :=
    Finset.sum_le_sum fun j _ ↦ hterm j
  have hsum_eq : (∑ j : Fin Js.length,
      ENNReal.ofReal (if (final j).isSome then (2 + 2 * M) * (Js[j]).p else 0)) =
      ENNReal.ofReal ((2 + 2 * M) * scheduleValue Js final) := by
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · congr 1
      rw [scheduleValue_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    · intro j _
      split_ifs
      · nlinarith [(Js[j]).hp]
      · exact le_rfl
  exact le_trans hsub (hsum_eq ▸ hsum_le)

/-! ### Strong-Induction Covering Lemma for Feasible Jobs and Optimal Intervals -/

/-- Inductive step helper when `thresh2Alg` is strictly busy at `r_k` (`s < r_k < s + p_j`). -/
private theorem thresh2_E_step_busy {t : ℝ} (ht : 0 < t) {Js : List Job}
    (hadv : AllAdvanceNotice t Js) {k j : Fin Js.length} {s : ℝ}
    (hk_feas : (Js[k]).r + (Js[k]).p ≤ (Js[k]).d) (hk_pos : 0 < (Js[k]).p)
    (hfj : thresh2Run Js j = some s) (hs_lt : s < (Js[k]).r) (hr_lt_end : (Js[k]).r < s + (Js[j]).p)
    (hih : ∀ k' : Fin Js.length, (Js[k]).p < (Js[k']).p →
      (Js[k']).r + (Js[k']).p ≤ (Js[k']).d → 0 < (Js[k']).p →
      Set.Ioo ((Js[k']).r - (Js[k']).p) ((Js[k']).r + (Js[k']).p / 2) ⊆
        thresh2CoverU Js (max 2 (1 / t)) (thresh2Run Js)) :
    Set.Ioo ((Js[k]).r - (Js[k]).p) ((Js[k]).r + (Js[k]).p / 2) ⊆
      thresh2CoverU Js (max 2 (1 / t)) (thresh2Run Js) := by
  let M : ℝ := max 2 (1 / t)
  let final := thresh2Run Js
  have hM2 : 2 ≤ M := le_max_left 2 (1 / t)
  have hMt : 1 / t ≤ M := le_max_right 2 (1 / t)
  rcases thresh2Run_char Js with ⟨hval, hpos, hE1, hE2⟩
  have hv := isValidSchedule_iff.mp hval
  have hadv_k : t * (Js[k]).p ≤ (Js[k]).r - (Js[k]).a :=
    hasAdvanceNotice_iff.mp ((allAdvanceNotice_iff.mp hadv) (Js[k]) (List.getElem_mem k.2))
  by_cases hsmall : (Js[k]).p ≤ M * (Js[j]).p
  · intro x hx
    refine Set.mem_iUnion.mpr ⟨j, Or.inl ?_⟩
    simp only [thresh2CoverI1, hfj, Set.mem_Ioo]
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  · push Not at hsmall
    have hpj_pos : 0 < (Js[j]).p := hpos j s hfj
    have h2p : 2 * (Js[j]).p < (Js[k]).p := by nlinarith
    have htp : (Js[j]).p < t * (Js[k]).p := by
      have h1 : (1 / t) * (Js[j]).p < (Js[k]).p := by nlinarith
      have h2 : (Js[j]).p / t < (Js[k]).p := by
        have := one_div_mul_eq_div t (Js[j]).p
        linarith
      have h3 := (div_lt_iff₀ ht).mp h2
      linarith
    have hka_lt_s : (Js[k]).a < s := by linarith
    have hkj_ne : k ≠ j := fun h ↦ by subst h; linarith [(hv.1 k s hfj).1]
    have hk_unstarted_s : execBefore final s k = none := by
      cases hfk : final k with
      | none => exact execBefore_none hfk
      | some sk => exact execBefore_of_le hfk (by linarith [(hv.1 k sk hfk).1])
    have hnot_blk := (hE1 j s hfj).2.2 k
    have hfeas_end : s + (Js[j]).p + (Js[k]).p ≤ (Js[k]).d := by
      by_contra hlt
      push Not at hlt
      apply hnot_blk
      rw [isBlocker_iff]
      refine ⟨hk_unstarted_s, hkj_ne, le_of_lt hka_lt_s, ?_, h2p, hlt⟩
      rwa [max_eq_right (le_of_lt hs_lt)]
    let τ₁ : ℝ := s + (Js[j]).p
    have hk_unstarted_τ₁ : execBefore final τ₁ k = none := by
      cases hfk : final k with
      | none => exact execBefore_none hfk
      | some sk =>
        have hle_rk : (Js[k]).r ≤ sk := (hv.1 k sk hfk).1
        have hdisj := hv.2 j k s sk hkj_ne.symm hfj hfk
        rcases (Job.disjoint_execInterval_iff hpj_pos hk_pos).mp hdisj with h1 | h2
        · exact execBefore_of_le hfk h1
        · exfalso; linarith
    have hk_ready_τ₁ : IsReady Js (execBefore final τ₁) τ₁ k :=
      isReady_iff.mpr ⟨hk_unstarted_τ₁, by linarith, le_of_lt hr_lt_end, hfeas_end, hk_pos⟩
    have hno_strict_cover : ∀ u su, final u = some su →
        ¬ (su < τ₁ ∧ τ₁ < su + (Js[u]).p) := by
      intro u su hfu ⟨h1, h2⟩
      by_cases huj : u = j
      · subst huj
        have := Option.some.inj (hfj.symm.trans hfu)
        subst this; linarith
      · have hdisj := hv.2 j u s su (Ne.symm huj) hfj hfu
        rcases (Job.disjoint_execInterval_iff hpj_pos (hpos u su hfu)).mp hdisj with ha | hb
        · linarith
        · linarith
    by_cases hstart_τ₁ : ∃ j₂, final j₂ = some τ₁
    · rcases hstart_τ₁ with ⟨j₂, hfj₂⟩
      have hp_le2 : (Js[k]).p ≤ (Js[j₂]).p := (hE1 j₂ τ₁ hfj₂).2.1 k hk_ready_τ₁
      dsimp only [final] at hfj₂
      intro x hx
      refine Set.mem_iUnion.mpr ⟨j₂, Or.inl ?_⟩
      simp only [thresh2CoverI1, hfj₂, Set.mem_Ioo]
      exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    · push Not at hstart_τ₁
      have hidle_τ₁ : ∀ u su, final u = some su → ¬ (su ≤ τ₁ ∧ τ₁ < su + (Js[u]).p) := by
        intro u su hfu ⟨h1, h2⟩
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · exact hstart_τ₁ u hfu
        · exact hno_strict_cover u su hfu ⟨hlt, h2⟩
      obtain ⟨j', k', hbest', hblk'⟩ := hE2 τ₁ (Or.inr ⟨j, s, hfj, rfl⟩) hidle_τ₁
        ⟨k, hk_ready_τ₁⟩
      rcases thresh2BestReady_spec.2 j' hbest' with ⟨hj'_ready, hj'_max⟩
      have hk'_blk := thresh2Blocker_some_spec hblk'
      have hk'_blk' := isBlocker_iff.mp hk'_blk
      have hp_kj' : (Js[k]).p ≤ (Js[j']).p := hj'_max k hk_ready_τ₁
      have hp_j'k' : 2 * (Js[j']).p < (Js[k']).p := hk'_blk'.2.2.2.2.1
      have hp_kk' : (Js[k]).p < (Js[k']).p := by linarith
      have hp_k'_pos : 0 < (Js[k']).p := by linarith
      have hτ₁_lt_rk' : τ₁ < (Js[k']).r := blocker_lt_r hj'_ready hj'_max hk'_blk
      have hk'_feas : (Js[k']).r + (Js[k']).p ≤ (Js[k']).d := by
        have h := hk'_blk'.2.2.2.1
        rwa [max_eq_right (le_of_lt hτ₁_lt_rk')] at h
      have hrk'_lt : (Js[k']).r < τ₁ + (Js[j']).p := by linarith [hk'_blk'.2.2.2.2.2]
      have hE_k' := hih k' hp_kk' hk'_feas hp_k'_pos
      intro x hx
      by_cases hright : (Js[k']).r - (Js[k']).p < x
      · exact hE_k' ⟨hright, by linarith [hx.2]⟩
      · push Not at hright
        refine Set.mem_iUnion.mpr ⟨j, Or.inr ?_⟩
        unfold thresh2CoverI3
        rw [hfj]
        dsimp only
        change x ∈ match thresh2BestReady Js (execBefore (thresh2Run Js) τ₁) τ₁ with
          | none => ∅
          | some j0 =>
            match thresh2Blocker Js (execBefore (thresh2Run Js) τ₁) τ₁ j0 with
            | none => ∅
            | some k0 =>
              Set.Ioc ((Js[k0]).r - (Js[k0]).p - (Js[j]).p) ((Js[k0]).r - (Js[k0]).p)
        rw [hbest']
        dsimp only
        rw [hblk']
        exact ⟨by linarith [hx.1], hright⟩

/-- For every feasible job `k` (`r_k + p_k ≤ d_k`, `0 < p_k`) in a `t`-advance-notice sequence
(`t > 0`), the neighborhood `(r_k - p_k, r_k + p_k / 2)` is covered by `thresh2CoverU`. -/
private theorem thresh2_E_subset_U {t : ℝ} (ht : 0 < t) {Js : List Job}
    (hadv : AllAdvanceNotice t Js) :
    let M : ℝ := max 2 (1 / t)
    let final := thresh2Run Js
    ∀ k : Fin Js.length, (Js[k]).r + (Js[k]).p ≤ (Js[k]).d → 0 < (Js[k]).p →
      Set.Ioo ((Js[k]).r - (Js[k]).p) ((Js[k]).r + (Js[k]).p / 2) ⊆
        thresh2CoverU Js M final := by
  classical
  intro M final
  have hM2 : 2 ≤ M := le_max_left 2 (1 / t)
  rcases thresh2Run_char Js with ⟨hval, -, hE1, hE2⟩
  have hv := isValidSchedule_iff.mp hval
  have hadv_i : ∀ i : Fin Js.length, t * (Js[i]).p ≤ (Js[i]).r - (Js[i]).a := fun i ↦
    hasAdvanceNotice_iff.mp ((allAdvanceNotice_iff.mp hadv) (Js[i]) (List.getElem_mem i.2))
  have hstrong : ∀ (rank : ℕ) (k : Fin Js.length),
      (Finset.univ.filter fun i : Fin Js.length ↦ (Js[k]).p < (Js[i]).p).card = rank →
      (Js[k]).r + (Js[k]).p ≤ (Js[k]).d → 0 < (Js[k]).p →
      Set.Ioo ((Js[k]).r - (Js[k]).p) ((Js[k]).r + (Js[k]).p / 2) ⊆
        thresh2CoverU Js M final := by
    intro rank
    induction rank using Nat.strong_induction_on with
    | ind rank ih =>
      intro k hrank hk_feas hk_pos
      have hcard_lt : ∀ k' : Fin Js.length, (Js[k]).p < (Js[k']).p →
          (Finset.univ.filter fun i : Fin Js.length ↦ (Js[k']).p < (Js[i]).p).card < rank := by
        intro k' hlt
        rw [← hrank]
        refine Finset.card_lt_card ⟨?_, ?_⟩
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact lt_trans hlt hi
        · rw [Finset.not_subset]
          exact ⟨k', Finset.mem_filter.mpr ⟨Finset.mem_univ k', hlt⟩,
            fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2⟩
      have hka_le : (Js[k]).a ≤ (Js[k]).r := by linarith [hadv_i k, mul_pos ht hk_pos]
      have hrk_base : (Js[k]).r ∈ thresh2BaseTimes Js :=
        mem_thresh2BaseTimes_iff.mpr ⟨k, max_eq_right hka_le⟩
      have hk_unstarted : execBefore final (Js[k]).r k = none := by
        cases hfk : final k with
        | none => exact execBefore_none hfk
        | some sk => exact execBefore_of_le hfk (hv.1 k sk hfk).1
      have hk_ready : IsReady Js (execBefore final (Js[k]).r) (Js[k]).r k :=
        isReady_iff.mpr ⟨hk_unstarted, hka_le, le_rfl, hk_feas, hk_pos⟩
      by_cases hbusy : ∃ j s, final j = some s ∧ s ≤ (Js[k]).r ∧ (Js[k]).r < s + (Js[j]).p
      · rcases hbusy with ⟨j, s, hfj, hs_le, hr_lt_end⟩
        rcases eq_or_lt_of_le hs_le with hseq | hs_lt
        · subst hseq
          have hp_le : (Js[k]).p ≤ (Js[j]).p := (hE1 j (Js[k]).r hfj).2.1 k hk_ready
          intro x hx
          refine Set.mem_iUnion.mpr ⟨j, Or.inl ?_⟩
          simp only [thresh2CoverI1, hfj, Set.mem_Ioo]
          exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
        · exact thresh2_E_step_busy ht hadv hk_feas hk_pos hfj hs_lt hr_lt_end
            (fun k' hlt hfeas' hpos' ↦ ih _ (hcard_lt k' hlt) k' rfl hfeas' hpos')
      · push Not at hbusy
        have hidle_rk : ∀ j s, final j = some s → ¬ (s ≤ (Js[k]).r ∧ (Js[k]).r < s + (Js[j]).p) :=
          fun j s hfj ⟨h1, h2⟩ ↦ not_lt.mpr (hbusy j s hfj h1) h2
        obtain ⟨j', k', hbest', hblk'⟩ := hE2 (Js[k]).r (Or.inl hrk_base) hidle_rk ⟨k, hk_ready⟩
        rcases thresh2BestReady_spec.2 j' hbest' with ⟨hj'_ready, hj'_max⟩
        have hk'_blk := thresh2Blocker_some_spec hblk'
        have hk'_blk' := isBlocker_iff.mp hk'_blk
        have hp_kj' : (Js[k]).p ≤ (Js[j']).p := hj'_max k hk_ready
        have hp_j'k' : 2 * (Js[j']).p < (Js[k']).p := hk'_blk'.2.2.2.2.1
        have hp_kk' : (Js[k]).p < (Js[k']).p := by linarith
        have hp_k'_pos : 0 < (Js[k']).p := by linarith
        have hrk_lt_rk' : (Js[k]).r < (Js[k']).r := blocker_lt_r hj'_ready hj'_max hk'_blk
        have hk'_feas : (Js[k']).r + (Js[k']).p ≤ (Js[k']).d := by
          have h := hk'_blk'.2.2.2.1
          rwa [max_eq_right (le_of_lt hrk_lt_rk')] at h
        have hrk'_lt : (Js[k']).r < (Js[k]).r + (Js[j']).p := by linarith [hk'_blk'.2.2.2.2.2]
        have hE_k' : Set.Ioo ((Js[k']).r - (Js[k']).p) ((Js[k']).r + (Js[k']).p / 2) ⊆
            thresh2CoverU Js M final :=
          ih _ (hcard_lt k' hp_kk') k' rfl hk'_feas hp_k'_pos
        intro x hx
        exact hE_k' ⟨by linarith [hx.1], by linarith [hx.2]⟩
  intro k hk_feas hk_pos
  exact hstrong _ k rfl hk_feas hk_pos

/-- Case O2 of optimal-interval covering: `thresh2Alg` is busy running some `j` at `s_o`. -/
private theorem thresh2_opt_busy_subset_U {t : ℝ} (ht : 0 < t) {Js : List Job}
    (hadv : AllAdvanceNotice t Js) {o j : Fin Js.length} {s_o s : ℝ}
    (hfo : thresh2Run Js o = none) (hr_le : (Js[o]).r ≤ s_o)
    (hd_le : s_o + (Js[o]).p ≤ (Js[o]).d) (hp_pos : 0 < (Js[o]).p)
    (hfj : thresh2Run Js j = some s) (hs_le : s ≤ s_o) (hso_lt_end : s_o < s + (Js[j]).p) :
    Set.Ioo s_o (s_o + (Js[o]).p) ⊆ thresh2CoverU Js (max 2 (1 / t)) (thresh2Run Js) := by
  let M : ℝ := max 2 (1 / t)
  let final := thresh2Run Js
  have hM2 : 2 ≤ M := le_max_left 2 (1 / t)
  have hMt : 1 / t ≤ M := le_max_right 2 (1 / t)
  rcases thresh2Run_char Js with ⟨hval, hpos, hE1, hE2⟩
  have hv := isValidSchedule_iff.mp hval
  have hadv_o : t * (Js[o]).p ≤ (Js[o]).r - (Js[o]).a :=
    hasAdvanceNotice_iff.mp ((allAdvanceNotice_iff.mp hadv) (Js[o]) (List.getElem_mem o.2))
  have hE_sub := thresh2_E_subset_U ht hadv
  have ho_unstarted : ∀ τ, execBefore final τ o = none := fun _ ↦ execBefore_none hfo
  by_cases hsmall : (Js[o]).p ≤ M * (Js[j]).p
  · intro x hx
    refine Set.mem_iUnion.mpr ⟨j, Or.inl ?_⟩
    simp only [thresh2CoverI1, hfj, Set.mem_Ioo]
    exact ⟨by nlinarith [hx.1, hpos j s hfj], by nlinarith [hx.2]⟩
  · push Not at hsmall
    have hpj_pos : 0 < (Js[j]).p := hpos j s hfj
    have h2p : 2 * (Js[j]).p < (Js[o]).p := by nlinarith
    have htp : (Js[j]).p < t * (Js[o]).p := by
      have h1 : (1 / t) * (Js[j]).p < (Js[o]).p := by nlinarith
      have h2 : (Js[j]).p / t < (Js[o]).p := by
        have := one_div_mul_eq_div t (Js[j]).p
        linarith
      have h3 := (div_lt_iff₀ ht).mp h2
      linarith
    have hoa_lt_s : (Js[o]).a < s := by linarith
    have hoj_ne : o ≠ j := fun h ↦ by subst h; rw [hfo] at hfj; cases hfj
    have hs_lt_ro : s < (Js[o]).r := by
      by_contra hle
      push Not at hle
      have hor : IsReady Js (execBefore final s) s o :=
        isReady_iff.mpr ⟨ho_unstarted s, le_of_lt hoa_lt_s, hle, by linarith, hp_pos⟩
      have := (hE1 j s hfj).2.1 o hor
      linarith
    have hnot_blk := (hE1 j s hfj).2.2 o
    have hfeas_end : s + (Js[j]).p + (Js[o]).p ≤ (Js[o]).d := by
      by_contra hlt
      push Not at hlt
      apply hnot_blk
      rw [isBlocker_iff]
      refine ⟨ho_unstarted s, hoj_ne, le_of_lt hoa_lt_s, ?_, h2p, hlt⟩
      rw [max_eq_right (le_of_lt hs_lt_ro)]
      linarith
    let τ₁ : ℝ := s + (Js[j]).p
    have ho_ready_τ₁ : IsReady Js (execBefore final τ₁) τ₁ o :=
      isReady_iff.mpr ⟨ho_unstarted τ₁, by linarith, by linarith, hfeas_end, hp_pos⟩
    have hno_strict_cover : ∀ u su, final u = some su →
        ¬ (su < τ₁ ∧ τ₁ < su + (Js[u]).p) := by
      intro u su hfu ⟨h1, h2⟩
      by_cases huj : u = j
      · subst huj
        have := Option.some.inj (hfj.symm.trans hfu)
        subst this; linarith
      · have hdisj := hv.2 j u s su (Ne.symm huj) hfj hfu
        rcases (Job.disjoint_execInterval_iff hpj_pos (hpos u su hfu)).mp hdisj with ha | hb
        · linarith
        · linarith
    by_cases hstart_τ₁ : ∃ j₂, final j₂ = some τ₁
    · rcases hstart_τ₁ with ⟨j₂, hfj₂⟩
      have hp_le2 : (Js[o]).p ≤ (Js[j₂]).p := (hE1 j₂ τ₁ hfj₂).2.1 o ho_ready_τ₁
      dsimp only [final] at hfj₂
      intro x hx
      refine Set.mem_iUnion.mpr ⟨j₂, Or.inl ?_⟩
      simp only [thresh2CoverI1, hfj₂, Set.mem_Ioo]
      exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    · push Not at hstart_τ₁
      have hidle_τ₁ : ∀ u su, final u = some su → ¬ (su ≤ τ₁ ∧ τ₁ < su + (Js[u]).p) := by
        intro u su hfu ⟨h1, h2⟩
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · exact hstart_τ₁ u hfu
        · exact hno_strict_cover u su hfu ⟨hlt, h2⟩
      obtain ⟨j', k', hbest', hblk'⟩ := hE2 τ₁ (Or.inr ⟨j, s, hfj, rfl⟩) hidle_τ₁
        ⟨o, ho_ready_τ₁⟩
      rcases thresh2BestReady_spec.2 j' hbest' with ⟨hj'_ready, hj'_max⟩
      have hk'_blk := thresh2Blocker_some_spec hblk'
      have hk'_blk' := isBlocker_iff.mp hk'_blk
      have hp_oj' : (Js[o]).p ≤ (Js[j']).p := hj'_max o ho_ready_τ₁
      have hp_j'k' : 2 * (Js[j']).p < (Js[k']).p := hk'_blk'.2.2.2.2.1
      have hp_k'_pos : 0 < (Js[k']).p := by linarith
      have hτ₁_lt_rk' : τ₁ < (Js[k']).r := blocker_lt_r hj'_ready hj'_max hk'_blk
      have hk'_feas : (Js[k']).r + (Js[k']).p ≤ (Js[k']).d := by
        have h := hk'_blk'.2.2.2.1
        rwa [max_eq_right (le_of_lt hτ₁_lt_rk')] at h
      have hrk'_lt : (Js[k']).r < τ₁ + (Js[j']).p := by linarith [hk'_blk'.2.2.2.2.2]
      have hE_k' := hE_sub k' hk'_feas hp_k'_pos
      intro x hx
      exact hE_k' ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Case O1 of optimal-interval covering: `thresh2Alg` is idle at `s_o`. -/
private theorem thresh2_opt_idle_subset_U {t : ℝ} (ht : 0 < t) {Js : List Job}
    (hadv : AllAdvanceNotice t Js) {o : Fin Js.length} {s_o : ℝ}
    (hfo : thresh2Run Js o = none) (hr_le : (Js[o]).r ≤ s_o)
    (hd_le : s_o + (Js[o]).p ≤ (Js[o]).d) (hp_pos : 0 < (Js[o]).p)
    (hidle : ∀ j s, thresh2Run Js j = some s → ¬ (s ≤ s_o ∧ s_o < s + (Js[j]).p)) :
    Set.Ioo s_o (s_o + (Js[o]).p) ⊆ thresh2CoverU Js (max 2 (1 / t)) (thresh2Run Js) := by
  classical
  let final := thresh2Run Js
  rcases thresh2Run_char Js with ⟨-, -, -, hE2⟩
  have hadv_i : ∀ i : Fin Js.length, t * (Js[i]).p ≤ (Js[i]).r - (Js[i]).a := fun i ↦
    hasAdvanceNotice_iff.mp ((allAdvanceNotice_iff.mp hadv) (Js[i]) (List.getElem_mem i.2))
  have hoa_le : (Js[o]).a ≤ (Js[o]).r := by linarith [hadv_i o, mul_pos ht hp_pos]
  let compTimes : Finset ℝ := (Finset.univ.filter fun u : Fin Js.length ↦ (final u).isSome).image
    fun u ↦ (final u).getD 0 + (Js[u]).p
  let allEv : Finset ℝ := thresh2BaseTimes Js ∪ compTimes
  let evLe : Finset ℝ := allEv.filter (· ≤ s_o)
  have hro_base : (Js[o]).r ∈ thresh2BaseTimes Js :=
    mem_thresh2BaseTimes_iff.mpr ⟨o, max_eq_right hoa_le⟩
  have hev_ne : evLe.Nonempty :=
    ⟨(Js[o]).r, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hro_base, hr_le⟩⟩
  let τ : ℝ := evLe.max' hev_ne
  have hτ_mem := Finset.mem_filter.mp (Finset.max'_mem evLe hev_ne)
  have hτ_le_so : τ ≤ s_o := hτ_mem.2
  have hro_le_τ : (Js[o]).r ≤ τ :=
    Finset.le_max' evLe (Js[o]).r
      (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hro_base, hr_le⟩)
  have hτ_is_ev : τ ∈ thresh2BaseTimes Js ∨ ∃ j s, final j = some s ∧ τ = s + (Js[j]).p := by
    rcases Finset.mem_union.mp hτ_mem.1 with h1 | h2
    · exact Or.inl h1
    · rcases Finset.mem_image.mp h2 with ⟨u, hu, hu_eq⟩
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hu).2 with ⟨su, hsu⟩
      refine Or.inr ⟨u, su, hsu, ?_⟩
      change evLe.max' hev_ne = su + (Js[u]).p
      rw [← hu_eq, hsu]
      rfl
  have hidle_τ : ∀ j s, final j = some s → ¬ (s ≤ τ ∧ τ < s + (Js[j]).p) := by
    intro j s hfj ⟨h1, h2⟩
    have hend_ev : s + (Js[j]).p ∈ allEv := by
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simp [hfj]⟩, ?_⟩
      simp [hfj]
    have hso_lt_end : s_o < s + (Js[j]).p := by
      by_contra hle
      push Not at hle
      have := Finset.le_max' evLe (s + (Js[j]).p) (Finset.mem_filter.mpr ⟨hend_ev, hle⟩)
      linarith
    exact hidle j s hfj ⟨le_trans h1 hτ_le_so, hso_lt_end⟩
  have ho_ready_τ : IsReady Js (execBefore final τ) τ o :=
    isReady_iff.mpr ⟨execBefore_none hfo, le_trans hoa_le hro_le_τ, hro_le_τ, by linarith, hp_pos⟩
  obtain ⟨j', k', hbest', hblk'⟩ := hE2 τ hτ_is_ev hidle_τ ⟨o, ho_ready_τ⟩
  rcases thresh2BestReady_spec.2 j' hbest' with ⟨hj'_ready, hj'_max⟩
  have hk'_blk := thresh2Blocker_some_spec hblk'
  have hk'_blk' := isBlocker_iff.mp hk'_blk
  have hp_oj' : (Js[o]).p ≤ (Js[j']).p := hj'_max o ho_ready_τ
  have hp_j'k' : 2 * (Js[j']).p < (Js[k']).p := hk'_blk'.2.2.2.2.1
  have hp_k'_pos : 0 < (Js[k']).p := by linarith
  have hτ_lt_rk' : τ < (Js[k']).r := blocker_lt_r hj'_ready hj'_max hk'_blk
  have hk'_feas : (Js[k']).r + (Js[k']).p ≤ (Js[k']).d := by
    have h := hk'_blk'.2.2.2.1
    rwa [max_eq_right (le_of_lt hτ_lt_rk')] at h
  have hrk'_lt : (Js[k']).r < τ + (Js[j']).p := by linarith [hk'_blk'.2.2.2.2.2]
  have hka'_le : (Js[k']).a ≤ (Js[k']).r := by linarith [hadv_i k', mul_pos ht hp_k'_pos]
  have hrk'_base : (Js[k']).r ∈ thresh2BaseTimes Js :=
    mem_thresh2BaseTimes_iff.mpr ⟨k', max_eq_right hka'_le⟩
  have hso_lt_rk' : s_o < (Js[k']).r := by
    by_contra hle
    push Not at hle
    have := Finset.le_max' evLe (Js[k']).r
      (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hrk'_base, hle⟩)
    linarith
  have hE_k' := thresh2_E_subset_U ht hadv k' hk'_feas hp_k'_pos
  intro x hx
  exact hE_k' ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-! ### Competitive Ratio Bound, Refutation of Corollary 2.4, and Non-Vacuity Witness -/

/-- Strict competitive-ratio inequality for `thresh2Alg`: for every `t > 0` and every
`t`-advance-notice job sequence `Js`,
`optValue Js ≤ (3 + 2 * max 2 (1 / t)) * algValue thresh2Alg Js`. -/
theorem thresh2Alg_ratio_bound {t : ℝ} (ht : 0 < t) (Js : List Job)
    (hadv : AllAdvanceNotice t Js) :
    optValue Js ≤ (3 + 2 * max 2 (1 / t)) * algValue thresh2Alg Js := by
  classical
  let M : ℝ := max 2 (1 / t)
  have hM2 : 2 ≤ M := le_max_left 2 (1 / t)
  let final := thresh2Run Js
  obtain ⟨Sopt, hSopt_val, hSopt_eq⟩ := exists_optimal_schedule Js
  have hv := isValidSchedule_iff.mp hSopt_val
  let unsched : Finset (Fin Js.length) :=
    Finset.univ.filter fun o ↦ (Sopt o).isSome ∧ final o = none ∧ 0 < (Js[o]).p
  let sched : Finset (Fin Js.length) :=
    Finset.univ.filter fun o ↦ (Sopt o).isSome ∧ (final o).isSome
  let Iopt : Fin Js.length → Set ℝ := fun o ↦
    match Sopt o with
    | none => ∅
    | some s_o => Set.Ioo s_o (s_o + (Js[o]).p)
  have hdisj : (unsched : Set (Fin Js.length)).PairwiseDisjoint Iopt := by
    intro o₁ ho₁ o₂ ho₂ hne
    rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp ho₁).2.1 with ⟨s₁, hs₁⟩
    rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp ho₂).2.1 with ⟨s₂, hs₂⟩
    have hd := hv.2 o₁ o₂ s₁ s₂ hne hs₁ hs₂
    simp only [Function.onFun, Iopt, hs₁, hs₂]
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have hm₁ : x ∈ (Js[o₁]).execInterval s₁ :=
      (Job.mem_execInterval_iff ..).mpr ⟨le_of_lt hx₁.1, hx₁.2⟩
    have hm₂ : x ∈ (Js[o₂]).execInterval s₂ :=
      (Job.mem_execInterval_iff ..).mpr ⟨le_of_lt hx₂.1, hx₂.2⟩
    exact Set.disjoint_left.mp hd hm₁ hm₂
  have hsub_U : (⋃ o ∈ unsched, Iopt o) ⊆ thresh2CoverU Js M final := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    rcases hx with ⟨o, ho, hxo⟩
    have hof := Finset.mem_filter.mp ho
    rcases Option.isSome_iff_exists.mp hof.2.1 with ⟨s_o, hso⟩
    simp only [Iopt, hso] at hxo
    have hvf := hv.1 o s_o hso
    by_cases hbusy : ∃ j s, final j = some s ∧ s ≤ s_o ∧ s_o < s + (Js[j]).p
    · rcases hbusy with ⟨j, s, hfj, hs_le, hso_lt⟩
      exact thresh2_opt_busy_subset_U ht hadv hof.2.2.1 hvf.1 hvf.2 hof.2.2.2 hfj hs_le hso_lt hxo
    · push Not at hbusy
      have hidle : ∀ j s, final j = some s → ¬ (s ≤ s_o ∧ s_o < s + (Js[j]).p) :=
        fun j s hfj ⟨h1, h2⟩ ↦ not_lt.mpr (hbusy j s hfj h1) h2
      exact thresh2_opt_idle_subset_U ht hadv hof.2.2.1 hvf.1 hvf.2 hof.2.2.2 hidle hxo
  have hmeas_eq : volume (⋃ o ∈ unsched, Iopt o) =
      ENNReal.ofReal (∑ o ∈ unsched, (Js[o]).p) := by
    rw [measure_biUnion_finset hdisj (fun o _ ↦ by
      unfold Iopt; cases Sopt o <;> simp [measurableSet_Ioo])]
    rw [ENNReal.ofReal_sum_of_nonneg (fun (o : Fin Js.length) _ ↦ (Js[o]).hp)]
    refine Finset.sum_congr rfl fun o ho ↦ ?_
    rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp ho).2.1 with ⟨s_o, hso⟩
    simp only [Iopt, hso, Real.volume_Ioo]
    congr 1
    ring
  have hvol_le : ENNReal.ofReal (∑ o ∈ unsched, (Js[o]).p) ≤
      ENNReal.ofReal ((2 + 2 * M) * scheduleValue Js final) :=
    hmeas_eq ▸ le_trans (measure_mono hsub_U)
      (thresh2CoverU_volume_le Js (by linarith) final)
  have hunsched_le : (∑ o ∈ unsched, (Js[o]).p) ≤ (2 + 2 * M) * scheduleValue Js final := by
    have hnonneg : 0 ≤ (2 + 2 * M) * scheduleValue Js final :=
      mul_nonneg (by linarith) (scheduleValue_nonneg Js final)
    exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hvol_le
  have hsched_le : (∑ o ∈ sched, (Js[o]).p) ≤ scheduleValue Js final := by
    rw [scheduleValue_eq_sum, ← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ (Js[i]).hp)
    intro o ho
    simp only [sched, Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
    exact ho.2
  have hopt_split : scheduleValue Js Sopt ≤
      (∑ o ∈ unsched, (Js[o]).p) + (∑ o ∈ sched, (Js[o]).p) := by
    rw [scheduleValue_eq_sum]
    have hdisj_sets : Disjoint unsched sched := by
      rw [Finset.disjoint_left]
      intro o ho₁ ho₂
      have h1 := (Finset.mem_filter.mp ho₁).2.2.1
      have h2 := (Finset.mem_filter.mp ho₂).2.2
      rw [h1] at h2
      simp at h2
    rw [← Finset.sum_union hdisj_sets]
    have hle : (∑ o : Fin Js.length, if (Sopt o).isSome = true then (Js[o]).p else 0) ≤
        ∑ o : Fin Js.length, if o ∈ unsched ∪ sched then (Js[o]).p else 0 := by
      refine Finset.sum_le_sum fun o _ ↦ ?_
      by_cases hso : (Sopt o).isSome = true
      · simp only [hso, ↓reduceIte]
        by_cases hfo : (final o).isSome = true
        · have hmem : o ∈ unsched ∪ sched :=
            Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ o, hso, hfo⟩)
          simp [hmem]
        · have hfn : final o = none := Option.not_isSome_iff_eq_none.mp hfo
          by_cases hp : 0 < (Js[o]).p
          · have hmem : o ∈ unsched ∪ sched :=
              Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ o, hso, hfn, hp⟩)
            simp [hmem]
          · have hp0 : (Js[o]).p = 0 := le_antisymm (not_lt.mp hp) (Js[o]).hp
            rw [hp0]
            split_ifs <;> linarith
      · have h0 : (if (Sopt o).isSome = true then (Js[o]).p else 0) = 0 := by simp [hso]
        rw [h0]
        split_ifs
        · exact (Js[o]).hp
        · exact le_rfl
    have hrhs_eq : (∑ o : Fin Js.length, if o ∈ unsched ∪ sched then (Js[o]).p else 0) =
        ∑ o ∈ unsched ∪ sched, (Js[o]).p := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact hrhs_eq ▸ hle
  rw [← hSopt_eq, algValue_eq_scheduleValue, thresh2Alg_sched]
  linarith

/-- `thresh2Alg` achieves a strictly positive asymptotic competitive ratio
`1 / (3 + 2 * max 2 (1 / t))` for every advance notice `t > 0`. -/
theorem thresh2Alg_competitive {t : ℝ} (ht : 0 < t) :
    AchievesCompetitiveRatio thresh2Alg t (1 / (3 + 2 * max 2 (1 / t))) := by
  have hden : 0 < 3 + 2 * max 2 (1 / t) := by
    have : (2 : ℝ) ≤ max 2 (1 / t) := le_max_left 2 (1 / t)
    linarith
  apply AchievesCompetitiveRatio.of_strict_bound
  intro Js hadv
  have hb := thresh2Alg_ratio_bound ht Js hadv
  rw [one_div_mul_eq_div, div_le_iff₀ hden]
  linarith

/-- Direct refutation of Corollary 2.4 (`main.tex:322-324`):
Corollary 2.4 claims that Algorithm 1 (`A_Off`) is optimal among online algorithms for
proportional throughput maximization with `t`-advance-notice. In fact, for EVERY optimal offline
oracle `off` and EVERY `t ∈ (0, 1]`, there exists a genuine causal online algorithm `alg` (namely
`thresh2Alg`) and a strictly positive ratio `c > 0` such that `alg` achieves competitive ratio `c`
while `algorithmAOff off` does not. -/
theorem corollary_2_4_strictly_suboptimal (off : OfflineOptimalOracle) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ (alg : OnlineAlgorithm) (c : ℝ), 0 < c ∧
      AchievesCompetitiveRatio alg t c ∧
      ¬ AchievesCompetitiveRatio (algorithmAOff off) t c := by
  let c : ℝ := 1 / (3 + 2 * max 2 (1 / t))
  have hden : 0 < 3 + 2 * max 2 (1 / t) := by
    have : (2 : ℝ) ≤ max 2 (1 / t) := le_max_left 2 (1 / t)
    linarith
  have hc : 0 < c := div_pos zero_lt_one hden
  exact ⟨thresh2Alg, c, hc, thresh2Alg_competitive ht0,
    algorithmAOff_not_competitive off ht0 ht1 hc⟩

/-- Unconditional non-degenerate witness for `thresh2Alg`: on a 2-job `1`-advance-notice instance,
`thresh2Alg` achieves strictly positive throughput bounded by `optValue`. -/
theorem nonvacuity_thresh2Alg :
    ∃ Js : List Job, Js.length = 2 ∧ AllAdvanceNotice 1 Js ∧
      0 < algValue thresh2Alg Js ∧ algValue thresh2Alg Js ≤ optValue Js := by
  let J1 : Job := ⟨0, 1, 1, 2, le_rfl, zero_le_one, zero_le_one, by norm_num⟩
  let J2 : Job := ⟨1, 3, 2, 5, zero_le_one, by norm_num, by norm_num, by norm_num⟩
  let Js : List Job := [J1, J2]
  have hadv : AllAdvanceNotice 1 Js := by
    rw [allAdvanceNotice_iff]
    intro J hJ
    simp only [Js, List.mem_cons, List.not_mem_nil, or_false] at hJ
    rcases hJ with rfl | rfl
    · rw [hasAdvanceNotice_iff]; simp only [J1]; norm_num
    · rw [hasAdvanceNotice_iff]; simp only [J2]; norm_num
  have hopt_pos : (1 : ℝ) ≤ optValue Js := by
    let S1 : Fin Js.length → Option ℝ := fun i ↦ if i.1 = 0 then some 1 else none
    have hv : IsValidSchedule Js S1 := by
      rw [isValidSchedule_iff]
      refine ⟨fun i s hs ↦ ?_, fun i j _ _ hij hi hj ↦ ?_⟩
      · by_cases hi0 : i.1 = 0
        · simp only [S1, hi0, ↓reduceIte, Option.some.injEq] at hs
          subst hs
          have hi_eq : i = ⟨0, by simp [Js]⟩ := Fin.ext hi0
          subst hi_eq
          change J1.r ≤ 1 ∧ 1 + J1.p ≤ J1.d
          simp only [J1]
          norm_num
        · simp only [S1, hi0, ↓reduceIte, reduceCtorEq] at hs
      · by_cases hi0 : i.1 = 0
        · by_cases hj0 : j.1 = 0
          · exact absurd (Fin.ext (by omega)) hij
          · simp only [S1, hj0, ↓reduceIte, reduceCtorEq] at hj
        · simp only [S1, hi0, ↓reduceIte, reduceCtorEq] at hi
    have hval : scheduleValue Js S1 = 1 := by
      rw [scheduleValue_eq_sum, Finset.sum_eq_single (⟨0, by simp [Js]⟩ : Fin Js.length)]
      · change (if (some (1 : ℝ)).isSome = true then J1.p else 0) = 1
        simp only [Option.isSome_some, ↓reduceIte, J1]
      · intro i _ hne
        have hi0 : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
        simp only [S1, hi0, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
      · intro h; exact absurd (Finset.mem_univ _) h
    simpa [hval] using scheduleValue_le_optValue hv
  have hratio := thresh2Alg_ratio_bound zero_lt_one Js hadv
  have hden : 0 < 3 + 2 * max (2 : ℝ) (1 / 1) := by norm_num
  have halg_pos : 0 < algValue thresh2Alg Js := by nlinarith
  exact ⟨Js, rfl, hadv, halg_pos, algValue_le_optValue thresh2Alg Js⟩

end Papers.arxiv_2511_16023
