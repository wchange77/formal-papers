module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederick Tang, Fareed Sheriff, Andrew
   Wang, "Online variable-weight scheduling with preempting on jobs with linear and exponential
   penalties", arXiv:2301.10377, https://arxiv.org/abs/2301.10377. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10377.Defs
public import Papers.arxiv_2301_10377.NaiveAndSmith
import Papers.arxiv_2301_10377.PotentialLemma
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case 1 (Exponential-Exponential): Sharp HPF Competitiveness, Cascade Lower Bound & Group Swap

This module completes Section 3.2, Case 1 (lines 478–636) of `arXiv:2301.10377`:

## Main definitions

* `identicalExpJobs` and `cascadeHPFSchedule`: the `n` identical exponential jobs cascading
  lower-bound instance and its round-robin HPF schedule.

## Main results

* `hpf_exp_competitive`: for every `x > 1`, every valid HPF schedule is `(2x - 1) / (x - 1)`-
  competitive against every valid schedule on exponential jobs (lines 479, 598, 632, 635),
  with corollaries `hpf_exp_competitive_le_three` and `hpf_exp_competitive_le_four` for `x ≥ 2`.
* `hpf_identical_jobs_cascade_costs` and `hpf_cascade_ratio_tendsto`: exact finite-`n, p` costs
  and asymptotic `(x - x^(1-n)) / (x - 1) → x / (x - 1)` cascading lower bound on `n` identical
  exponential jobs (line 593).
* `group_swap_inequality`: the group-swap inequality of lines 611–630 together with its exact
  closed form for all `x ≥ 2`.
-/

public section

namespace Papers.arxiv_2301_10377

section FiniteLayerCakeAndHPF

/-- Finite breakpoint layer-cake lemma (no measure theory): if for every `T ≥ ε`,
`#{i ∈ U | T ≤ f i} ≤ #{j ∈ V | T ≤ g j}`, then
`∑ i ∈ U, max (f i - ε) 0 ≤ ∑ j ∈ V, max (g j - ε) 0`. -/
private lemma sum_max_sub_le_of_tail_le {α β : Type*}
    (U : Finset α) (V : Finset β) (f : α → ℝ) (g : β → ℝ) (ε : ℝ)
    (htail : ∀ T : ℝ, ε ≤ T →
      (by classical exact (U.filter (fun i ↦ T ≤ f i)).card) ≤
      (by classical exact (V.filter (fun j ↦ T ≤ g j)).card)) :
    ∑ i ∈ U, max (f i - ε) 0 ≤ ∑ j ∈ V, max (g j - ε) 0 := by
  classical
  let pts : ℝ → Finset ℝ := fun e ↦ (U.image f ∪ V.image g).filter (fun y ↦ e < y)
  have hmain : ∀ n : ℕ, ∀ e : ℝ, (pts e).card = n →
      (∀ T : ℝ, e ≤ T → (U.filter (fun i ↦ T ≤ f i)).card ≤ (V.filter (fun j ↦ T ≤ g j)).card) →
      ∑ i ∈ U, max (f i - e) 0 ≤ ∑ j ∈ V, max (g j - e) 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro e hcard hle
      by_cases hne : (pts e).Nonempty
      · let m := (pts e).min' hne
        have hm_mem : m ∈ pts e := Finset.min'_mem (pts e) hne
        have hm_gt : e < m := (Finset.mem_filter.mp hm_mem).2
        have hsplit : ∀ y : ℝ, y ∈ U.image f ∪ V.image g →
            max (y - e) 0 = (if m ≤ y then m - e else 0) + max (y - m) 0 := by
          intro y hy
          by_cases hye : e < y
          · have hym : m ≤ y :=
              Finset.min'_le (pts e) y (Finset.mem_filter.mpr ⟨hy, hye⟩)
            simp only [hym, ↓reduceIte, max_eq_left (by linarith : 0 ≤ y - e),
              max_eq_left (by linarith : 0 ≤ y - m)]
            ring
          · push Not at hye
            have hnotm : ¬ (m ≤ y) := by linarith
            simp only [hnotm, ↓reduceIte, max_eq_right (by linarith : y - e ≤ 0),
              max_eq_right (by linarith : y - m ≤ 0)]
            ring
        have hLHS : ∑ i ∈ U, max (f i - e) 0 =
            (m - e) * ((U.filter (fun i ↦ m ≤ f i)).card : ℝ) +
            ∑ i ∈ U, max (f i - m) 0 := by
          have h1 : ∑ i ∈ U, max (f i - e) 0 =
              ∑ i ∈ U, ((if m ≤ f i then m - e else 0) + max (f i - m) 0) :=
            Finset.sum_congr rfl fun i hi ↦
              hsplit (f i) (Finset.mem_union_left _ (Finset.mem_image_of_mem f hi))
          rw [h1, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            mul_comm]
        have hRHS : ∑ j ∈ V, max (g j - e) 0 =
            (m - e) * ((V.filter (fun j ↦ m ≤ g j)).card : ℝ) +
            ∑ j ∈ V, max (g j - m) 0 := by
          have h1 : ∑ j ∈ V, max (g j - e) 0 =
              ∑ j ∈ V, ((if m ≤ g j then m - e else 0) + max (g j - m) 0) :=
            Finset.sum_congr rfl fun j hj ↦
              hsplit (g j) (Finset.mem_union_right _ (Finset.mem_image_of_mem g hj))
          rw [h1, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            mul_comm]
        have hsub : pts m ⊂ pts e := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun y hy ↦ ?_, fun hEq ↦ ?_⟩
          · rcases Finset.mem_filter.mp hy with ⟨hy1, hy2⟩
            exact Finset.mem_filter.mpr ⟨hy1, lt_trans hm_gt hy2⟩
          · have hm_in : m ∈ pts m := hEq.symm ▸ hm_mem
            exact lt_irrefl m (Finset.mem_filter.mp hm_in).2
        have hlt_card : (pts m).card < n := by
          rw [← hcard]
          exact Finset.card_lt_card hsub
        have hrec := ih (pts m).card hlt_card m rfl
          (fun T hT ↦ hle T (le_trans (le_of_lt hm_gt) hT))
        have hterm : (m - e) * ((U.filter (fun i ↦ m ≤ f i)).card : ℝ) ≤
            (m - e) * ((V.filter (fun j ↦ m ≤ g j)).card : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          exact_mod_cast hle m (le_of_lt hm_gt)
        rw [hLHS, hRHS]
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hLHS0 : ∑ i ∈ U, max (f i - e) 0 = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hle_e : f i ≤ e := by
            by_contra hgt
            push Not at hgt
            have hmem : f i ∈ pts e :=
              Finset.mem_filter.mpr
                ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem f hi), hgt⟩
            rw [hne] at hmem
            exact Finset.notMem_empty _ hmem
          exact max_eq_right (by linarith)
        rw [hLHS0]
        exact Finset.sum_nonneg fun j _ ↦ le_max_right _ _
  exact hmain (pts ε).card ε rfl htail

/-- **Section 3.2, Case 1 (lines 479, 598, 632, 635)**:
For every `x > 1`, every finite exponential job set `jobs`, every valid HPF schedule `A`, and
every valid schedule `S`,
`expTotalCost x jobs A ≤ ((2 * x - 1) / (x - 1)) * expTotalCost x jobs S`. -/
theorem hpf_exp_competitive {ιE : Type*} [Fintype ιE] {x : ℝ} (hx : 1 < x)
    (jobs : ιE → ExpJob) {A S : Schedule ιE}
    (hA_val : IsValidSchedule (fun i ↦ (jobs i).release) (fun i ↦ (jobs i).procTime) A)
    (hA_hpf : IsHPF x jobs A)
    (hS_val : IsValidSchedule (fun i ↦ (jobs i).release) (fun i ↦ (jobs i).procTime) S) :
    expTotalCost x jobs A ≤ ((2 * x - 1) / (x - 1)) * expTotalCost x jobs S := by
  classical
  have hx0 : 0 < x := by linarith
  by_cases hE : IsEmpty ιE
  · rw [expTotalCost_eq_sum, expTotalCost_eq_sum]
    simp [Finset.univ_eq_empty]
  rw [not_isEmpty_iff] at hE
  let a : ιE → ℝ := fun i ↦ expJobPenalty x (jobs i) (completionTime A i)
  let b : ιE → ℝ := fun i ↦ expJobPenalty x (jobs i) (completionTime S i)
  have hb_pos : ∀ i, 0 < b i := fun i ↦ expJobPenalty_pos hx0 (jobs i) _
  have hcard_pos : (0 : ℝ) < (Fintype.card ιE : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [expTotalCost_eq_sum, expTotalCost_eq_sum]
  change ∑ i : ιE, a i ≤ ((2 * x - 1) / (x - 1)) * ∑ i : ιE, b i
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := δ / (Fintype.card ιE : ℝ)
  have hε_pos : 0 < ε := div_pos hδ hcard_pos
  let Bmax : ℝ := Finset.univ.sup' Finset.univ_nonempty b
  have htend : Filter.Tendsto (fun k : ℕ ↦ x ^ k) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hx
  obtain ⟨K, hK⟩ := (Filter.tendsto_atTop.mp htend (Bmax / ε + 1)).exists
  have hK_bound : ∀ i : ιE, b i / x ^ K < ε := by
    intro i
    have hbi_le : b i ≤ Bmax := Finset.le_sup' b (Finset.mem_univ i)
    have hxK_pos : 0 < x ^ K := pow_pos hx0 K
    rw [div_lt_iff₀ hxK_pos]
    have h1 : Bmax / ε < x ^ K := by linarith
    have h2 : Bmax < x ^ K * ε := (div_lt_iff₀ hε_pos).mp h1
    linarith
  let g : ιE ⊕ (ιE × Fin K) → ℝ := Sum.elim b (fun p ↦ b p.1 / x ^ p.2.val)
  have htail : ∀ T : ℝ, ε ≤ T →
      (Finset.univ.filter (fun i : ιE ↦ T ≤ a i)).card ≤
      (Finset.univ.filter (fun v : ιE ⊕ (ιE × Fin K) ↦ T ≤ g v)).card := by
    intro T hTε
    have hT_pos : 0 < T := lt_of_lt_of_le hε_pos hTε
    let d : ιE → ℝ := fun i ↦ expDeadline x T (jobs i)
    have hA_llf := (isHPF_iff_isLLF hx hT_pos jobs A).mp hA_hpf
    have ha_iff : ∀ i : ιE, T ≤ a i ↔ d i ≤ (completionTime A i : ℝ) := by
      intro i
      change T ≤ expJobPenalty x (jobs i) (completionTime A i) ↔ _
      rw [expJobPenalty_eq_rpow_deadline hx hT_pos]
      have h1 : T ≤ T * x ^ ((completionTime A i : ℝ) - d i) ↔
          1 ≤ x ^ ((completionTime A i : ℝ) - d i) :=
        ⟨fun h ↦ le_of_mul_le_mul_left (by linarith) hT_pos,
         fun h ↦ by nlinarith⟩
      rw [h1, ← Real.rpow_zero x, Real.rpow_le_rpow_left_iff hx]
      constructor <;> intro h <;> linarith
    have hb_iff : ∀ i : ιE, T ≤ b i ↔ d i ≤ (completionTime S i : ℝ) := by
      intro i
      change T ≤ expJobPenalty x (jobs i) (completionTime S i) ↔ _
      rw [expJobPenalty_eq_rpow_deadline hx hT_pos]
      have h1 : T ≤ T * x ^ ((completionTime S i : ℝ) - d i) ↔
          1 ≤ x ^ ((completionTime S i : ℝ) - d i) :=
        ⟨fun h ↦ le_of_mul_le_mul_left (by linarith) hT_pos,
         fun h ↦ by nlinarith⟩
      rw [h1, ← Real.rpow_zero x, Real.rpow_le_rpow_left_iff hx]
      constructor <;> intro h <;> linarith
    have hcount := llf_tail_count_le d (fun i ↦ (jobs i).release) (fun i ↦ (jobs i).procTime)
      (fun i ↦ (jobs i).procTime_pos) hA_val hA_llf hS_val
    have hlcA : lateCount d A = (Finset.univ.filter (fun i : ιE ↦ T ≤ a i)).card :=
      lateCount_eq_card_of_mem_iff d A _ fun i ↦ by simp [ha_iff]
    have hlcS : lateCount d S = (Finset.univ.filter (fun i : ιE ↦ T ≤ b i)).card :=
      lateCount_eq_card_of_mem_iff d S _ fun i ↦ by simp [hb_iff]
    have hRHS_sum : totalExcessLateness d S =
        (Finset.univ.filter (fun p : ιE × Fin K ↦ T ≤ b p.1 / x ^ p.2.val)).card := by
      have hcard_prod :
          (Finset.univ.filter (fun p : ιE × Fin K ↦ T ≤ b p.1 / x ^ p.2.val)).card =
          ∑ i : ιE, (Finset.univ.filter (fun k : Fin K ↦ T ≤ b i / x ^ k.val)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
        · intro p hp
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ p.1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, (Finset.mem_filter.mp hp).2⟩⟩
        · intro p₁ _ p₂ _ h
          exact Prod.ext (congrArg Sigma.fst h) (by cases p₁; cases p₂; cases h; rfl)
        · intro s hs
          refine ⟨(s.1, s.2), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2⟩, rfl⟩
      rw [hcard_prod, totalExcessLateness_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hk_iff : ∀ k : Fin K, T ≤ b i / x ^ k.val ↔
          (k.val : ℤ) ≤ (completionTime S i : ℤ) - ⌈d i⌉ := by
        intro k
        have hxk_pos : 0 < x ^ k.val := pow_pos hx0 k.val
        rw [le_div_iff₀ hxk_pos]
        change T * x ^ k.val ≤ expJobPenalty x (jobs i) (completionTime S i) ↔ _
        rw [expJobPenalty_eq_rpow_deadline hx hT_pos, ← Real.rpow_natCast x k.val,
          mul_le_mul_iff_right₀ hT_pos, Real.rpow_le_rpow_left_iff hx]
        have h1 : (k.val : ℝ) ≤ (completionTime S i : ℝ) - d i ↔
            d i ≤ ((completionTime S i : ℤ) - (k.val : ℤ) : ℤ) := by
          push_cast; constructor <;> intro h <;> linarith
        rw [h1, ← Int.ceil_le]
        omega
      by_cases hdi : d i ≤ (completionTime S i : ℝ)
      · simp only [hdi, ↓reduceIte]
        have hD_le : ⌈d i⌉ ≤ (completionTime S i : ℤ) := Int.ceil_le.mpr hdi
        let m := Int.toNat ((completionTime S i : ℤ) - ⌈d i⌉ + 1)
        have hm_cast : (m : ℤ) = (completionTime S i : ℤ) - ⌈d i⌉ + 1 :=
          Int.toNat_of_nonneg (by omega)
        have hm_le_K : m ≤ K := by
          by_contra hgt
          push Not at hgt
          have hK_le : (K : ℤ) ≤ (completionTime S i : ℤ) - ⌈d i⌉ := by omega
          have hK_real : (K : ℝ) ≤ (completionTime S i : ℝ) - d i := by
            have h1 : ⌈d i⌉ ≤ (completionTime S i : ℤ) - (K : ℤ) := by omega
            have h2 : d i ≤ (((completionTime S i : ℤ) - (K : ℤ) : ℤ) : ℝ) :=
              Int.ceil_le.mp h1
            push_cast at h2; linarith
          have hT_le_bK : T ≤ b i / x ^ K := by
            rw [le_div_iff₀ (pow_pos hx0 K)]
            change T * x ^ K ≤ expJobPenalty x (jobs i) (completionTime S i)
            rw [expJobPenalty_eq_rpow_deadline hx hT_pos, ← Real.rpow_natCast x K,
              mul_le_mul_iff_right₀ hT_pos, Real.rpow_le_rpow_left_iff hx]
            exact hK_real
          have := hK_bound i
          linarith
        have hbij : (Finset.univ.filter (fun k : Fin K ↦ T ≤ b i / x ^ k.val)).card =
            (Finset.range m).card := by
          refine Finset.card_bij (fun k _ ↦ k.val) ?_ ?_ ?_
          · intro k hk
            have hle := (hk_iff k).mp (Finset.mem_filter.mp hk).2
            exact Finset.mem_range.mpr (by omega)
          · intro k₁ _ k₂ _ hEq; exact Fin.ext hEq
          · intro r hr
            have hr_lt : r < m := Finset.mem_range.mp hr
            refine ⟨⟨r, lt_of_lt_of_le hr_lt hm_le_K⟩, ?_, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hk_iff _).mpr (by dsimp only; omega)⟩
        rw [hbij, Finset.card_range]
      · simp only [hdi, ↓reduceIte]
        symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _ hT_le
        have hle := (hk_iff k).mp hT_le
        have hD_le : ⌈d i⌉ ≤ (completionTime S i : ℤ) := by omega
        exact hdi (Int.ceil_le.mp hD_le)
    have hsum_card :
        (Finset.univ.filter (fun v : ιE ⊕ (ιE × Fin K) ↦ T ≤ g v)).card =
        (Finset.univ.filter (fun i : ιE ↦ T ≤ b i)).card +
        (Finset.univ.filter (fun p : ιE × Fin K ↦ T ≤ b p.1 / x ^ p.2.val)).card := by
      let fL := Finset.univ.filter (fun i : ιE ↦ T ≤ b i)
      let fR := Finset.univ.filter (fun p : ιE × Fin K ↦ T ≤ b p.1 / x ^ p.2.val)
      have heq : Finset.univ.filter (fun v : ιE ⊕ (ιE × Fin K) ↦ T ≤ g v) =
          fL.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ fR.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext v
        cases v with
        | inl i => simp [fL, fR, g]
        | inr p => simp [fL, fR, g]
      have hdisj : Disjoint (fL.map ⟨Sum.inl, Sum.inl_injective⟩)
          (fR.map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp h2 with ⟨_, _, hEq⟩
        simp at hEq
      rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    rw [hsum_card, ← hlcA, ← hlcS, ← hRHS_sum]
    exact hcount
  have hlayer := sum_max_sub_le_of_tail_le Finset.univ Finset.univ a g ε htail
  have hLHS_ge : (∑ i : ιE, a i) - δ ≤ ∑ i : ιE, max (a i - ε) 0 := by
    have h1 : ∑ i : ιE, (a i - ε) ≤ ∑ i : ιE, max (a i - ε) 0 :=
      Finset.sum_le_sum fun i _ ↦ le_max_left _ _
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have hδ_eq : (Fintype.card ιE : ℝ) * ε = δ := mul_div_cancel₀ δ (ne_of_gt hcard_pos)
    linarith
  have hRHS_le : ∑ v : ιE ⊕ (ιE × Fin K), max (g v - ε) 0 ≤
      ((2 * x - 1) / (x - 1)) * ∑ i : ιE, b i := by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ i : ιE, max (b i - ε) 0 ≤ ∑ i : ιE, b i := by
      refine Finset.sum_le_sum fun i _ ↦ max_le ?_ (le_of_lt (hb_pos i))
      linarith
    have h2 : ∑ p : ιE × Fin K, max (b p.1 / x ^ p.2.val - ε) 0 ≤
        ∑ p : ιE × Fin K, b p.1 / x ^ p.2.val := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have hp_pos : 0 < b p.1 / x ^ p.2.val := div_pos (hb_pos p.1) (pow_pos hx0 _)
      exact max_le (by linarith) (le_of_lt hp_pos)
    have hgeom : ∑ k : Fin K, (1 : ℝ) / x ^ k.val ≤ x / (x - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (1 : ℝ) / x ^ k)]
      have heq : ∑ k ∈ Finset.range K, (1 : ℝ) / x ^ k = ∑ k ∈ Finset.range K, (x⁻¹) ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [one_div, inv_pow]
      rw [heq, geom_sum_eq (ne_of_lt (inv_lt_one_of_one_lt₀ hx))]
      have h1sub : 0 < 1 - x⁻¹ := by
        have := inv_lt_one_of_one_lt₀ hx; linarith
      have hpow_nn : 0 ≤ (x⁻¹) ^ K := pow_nonneg (inv_nonneg.mpr (le_of_lt hx0)) K
      have hfrac : ((x⁻¹) ^ K - 1) / (x⁻¹ - 1) ≤ 1 / (1 - x⁻¹) := by
        have hEq2 : ((x⁻¹) ^ K - 1) / (x⁻¹ - 1) = (1 - (x⁻¹) ^ K) / (1 - x⁻¹) := by
          rw [← neg_div_neg_eq]
          congr 1 <;> ring
        rw [hEq2]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1sub)
      have hsimp : (1 : ℝ) / (1 - x⁻¹) = x / (x - 1) := by
        field_simp [ne_of_gt hx0, show x - 1 ≠ 0 by linarith]
      linarith
    have h2' : ∑ p : ιE × Fin K, b p.1 / x ^ p.2.val ≤ (x / (x - 1)) * ∑ i : ιE, b i := by
      rw [Fintype.sum_prod_type]
      calc ∑ i : ιE, ∑ k : Fin K, b i / x ^ k.val
          = ∑ i : ιE, b i * ∑ k : Fin K, (1 : ℝ) / x ^ k.val := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              ring
        _ ≤ ∑ i : ιE, b i * (x / (x - 1)) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left hgeom (le_of_lt (hb_pos i))
        _ = (x / (x - 1)) * ∑ i : ιE, b i := by
              rw [← Finset.sum_mul, mul_comm]
    have hcoeff : (1 : ℝ) + x / (x - 1) = (2 * x - 1) / (x - 1) := by
      field_simp [show x - 1 ≠ 0 by linarith]
      ring
    have htot : ∑ i : ιE, b i + (x / (x - 1)) * ∑ i : ιE, b i =
        ((2 * x - 1) / (x - 1)) * ∑ i : ιE, b i := by
      rw [← hcoeff]; ring
    dsimp only [g, Sum.elim_inl, Sum.elim_inr]
    linarith
  linarith

/-- For `x ≥ 2`, `(2 * x - 1) / (x - 1) ≤ 3`, so HPF is `3`-competitive on exponential jobs. -/
theorem hpf_exp_competitive_le_three {ιE : Type*} [Fintype ιE] {x : ℝ} (hx : 2 ≤ x)
    (jobs : ιE → ExpJob) {A S : Schedule ιE}
    (hA_val : IsValidSchedule (fun i ↦ (jobs i).release) (fun i ↦ (jobs i).procTime) A)
    (hA_hpf : IsHPF x jobs A)
    (hS_val : IsValidSchedule (fun i ↦ (jobs i).release) (fun i ↦ (jobs i).procTime) S) :
    expTotalCost x jobs A ≤ 3 * expTotalCost x jobs S := by
  have hx1 : 1 < x := by linarith
  have h1 := hpf_exp_competitive hx1 jobs hA_val hA_hpf hS_val
  have hcost_nn : 0 ≤ expTotalCost x jobs S := by
    rw [expTotalCost_eq_sum]
    exact Finset.sum_nonneg fun i _ ↦ le_of_lt (expJobPenalty_pos (by linarith) (jobs i) _)
  have hcoeff : (2 * x - 1) / (x - 1) ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  exact le_trans h1 (mul_le_mul_of_nonneg_right hcoeff hcost_nn)

/-- **Section 3.2 (line 698)**: For `x ≥ 2`, `(2 * x - 1) / (x - 1) ≤ 4`, so HPF is
`4`-competitive on exponential jobs. -/
theorem hpf_exp_competitive_le_four {ιE : Type*} [Fintype ιE] {x : ℝ} (hx : 2 ≤ x)
    (jobs : ιE → ExpJob) {A S : Schedule ιE}
    (hA_val : IsValidSchedule (fun i ↦ (jobs i).release) (fun i ↦ (jobs i).procTime) A)
    (hA_hpf : IsHPF x jobs A)
    (hS_val : IsValidSchedule (fun i ↦ (jobs i).release) (fun i ↦ (jobs i).procTime) S) :
    expTotalCost x jobs A ≤ 4 * expTotalCost x jobs S := by
  have h3 := hpf_exp_competitive_le_three hx jobs hA_val hA_hpf hS_val
  have hcost_nn : 0 ≤ expTotalCost x jobs S := by
    rw [expTotalCost_eq_sum]
    exact Finset.sum_nonneg fun i _ ↦ le_of_lt (expJobPenalty_pos (by linarith) (jobs i) _)
  linarith

end FiniteLayerCakeAndHPF

section CascadeLowerBoundAndGroupSwap

/-- `n` identical exponential jobs released at time `0`, each with processing time `p > 0` and
starting penalty `s > 0` (Section 3.2, line 593). -/
def identicalExpJobs (n p : ℕ) (hp : 0 < p) (s : ℝ) (hs : 0 < s) : Fin n → ExpJob :=
  fun _ ↦ ⟨0, p, s, hp, hs⟩

/-- Round-robin HPF schedule on `n` identical jobs of processing time `p`: at slot `t < n * p`,
process job `t % n`. -/
def cascadeHPFSchedule (n p : ℕ) (hn : 0 < n) : Schedule (Fin n) :=
  fun t ↦ if t < n * p then some ⟨t % n, Nat.mod_lt t hn⟩ else none

/-- Exact `workDone` formula for `cascadeHPFSchedule`: at time `t ≤ n * p`, job `k` has received
`t / n + (if k < t % n then 1 else 0)` units of work. -/
private lemma workDone_cascadeHPFSchedule (n p : ℕ) (hn : 0 < n) (k : Fin n)
    {t : ℕ} (ht : t ≤ n * p) :
    workDone (cascadeHPFSchedule n p hn) k t = t / n + if k.val < t % n then 1 else 0 := by
  induction t with
  | zero => simp
  | succ m ih =>
    have hm : m < n * p := by omega
    have hprev := ih (by omega)
    have hSm : cascadeHPFSchedule n p hn m = some ⟨m % n, Nat.mod_lt m hn⟩ := by
      simp [cascadeHPFSchedule, hm]
    by_cases hwrap : m % n + 1 = n
    · have hdiv : (m + 1) / n = m / n + 1 := by
        have hdm := Nat.div_add_mod m n
        have hEq : m + 1 = (m / n + 1) * n := by linarith
        rw [hEq, Nat.mul_div_cancel _ hn]
      have hmod : (m + 1) % n = 0 := by
        have hdm := Nat.div_add_mod m n
        have hEq : m + 1 = (m / n + 1) * n := by linarith
        rw [hEq, Nat.mul_mod_left]
      by_cases hkm : k.val = m % n
      · have hEq : cascadeHPFSchedule n p hn m = some k := by
          rw [hSm]; congr 1; exact Fin.ext hkm.symm
        rw [workDone_succ_eq_self _ hEq, hprev, hdiv, hmod]
        have h1 : ¬ (k.val < m % n) := by omega
        have h2 : ¬ (k.val < 0) := by omega
        simp [h1, h2]
      · have hne : cascadeHPFSchedule n p hn m ≠ some k := by
          rw [hSm]; intro h; exact hkm (congrArg Fin.val (Option.some.inj h)).symm
        rw [workDone_succ_of_ne _ hne, hprev, hdiv, hmod]
        have hklt : k.val < m % n := by have := k.isLt; omega
        have h2 : ¬ (k.val < 0) := by omega
        simp [hklt, h2]
    · have hlt_n : m % n + 1 < n := by have := Nat.mod_lt m hn; omega
      have hdiv : (m + 1) / n = m / n := by
        have hdm := Nat.div_add_mod m n
        have hEq : m + 1 = n * (m / n) + (m % n + 1) := by linarith
        rw [hEq, Nat.mul_add_div hn, Nat.div_eq_of_lt hlt_n, add_zero]
      have hmod : (m + 1) % n = m % n + 1 := by
        have hdm := Nat.div_add_mod m n
        have hEq : m + 1 = n * (m / n) + (m % n + 1) := by linarith
        rw [hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_n]
      by_cases hkm : k.val = m % n
      · have hEq : cascadeHPFSchedule n p hn m = some k := by
          rw [hSm]; congr 1; exact Fin.ext hkm.symm
        rw [workDone_succ_eq_self _ hEq, hprev, hdiv, hmod]
        have h1 : ¬ (k.val < m % n) := by omega
        have h2 : k.val < m % n + 1 := by omega
        simp [h1, h2]
      · have hne : cascadeHPFSchedule n p hn m ≠ some k := by
          rw [hSm]; intro h; exact hkm (congrArg Fin.val (Option.some.inj h)).symm
        rw [workDone_succ_of_ne _ hne, hprev, hdiv, hmod]
        by_cases hlt : k.val < m % n
        · have h2 : k.val < m % n + 1 := by omega
          simp [hlt, h2]
        · have h2 : ¬ (k.val < m % n + 1) := by omega
          simp [hlt, h2]

/-- **Section 3.2, Case 1 (line 593)**: On `n ≥ 1` identical exponential jobs of length `p ≥ 1`
and starting penalty `s > 0` with `x > 1`, the round-robin schedule `cascadeHPFSchedule` is a
valid HPF schedule with total cost `s * ∑_{k : Fin n} x ^ (n * (p - 1) + k + 1)`, whereas the
sequential schedule `blockSchedule` is valid with cost `s * ∑_{k : Fin n} x ^ ((k + 1) * p)`. -/
theorem hpf_identical_jobs_cascade_costs {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {x s : ℝ} (hx : 1 < x) (hs : 0 < s) :
    let jobs := identicalExpJobs n p hp s hs
    let A := cascadeHPFSchedule n p hn
    let S := blockSchedule (fun _ : Fin n ↦ p)
    IsValidSchedule (fun i ↦ (jobs i).release) (fun i ↦ (jobs i).procTime) A ∧
    IsHPF x jobs A ∧
    IsValidSchedule (fun i ↦ (jobs i).release) (fun i ↦ (jobs i).procTime) S ∧
    expTotalCost x jobs A = s * ∑ k : Fin n, x ^ (n * (p - 1) + k.val + 1) ∧
    expTotalCost x jobs S = s * ∑ k : Fin n, x ^ ((k.val + 1) * p) := by
  intro jobs A S
  have hA_val : IsValidSchedule (fun i ↦ (jobs i).release) (fun i ↦ (jobs i).procTime) A := by
    rw [isValidSchedule_iff]
    refine ⟨n * p, fun t ht ↦ by simp [A, cascadeHPFSchedule, not_lt.mpr ht],
      fun _ _ _ ↦ Nat.zero_le _, fun k ↦ ?_⟩
    rw [workDone_cascadeHPFSchedule n p hn k le_rfl, Nat.mul_div_right p hn, Nat.mul_mod_right]
    simp [jobs, identicalExpJobs]
  have hA_hpf : IsHPF x jobs A := by
    rw [isHPF_iff]
    intro t ⟨i₀, hi₀⟩
    have hi₀' := (isActive_iff _ _ A i₀ t).mp hi₀
    have ht_lt : t < n * p := by
      by_contra hge
      push Not at hge
      have hidle : ∀ τ, n * p ≤ τ → A τ = none := fun τ hτ ↦ by
        dsimp only [A]
        simp [cascadeHPFSchedule, not_lt.mpr hτ]
      have hdone := workDone_eq_of_idle_ge hidle i₀ hge
      rw [workDone_cascadeHPFSchedule n p hn i₀ le_rfl, Nat.mul_div_right p hn,
        Nat.mul_mod_right] at hdone
      simp only [Nat.not_lt_zero, ↓reduceIte, add_zero] at hdone
      have : (jobs i₀).procTime = p := rfl
      omega
    let c : Fin n := ⟨t % n, Nat.mod_lt t hn⟩
    have hAc : A t = some c := by simp [A, cascadeHPFSchedule, ht_lt, c]
    have hwc : workDone A c t = t / n := by
      rw [workDone_cascadeHPFSchedule n p hn c (le_of_lt ht_lt)]
      simp only [c, lt_self_iff_false, ↓reduceIte, add_zero]
    have hdiv_lt : t / n < p := by
      have h2 : t < p * n := by linarith
      exact Nat.div_lt_of_lt_mul (by linarith)
    refine ⟨c, hAc, (isActive_iff _ _ A c t).mpr ⟨Nat.zero_le t, by rw [hwc]; exact hdiv_lt⟩,
      fun j _ ↦ ?_⟩
    rw [expPotential_eq, expPotential_eq]
    have hwj := workDone_cascadeHPFSchedule n p hn j (le_of_lt ht_lt)
    rw [hwc, hwj]
    refine mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (le_of_lt hx) ?_) (le_of_lt hs)
    change ((t : ℤ) - 0 + ((p : ℤ) - ((t / n + if j.val < t % n then 1 else 0 : ℕ) : ℤ))) ≤
      (t : ℤ) - 0 + ((p : ℤ) - (t / n : ℤ))
    split_ifs <;> omega
  have hS_val : IsValidSchedule (fun i ↦ (jobs i).release) (fun i ↦ (jobs i).procTime) S :=
    isValidSchedule_blockSchedule (fun _ : Fin n ↦ p)
  have hcA : ∀ k : Fin n, completionTime A k = n * (p - 1) + k.val + 1 := by
    intro k
    rw [completionTime_eq_succ_iff hA_val hp]
    have ht_lt : n * (p - 1) + k.val < n * p := by
      have hk := k.isLt
      have hmul : n * (p - 1) + n = n * p := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hp]
      omega
    have hmod : (n * (p - 1) + k.val) % n = k.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
    have hdiv : (n * (p - 1) + k.val) / n = p - 1 := by
      rw [Nat.mul_add_div hn, Nat.div_eq_of_lt k.isLt, add_zero]
    constructor
    · simp only [A, cascadeHPFSchedule, ht_lt, ↓reduceIte]
      congr 1
      exact Fin.ext hmod
    · rw [workDone_cascadeHPFSchedule n p hn k (le_of_lt ht_lt), hdiv, hmod]
      simp only [lt_self_iff_false, ↓reduceIte, add_zero]
      change p - 1 + 1 = p
      omega
  have hcS : ∀ k : Fin n, completionTime S k = (k.val + 1) * p := by
    intro k
    rw [completionTime_blockSchedule (fun _ ↦ hp) k, seqCompletionTime_eq_prev_add]
    rw [Finset.sum_const, smul_eq_mul]
    have hcard : (Finset.univ.filter (fun j : Fin n ↦ j < k)).card = k.val := by
      have hbij : (Finset.univ.filter (fun j : Fin n ↦ j < k)).card =
          (Finset.range k.val).card := by
        refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
        · intro j hj
          have hlt : j.val < k.val := (Finset.mem_filter.mp hj).2
          exact Finset.mem_range.mpr hlt
        · intro j₁ _ j₂ _ hEq; exact Fin.ext hEq
        · intro r hr
          have hr_lt : r < k.val := Finset.mem_range.mp hr
          refine ⟨⟨r, lt_trans hr_lt k.isLt⟩, ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_lt⟩
      rw [hbij, Finset.card_range]
    rw [hcard]
    ring
  refine ⟨hA_val, hA_hpf, hS_val, ?_, ?_⟩
  · rw [expTotalCost_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcA k, expJobPenalty_eq_pow x (jobs k) (Nat.zero_le _)]
    simp [jobs, identicalExpJobs]
  · rw [expTotalCost_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcS k, expJobPenalty_eq_pow x (jobs k) (Nat.zero_le _)]
    simp [jobs, identicalExpJobs]

/-- **Section 3.2, Case 1 (line 593)**: Exact geometric-series limit of the cascading lower bound:
for fixed `n ≥ 1` and `x > 1`, as `p → ∞` the ratio `Cost(cascadeHPF) / Cost(blockSchedule)`
converges to `(x - x ^ (1 - n : ℤ)) / (x - 1)` (which approaches `x / (x - 1)` as `n → ∞`). -/
theorem hpf_cascade_ratio_tendsto {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 1 < x) :
    Filter.Tendsto
      (fun p : ℕ ↦
        (∑ k : Fin n, x ^ (n * (p - 1) + k.val + 1)) /
          (∑ k : Fin n, x ^ ((k.val + 1) * p)))
      Filter.atTop (nhds ((x - x ^ (1 - (n : ℤ))) / (x - 1))) := by
  have hx0 : 0 < x := by linarith
  have hxne : x ≠ 0 := ne_of_gt hx0
  have hx1_ne : x - 1 ≠ 0 := by linarith
  have hnum_eq : ∀ p : ℕ, 1 ≤ p →
      (∑ k : Fin n, x ^ (n * (p - 1) + k.val + 1)) / x ^ (n * p) =
      (x - x ^ (1 - (n : ℤ))) / (x - 1) := by
    intro p hp
    have hmul : n * (p - 1) + n = n * p := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hp]
    have hsum : ∑ k : Fin n, x ^ (n * (p - 1) + k.val + 1) =
        x ^ (n * (p - 1) + 1) * ((x ^ n - 1) / (x - 1)) := by
      rw [← geom_sum_eq (ne_of_gt hx), Finset.mul_sum,
        Fin.sum_univ_eq_sum_range (fun k ↦ x ^ (n * (p - 1) + k + 1))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← pow_add]
      congr 1; omega
    rw [hsum, ← hmul, pow_add]
    have hz : x ^ (1 - (n : ℤ)) = x / x ^ n := by
      rw [zpow_sub₀ hxne, zpow_one, zpow_natCast]
    rw [hz]
    have hpow_ne1 : x ^ (n * (p - 1)) ≠ 0 := ne_of_gt (pow_pos hx0 _)
    have hpow_ne2 : x ^ n ≠ 0 := ne_of_gt (pow_pos hx0 _)
    rw [pow_succ]
    field_simp [hpow_ne1, hpow_ne2, hx1_ne]
    rw [pow_add]
    ring
  have hden_tend : Filter.Tendsto
      (fun p : ℕ ↦ (∑ k : Fin n, x ^ ((k.val + 1) * p)) / x ^ (n * p))
      Filter.atTop (nhds 1) := by
    have heq : ∀ p : ℕ,
        (∑ k : Fin n, x ^ ((k.val + 1) * p)) / x ^ (n * p) =
        ∑ k : Fin n, ((x⁻¹) ^ (n - 1 - k.val)) ^ p := by
      intro p
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk := k.isLt
      have hadd : (k.val + 1) * p + (n - 1 - k.val) * p = n * p := by
        rw [← Nat.add_mul]
        congr 1; omega
      rw [← hadd, pow_add, ← pow_mul, inv_pow, mul_comm (n - 1 - k.val) p]
      have hne1 : x ^ ((k.val + 1) * p) ≠ 0 := ne_of_gt (pow_pos hx0 _)
      have hne2 : x ^ ((n - 1 - k.val) * p) ≠ 0 := ne_of_gt (pow_pos hx0 _)
      field_simp [hne1, hne2]
    simp_rw [heq]
    have hlim : ∑ k : Fin n, (if k.val = n - 1 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
      · simp
      · intro k _ hne
        have : k.val ≠ n - 1 := fun h ↦ hne (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hlim]
    have hpt : ∀ k : Fin n, Filter.Tendsto (fun p : ℕ ↦ ((x⁻¹) ^ (n - 1 - k.val)) ^ p)
        Filter.atTop (nhds (if k.val = n - 1 then (1 : ℝ) else 0)) := by
      intro k
      by_cases hk : k.val = n - 1
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        have hpos : 0 < n - 1 - k.val := by have := k.isLt; omega
        have hlt1 : (x⁻¹) ^ (n - 1 - k.val) < 1 :=
          pow_lt_one₀ (inv_nonneg.mpr (le_of_lt hx0)) (inv_lt_one_of_one_lt₀ hx) (by omega)
        exact tendsto_pow_atTop_nhds_zero_of_lt_one
          (pow_nonneg (inv_nonneg.mpr (le_of_lt hx0)) _) hlt1
    have hsum_tend : ∀ s : Finset (Fin n),
        Filter.Tendsto (fun p : ℕ ↦ ∑ k ∈ s, ((x⁻¹) ^ (n - 1 - k.val)) ^ p)
          Filter.atTop (nhds (∑ k ∈ s, if k.val = n - 1 then (1 : ℝ) else 0)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s' ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hpt a).add ih
    exact hsum_tend Finset.univ
  have hq := (tendsto_const_nhds (x := (x - x ^ (1 - (n : ℤ))) / (x - 1))).div hden_tend one_ne_zero
  rw [div_one] at hq
  refine hq.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with p hp
  change ((x - x ^ (1 - (n : ℤ))) / (x - 1)) /
      ((∑ k : Fin n, x ^ ((k.val + 1) * p)) / x ^ (n * p)) =
    (∑ k : Fin n, x ^ (n * (p - 1) + k.val + 1)) / ∑ k : Fin n, x ^ ((k.val + 1) * p)
  rw [← hnum_eq p hp]
  have hne : x ^ (n * p) ≠ 0 := ne_of_gt (pow_pos hx0 _)
  exact div_div_div_cancel_right₀ hne _ _

/-- **Section 3.2, Case 1 (lines 611–630)**: Exact closed form and strict group-swap inequality
for `x ≥ 2`, `n₂ ≥ 1`, and `0 < ε < y`: the pre-swap penalty sum
`y * x + ∑_{i=2}^{n₂+1} ((y - ε) / x) * x ^ i` is strictly less than `y * x ^ (n₂ + 1)`
(and hence strictly less than the post-swap penalty sum for every `k ≥ 0`). -/
theorem group_swap_inequality {x y ε : ℝ} (hx : 2 ≤ x) (hε : 0 < ε) (hεy : ε < y)
    {n₂ : ℕ} (hn₂ : 1 ≤ n₂) (k : ℕ) :
    y * x + ∑ i ∈ Finset.Icc 2 (n₂ + 1), ((y - ε) / x) * x ^ i =
      y * x + (y - ε) * x * ((x ^ n₂ - 1) / (x - 1)) ∧
    y * x + ∑ i ∈ Finset.Icc 2 (n₂ + 1), ((y - ε) / x) * x ^ i < y * x ^ (n₂ + 1) ∧
    y * x + ∑ i ∈ Finset.Icc 2 (n₂ + 1), ((y - ε) / x) * x ^ i <
      x ^ (k + n₂) * (y * x) +
        x ^ (-(k + n₂ : ℤ)) * ∑ i ∈ Finset.Icc 2 (n₂ + 1), ((y - ε) / x) * x ^ i := by
  have hx0 : 0 < x := by linarith
  have hxne : x ≠ 0 := ne_of_gt hx0
  have hx1_pos : 0 < x - 1 := by linarith
  have hx1_ne : x - 1 ≠ 0 := ne_of_gt hx1_pos
  have hsum_eq : ∑ i ∈ Finset.Icc 2 (n₂ + 1), ((y - ε) / x) * x ^ i =
      (y - ε) * x * ((x ^ n₂ - 1) / (x - 1)) := by
    have hshift : ∑ i ∈ Finset.Icc 2 (n₂ + 1), ((y - ε) / x) * x ^ i =
        ∑ j ∈ Finset.range n₂, ((y - ε) * x) * x ^ j := by
      refine Finset.sum_bij (fun i _ ↦ i - 2) ?_ ?_ ?_ ?_
      · intro i hi
        have := Finset.mem_Icc.mp hi
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ hEq
        have := Finset.mem_Icc.mp hi₁
        have := Finset.mem_Icc.mp hi₂
        omega
      · intro j hj
        have := Finset.mem_range.mp hj
        refine ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
        have hpow : x ^ i = x ^ 2 * x ^ (i - 2) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]
        field_simp [hxne]
    rw [hshift, ← Finset.mul_sum, geom_sum_eq (ne_of_gt (by linarith : 1 < x))]
  have hstrict : y * x + (y - ε) * x * ((x ^ n₂ - 1) / (x - 1)) < y * x ^ (n₂ + 1) := by
    have hpow_ge : 2 ≤ x ^ n₂ := by
      calc (2 : ℝ) = 2 ^ 1 := by ring
        _ ≤ x ^ 1 := by linarith
        _ ≤ x ^ n₂ := pow_le_pow_right₀ (by linarith) hn₂
    have hxn_sub_pos : 0 < x ^ n₂ - 1 := by linarith
    have hdiff_pos : 0 < ((x - 2) * y + ε) * x * (x ^ n₂ - 1) := by
      have hy_pos : 0 < y := by linarith
      have hterm : 0 < (x - 2) * y + ε := by nlinarith
      positivity
    have hident : (y * x ^ (n₂ + 1) - (y * x + (y - ε) * x * ((x ^ n₂ - 1) / (x - 1)))) *
        (x - 1) = ((x - 2) * y + ε) * x * (x ^ n₂ - 1) := by
      rw [pow_succ]
      field_simp [hx1_ne]
      ring
    nlinarith
  refine ⟨by rw [hsum_eq], by rw [hsum_eq]; exact hstrict, ?_⟩
  have hsum_pos : 0 < ∑ i ∈ Finset.Icc 2 (n₂ + 1), ((y - ε) / x) * x ^ i := by
    rw [hsum_eq]
    have hpow_ge : 2 ≤ x ^ n₂ := by
      calc (2 : ℝ) = 2 ^ 1 := by ring
        _ ≤ x ^ 1 := by linarith
        _ ≤ x ^ n₂ := pow_le_pow_right₀ (by linarith) hn₂
    have hye : 0 < y - ε := by linarith
    have hxn : 0 < x ^ n₂ - 1 := by linarith
    positivity
  have htail_pos : 0 < x ^ (-(k + n₂ : ℤ)) *
      ∑ i ∈ Finset.Icc 2 (n₂ + 1), ((y - ε) / x) * x ^ i := by
    have hz : 0 < x ^ (-(k + n₂ : ℤ)) := zpow_pos hx0 _
    positivity
  have hfirst_ge : y * x ^ (n₂ + 1) ≤ x ^ (k + n₂) * (y * x) := by
    have hpow_le : x ^ n₂ ≤ x ^ (k + n₂) := pow_le_pow_right₀ (by linarith) (Nat.le_add_left n₂ k)
    have hmul : y * x ^ (n₂ + 1) = x ^ n₂ * (y * x) := by rw [pow_succ]; ring
    rw [hmul]
    have hyx : 0 < y * x := by nlinarith
    exact mul_le_mul_of_nonneg_right hpow_le (le_of_lt hyx)
  rw [hsum_eq] at htail_pos ⊢
  linarith

end CascadeLowerBoundAndGroupSwap

end Papers.arxiv_2301_10377
