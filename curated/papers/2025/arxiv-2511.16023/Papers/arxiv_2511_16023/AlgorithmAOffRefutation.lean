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

public import Papers.arxiv_2511_16023.AlgorithmAOff

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutation of Algorithm 1 (`code` A_Off) and the Section 2.1 Charging Analysis

Unconditional disproofs, under standard Lean axioms, of the competitive-ratio claim for Algorithm 1
(`code` `A_Off`, `main.tex:123-155`) and its Section 2.1 charging analysis (`main.tex:170, 224`) in
Nadim A. Mottu, *"Real Time Proportional Throughput Maximization: How much advance notice should you
give your scheduler?"* (`arXiv:2511.16023`).

For every `t ∈ (0, 1]`, every `OfflineOptimalOracle`, and every `N ≥ 1`, an explicit chain of
tight `t`-advance-notice jobs causes `A_Off` to repeatedly replace its single planned job before it
ever starts, ultimately executing only the last job of length `≤ 101 / 100` while the offline
optimum is at least `N`.

## Main results

- `Papers.arxiv_2511_16023.algorithmAOff_counterexample`: explicit `t`-advance-notice family
  giving `optValue Js ≥ N` and `algValue (algorithmAOff off) Js ≤ 101 / 100`.
- `Papers.arxiv_2511_16023.algorithmAOff_not_competitive`: `algorithmAOff off` achieves no
  positive asymptotic competitive ratio `c > 0` for any `t ∈ (0, 1]`.
- `Papers.arxiv_2511_16023.theorem_2_1_algorithmAOff_refutation`: direct refutation of
  Theorem 2.1 (`main.tex:123-155`) for the paper's constructed Algorithm 1 (`A_Off`).
- `Papers.arxiv_2511_16023.charging_bound_refutation`: direct refutation of the Section 2.1
  charging inequality `(2 + t⁻¹) * A_Off ≥ Opt` (`main.tex:224`).
- `Papers.arxiv_2511_16023.charging_rule1_refutation`: direct refutation of Rule 1 of the
  charging partition (`main.tex:170`).
- `Papers.arxiv_2511_16023.nonvacuity_algorithmAOff`: unconditional non-degenerate witness for
  `OfflineOptimalOracle` and `algorithmAOff`.

## References

- Nadim A. Mottu, *Real Time Proportional Throughput Maximization: How much advance notice should
  you give your scheduler?*, `arXiv:2511.16023`.
-/

public section

namespace Papers.arxiv_2511_16023

/-! ### Explicit Counterexample Chain Refuting Algorithm 1 (`A_Off`) -/

/-- The `k`-th job in the Algorithm 1 refutation chain for `t ∈ (0, 1]` and `K ≥ 1`:
- `p_k = 1 + k * ε` (with `ε = 1 / (100 * K)`),
- `r_k = 2 + (19 / 20) * t * k`,
- `d_k = r_k + p_k` (tight),
- `a_k = r_k - t * p_k` (exact `t`-advance-notice). -/
private noncomputable def chainJob (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (K : ℕ) (hK : 1 ≤ K) (k : Fin K) : Job :=
  let ε : ℝ := 1 / (100 * (K : ℝ))
  let p : ℝ := 1 + (k.1 : ℝ) * ε
  let r : ℝ := 2 + (19 / 20) * t * (k.1 : ℝ)
  let a : ℝ := r - t * p
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hεpos : 0 < ε := by positivity
  have hk_lt : (k.1 : ℝ) < (K : ℝ) := Nat.cast_lt.mpr k.2
  have hkε : (k.1 : ℝ) * ε < 1 / 100 := by
    simp only [ε]
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hp_pos : 0 < p := by simp only [p]; positivity
  have ha_nonneg : 0 ≤ a := by
    simp only [a, r, p]
    have h1 : t * (1 + (k.1 : ℝ) * ε) ≤ 1 * (1 + 1 / 100) := by nlinarith
    have h2 : 0 ≤ (19 / 20 : ℝ) * t * (k.1 : ℝ) := by positivity
    linarith
  ⟨a, r, p, r + p, ha_nonneg, by positivity, le_of_lt hp_pos, by positivity⟩

private noncomputable def chainList (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (K : ℕ) (hK : 1 ≤ K) : List Job :=
  List.ofFn (chainJob t ht0 ht1 K hK)

private theorem chainList_length {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {K : ℕ} (hK : 1 ≤ K) :
    (chainList t ht0 ht1 K hK).length = K := by
  simp [chainList]

private theorem chainList_getElem {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {K : ℕ} (hK : 1 ≤ K)
    (i : Fin (chainList t ht0 ht1 K hK).length) :
    (chainList t ht0 ht1 K hK)[i] =
      chainJob t ht0 ht1 K hK ⟨i.1, lt_of_lt_of_eq i.2 (chainList_length ht0 ht1 hK)⟩ := by
  change (List.ofFn (chainJob t ht0 ht1 K hK))[i.1] = _
  rw [List.getElem_ofFn]

private theorem chainList_advanceNotice {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    {K : ℕ} (hK : 1 ≤ K) :
    AllAdvanceNotice t (chainList t ht0 ht1 K hK) := by
  rw [allAdvanceNotice_iff]
  intro J hJ
  simp only [chainList, List.mem_ofFn] at hJ
  rcases hJ with ⟨k, rfl⟩
  rw [hasAdvanceNotice_iff]
  simp only [chainJob]
  linarith

private theorem chainList_p_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {K : ℕ} (hK : 1 ≤ K)
    (u : Fin (chainList t ht0 ht1 K hK).length) :
    1 ≤ ((chainList t ht0 ht1 K hK)[u]).p ∧ ((chainList t ht0 ht1 K hK)[u]).p ≤ 101 / 100 := by
  rw [chainList_getElem]
  simp only [chainJob]
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hle : (u.1 : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast le_of_lt (lt_of_lt_of_eq u.2 (chainList_length ht0 ht1 hK))
  have h0 : 0 ≤ (u.1 : ℝ) * (1 / (100 * (K : ℝ))) := by positivity
  have h1 : (u.1 : ℝ) * (1 / (100 * (K : ℝ))) ≤ 1 / 100 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact ⟨by linarith, by linarith⟩

private theorem chainJob_a_strict {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {K : ℕ} (hK : 1 ≤ K)
    (j k : Fin K) (hjk : j.1 < k.1) :
    (chainJob t ht0 ht1 K hK j).a < (chainJob t ht0 ht1 K hK k).a := by
  let ε : ℝ := 1 / (100 * (K : ℝ))
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hεle : ε ≤ 1 / 100 := by
    simp only [ε]
    have h1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  simp only [chainJob]
  have hdiff : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hjk
  have h1 : 0 < 19 / 20 - ε := by linarith
  have hkj : 0 < (k.1 : ℝ) - (j.1 : ℝ) := by linarith
  have hmul : 0 < t * ((19 / 20 - ε) * ((k.1 : ℝ) - (j.1 : ℝ))) :=
    mul_pos ht0 (mul_pos h1 hkj)
  linarith [show (2 + 19 / 20 * t * ↑k - t * (1 + ↑k * ε)) -
      (2 + 19 / 20 * t * ↑j - t * (1 + ↑j * ε)) =
      t * ((19 / 20 - ε) * ((k.1 : ℝ) - (j.1 : ℝ))) by ring]

private theorem chainJob_a_next_lt_r {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {K : ℕ} (hK : 1 ≤ K)
    (j k : Fin K) (hjk : j.1 + 1 = k.1) :
    (chainJob t ht0 ht1 K hK k).a < (chainJob t ht0 ht1 K hK j).r := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  simp only [chainJob]
  have hkeq : (k.1 : ℝ) = (j.1 : ℝ) + 1 := by exact_mod_cast hjk.symm
  rw [hkeq]
  have hkε0 : 0 ≤ ((j.1 : ℝ) + 1) * (1 / (100 * (K : ℝ))) := by positivity
  nlinarith

private theorem chainJob_a_lt_r_self {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {K : ℕ} (hK : 1 ≤ K)
    (k : Fin K) :
    (chainJob t ht0 ht1 K hK k).a < (chainJob t ht0 ht1 K hK k).r := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  simp only [chainJob]
  have h0 : 0 ≤ (k.1 : ℝ) * (1 / (100 * (K : ℝ))) := by positivity
  nlinarith

private theorem chainJob_r_lt_a_skip2 {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {K : ℕ} (hK : 1 ≤ K)
    (j k : Fin K) (hjk : j.1 + 2 ≤ k.1) :
    (chainJob t ht0 ht1 K hK j).r < (chainJob t ht0 ht1 K hK k).a := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hk_lt : (k.1 : ℝ) < (K : ℝ) := Nat.cast_lt.mpr k.2
  have hkε : (k.1 : ℝ) * (1 / (100 * (K : ℝ))) < 1 / 100 := by
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hdiff : (j.1 : ℝ) + 2 ≤ (k.1 : ℝ) := by exact_mod_cast hjk
  simp only [chainJob]
  nlinarith

private noncomputable def chainTargetState (chain : List Job) (m : ℕ) :
    AOffState chain.length :=
  ⟨fun _ ↦ none, 0, fun i ↦ if i.1 = m then some (chain[i]).r else none⟩

private theorem commitPlan_no_commit (Js : List Job) (st : AOffState Js.length)
    (p : ℝ → Prop) [DecidablePred p]
    (hex : ∀ i, st.exec i = none) (hbusy : st.busyUntil = 0)
    (hpl : ∀ i s, st.plan i = some s → ¬ p s) :
    commitPlan Js st p = ⟨fun _ ↦ none, 0, fun _ ↦ none⟩ := by
  apply AOffState.ext
  · funext i
    rw [commitPlan_exec, hex i]
    cases h : st.plan i with
    | none => rfl
    | some s =>
      have hnot := hpl i s h
      simp [hnot]
  · rw [commitPlan_busyUntil, hbusy]
    have hfold : ∀ (l : List (Fin Js.length)) (a : ℝ),
        l.foldl (fun acc i ↦
          match st.exec i, st.plan i with
          | none, some s => if p s then max acc (s + (Js[i]).p) else acc
          | _, _ => acc) a = a := by
      intro l
      induction l with
      | nil => intro a; rfl
      | cons i is ih =>
        intro a
        simp only [List.foldl_cons]
        have hstep : (match st.exec i, st.plan i with
            | none, some s => if p s then max a (s + (Js[i]).p) else a
            | _, _ => a) = a := by
          rw [hex i]
          cases h : st.plan i with
          | none => rfl
          | some s => simp [hpl i s h]
        rw [hstep]
        exact ih a
    exact hfold (List.finRange Js.length) 0
  · funext i
    exact commitPlan_plan Js st p i

private theorem aOffStep_chain_zero (off : OfflineOptimalOracle) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) {K : ℕ} (hK : 1 ≤ K) (hm : 0 < K) :
    aOffStep off (chainList t ht0 ht1 K hK) ⟨fun _ ↦ none, 0, fun _ ↦ none⟩
      (chainJob t ht0 ht1 K hK ⟨0, hm⟩).a =
      chainTargetState (chainList t ht0 ht1 K hK) 0 := by
  classical
  set chain := chainList t ht0 ht1 K hK
  have hlen : chain.length = K := chainList_length ht0 ht1 hK
  have hget : ∀ i : Fin chain.length,
      chain[i] = chainJob t ht0 ht1 K hK ⟨i.1, lt_of_lt_of_eq i.2 hlen⟩ :=
    chainList_getElem ht0 ht1 hK
  let τ : ℝ := (chainJob t ht0 ht1 K hK ⟨0, hm⟩).a
  have hτ0 : 0 ≤ τ := (chainJob t ht0 ht1 K hK ⟨0, hm⟩).ha
  have hL : max (0 : ℝ) τ = τ := max_eq_right hτ0
  let : DecidablePred (fun s : ℝ ↦ s ≤ τ) := Classical.decPred (fun s : ℝ ↦ s ≤ τ)
  have hst1 : commitPlan chain ⟨fun _ ↦ none, 0, fun _ ↦ none⟩ (fun s ↦ s ≤ τ) =
      ⟨fun _ ↦ none, 0, fun _ ↦ none⟩ :=
    commitPlan_no_commit chain _ _ (fun _ ↦ rfl) rfl (fun _ _ h ↦ by cases h)
  let idx0 : Fin chain.length := ⟨0, lt_of_lt_of_eq hm hlen.symm⟩
  have hact0 : aOffActiveIdx chain (fun _ ↦ none) τ τ = [idx0] := by
    have hpred : ∀ i : Fin chain.length,
        (decide (i = idx0) = true) ↔
        ((chain[i]).a ≤ τ ∧ (fun _ : Fin chain.length ↦ (none : Option ℝ)) i = none ∧
          max (chain[i]).r τ + (chain[i]).p ≤ (chain[i]).d) := by
      intro i
      simp only [decide_eq_true_iff, true_and]
      rw [hget i]
      constructor
      · rintro rfl
        simp only [idx0]
        have halt := chainJob_a_lt_r_self ht0 ht1 hK ⟨0, hm⟩
        refine ⟨le_rfl, ?_⟩
        rw [max_eq_left (le_of_lt halt)]
        simp [chainJob]
      · rintro ⟨ha_le, -⟩
        by_contra hne
        have hgt : 0 < i.1 := Nat.pos_of_ne_zero (fun h ↦ hne (Fin.ext h))
        have hst := chainJob_a_strict ht0 ht1 hK ⟨0, hm⟩ ⟨i.1, lt_of_lt_of_eq i.2 hlen⟩ hgt
        linarith
    rw [aOffActiveIdx_eq_filter chain (fun _ ↦ none) τ τ (fun i ↦ decide (i = idx0)) hpred]
    have hnd := (List.nodup_finRange chain.length).filter (fun i ↦ decide (i = idx0))
    have hmem_iff : ∀ x, x ∈ (List.finRange chain.length).filter (fun i ↦ decide (i = idx0)) ↔
        x ∈ [idx0] := fun x ↦ by simp [List.mem_finRange]
    have hperm := (List.perm_ext_iff_of_nodup hnd (List.nodup_singleton idx0)).mpr hmem_iff
    exact List.perm_singleton.mp hperm
  let J0' : Job := cutoffJob τ (chain[idx0])
  have hJ0'_r : J0'.r = (chain[idx0]).r := by
    rw [cutoffJob_r, hget idx0]
    exact max_eq_left (le_of_lt (chainJob_a_lt_r_self ht0 ht1 hK ⟨0, hm⟩))
  have hJ0'_p : 0 < J0'.p := by
    rw [cutoffJob_p, hget idx0]
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    simp only [chainJob]
    positivity
  have hJ0'_feas : J0'.r + J0'.p ≤ J0'.d := by
    rw [hJ0'_r, cutoffJob_p, cutoffJob_d, hget idx0]
    simp [chainJob]
  have hoff0 : off.run [J0'] ⟨0, by simp⟩ = some (chain[idx0]).r := by
    have hopt := off.optimal [J0']
    have hopt_ge : J0'.p ≤ optValue [J0'] := by
      let S1 : Fin [J0'].length → Option ℝ := fun _ ↦ some J0'.r
      have hv : IsValidSchedule [J0'] S1 := by
        rw [isValidSchedule_iff]
        exact ⟨fun i s hs ↦ by
            have hi : i = ⟨0, by simp⟩ := Fin.eq_zero i
            subst hi
            have hsr : s = J0'.r := Option.some.inj hs.symm
            subst hsr
            exact ⟨le_rfl, hJ0'_feas⟩,
          fun i j _ _ hij ↦ absurd (by rw [Fin.eq_zero i, Fin.eq_zero j]) hij⟩
      have hval : scheduleValue [J0'] S1 = J0'.p := by
        rw [scheduleValue_eq_sum]
        simp [S1]
      simpa [hval] using scheduleValue_le_optValue hv
    cases hrun : off.run [J0'] ⟨0, by simp⟩ with
    | none =>
      exfalso
      have hval0 : scheduleValue [J0'] (off.run [J0']) = 0 := by
        rw [scheduleValue_eq_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi : i = ⟨0, by simp⟩ := Fin.eq_zero i
        rw [hi, hrun]
        simp
      linarith
    | some s =>
      have hvf := (isValidSchedule_iff.mp (off.valid [J0'])).1 ⟨0, by simp⟩ s hrun
      have hs_eq : s = (chain[idx0]).r := by
        have h1 : J0'.r ≤ s := hvf.1
        have h2 : s + J0'.p ≤ J0'.d := hvf.2
        rw [hJ0'_r] at h1
        rw [cutoffJob_p, cutoffJob_d] at h2
        rw [hget idx0] at h1 h2 ⊢
        simp only [chainJob] at h1 h2 ⊢
        linarith
      rw [hs_eq]
  rw [aOffStep_eq]
  dsimp only
  change AOffState.mk
    (commitPlan chain ⟨fun _ ↦ none, 0, fun _ ↦ none⟩ (fun s ↦ s ≤ τ)).exec
    (commitPlan chain ⟨fun _ ↦ none, 0, fun _ ↦ none⟩ (fun s ↦ s ≤ τ)).busyUntil
    (aOffPlanFromIdx off chain
      (aOffActiveIdx chain (commitPlan chain ⟨fun _ ↦ none, 0, fun _ ↦ none⟩ (fun s ↦ s ≤ τ)).exec
        τ (max (commitPlan chain ⟨fun _ ↦ none, 0, fun _ ↦ none⟩ (fun s ↦ s ≤ τ)).busyUntil τ))
      (max (commitPlan chain ⟨fun _ ↦ none, 0, fun _ ↦ none⟩ (fun s ↦ s ≤ τ)).busyUntil τ)) =
    chainTargetState chain 0
  rw [hst1]
  simp only [hL, hact0]
  apply AOffState.ext
  · rfl
  · rfl
  · funext i
    dsimp only
    rw [aOffPlanFromIdx_apply]
    simp only [List.map_cons, List.map_nil]
    by_cases hi0 : i.1 = 0
    · have hieq : i = idx0 := Fin.ext hi0
      subst hieq
      have hidx : [idx0].idxOf? idx0 = some 0 := by
        rw [List.idxOf?_eq_some_iff]
        exact ⟨by simp, by simp, fun j hj _ ↦ by omega⟩
      simp only [hidx, List.length_singleton, Nat.zero_lt_one, ↓reduceDIte]
      change off.run [J0'] ⟨0, by simp⟩ = if idx0.1 = 0 then some (chain[idx0]).r else none
      rw [hoff0]
      simp [idx0]
    · have hine : i ≠ idx0 := fun h ↦ hi0 (congrArg Fin.val h)
      have hnone : [idx0].idxOf? i = none := by
        rw [List.idxOf?_eq_none_iff]
        simp [hine]
      simp [chainTargetState, hnone, hi0]

private theorem aOffStep_chain_succ (off : OfflineOptimalOracle) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) {K : ℕ} (hK : 1 ≤ K) {m : ℕ} (hm : m + 1 < K) :
    aOffStep off (chainList t ht0 ht1 K hK) (chainTargetState (chainList t ht0 ht1 K hK) m)
      (chainJob t ht0 ht1 K hK ⟨m + 1, hm⟩).a =
      chainTargetState (chainList t ht0 ht1 K hK) (m + 1) := by
  classical
  set chain := chainList t ht0 ht1 K hK
  have hm_lt : m < K := by omega
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let ε : ℝ := 1 / (100 * (K : ℝ))
  have hεpos : 0 < ε := by positivity
  have hlen : chain.length = K := chainList_length ht0 ht1 hK
  have hget : ∀ i : Fin chain.length,
      chain[i] = chainJob t ht0 ht1 K hK ⟨i.1, lt_of_lt_of_eq i.2 hlen⟩ :=
    chainList_getElem ht0 ht1 hK
  let τ : ℝ := (chainJob t ht0 ht1 K hK ⟨m + 1, hm⟩).a
  have hτ0 : 0 ≤ τ := (chainJob t ht0 ht1 K hK ⟨m + 1, hm⟩).ha
  have hL : max (0 : ℝ) τ = τ := max_eq_right hτ0
  let : DecidablePred (fun s : ℝ ↦ s ≤ τ) := Classical.decPred (fun s : ℝ ↦ s ≤ τ)
  have hst1 : commitPlan chain (chainTargetState chain m) (fun s ↦ s ≤ τ) =
      ⟨fun _ ↦ none, 0, fun _ ↦ none⟩ := by
    refine commitPlan_no_commit chain _ _ (fun _ ↦ rfl) rfl fun i s hs ↦ ?_
    dsimp only [chainTargetState] at hs
    by_cases him : i.1 = m
    · simp only [him, ↓reduceIte, Option.some.injEq] at hs
      subst hs
      have hlt : τ < (chain[i]).r := by
        rw [hget i]
        exact chainJob_a_next_lt_r ht0 ht1 hK
          ⟨i.1, lt_of_lt_of_eq i.2 hlen⟩ ⟨m + 1, hm⟩ (show i.1 + 1 = m + 1 by omega)
      exact not_le.mpr hlt
    · simp only [him, ↓reduceIte, reduceCtorEq] at hs
  let idx_m : Fin chain.length := ⟨m, lt_of_lt_of_eq hm_lt hlen.symm⟩
  let idx_m1 : Fin chain.length := ⟨m + 1, lt_of_lt_of_eq hm hlen.symm⟩
  have hact : aOffActiveIdx chain (fun _ ↦ none) τ τ = [idx_m, idx_m1] := by
    have hpred : ∀ i : Fin chain.length,
        (decide (i = idx_m ∨ i = idx_m1) = true) ↔
        ((chain[i]).a ≤ τ ∧ (fun _ : Fin chain.length ↦ (none : Option ℝ)) i = none ∧
          max (chain[i]).r τ + (chain[i]).p ≤ (chain[i]).d) := by
      intro i
      simp only [decide_eq_true_iff, true_and]
      rw [hget i]
      constructor
      · intro h
        rcases h with rfl | rfl
        · simp only [idx_m]
          have ha_lt := chainJob_a_strict ht0 ht1 hK ⟨m, hm_lt⟩ ⟨m + 1, hm⟩ (Nat.lt_succ_self m)
          have hτ_lt_r := chainJob_a_next_lt_r ht0 ht1 hK ⟨m, hm_lt⟩ ⟨m + 1, hm⟩ rfl
          refine ⟨le_of_lt ha_lt, ?_⟩
          rw [max_eq_left (le_of_lt hτ_lt_r)]
          simp [chainJob]
        · simp only [idx_m1]
          have hτ_lt_r := chainJob_a_lt_r_self ht0 ht1 hK ⟨m + 1, hm⟩
          refine ⟨le_rfl, ?_⟩
          rw [max_eq_left (le_of_lt hτ_lt_r)]
          simp [chainJob]
      · intro ⟨ha_le, hfeas⟩
        have hi_le : i.1 ≤ m + 1 := by
          by_contra hgt
          push Not at hgt
          have hst := chainJob_a_strict ht0 ht1 hK ⟨m + 1, hm⟩ ⟨i.1, lt_of_lt_of_eq i.2 hlen⟩ hgt
          linarith
        have hi_ge : m ≤ i.1 := by
          by_contra hlt
          push Not at hlt
          have hr_lt := chainJob_r_lt_a_skip2 ht0 ht1 hK
            ⟨i.1, lt_of_lt_of_eq i.2 hlen⟩ ⟨m + 1, hm⟩ (show i.1 + 2 ≤ m + 1 by omega)
          have hmax : max (chainJob t ht0 ht1 K hK ⟨i.1, lt_of_lt_of_eq i.2 hlen⟩).r τ = τ :=
            max_eq_right (le_of_lt hr_lt)
          rw [hmax] at hfeas
          simp only [τ, chainJob] at hr_lt hfeas
          linarith
        have hcases : i.1 = m ∨ i.1 = m + 1 := by omega
        rcases hcases with h1 | h2
        · left; exact Fin.ext h1
        · right; exact Fin.ext h2
    rw [aOffActiveIdx_eq_filter chain (fun _ ↦ none) τ τ
      (fun i ↦ decide (i = idx_m ∨ i = idx_m1)) hpred]
    have hlt_pw : ((List.finRange chain.length).filter
        (fun i ↦ decide (i = idx_m ∨ i = idx_m1))).Pairwise (· < ·) := by
      have hfin : (List.finRange chain.length).Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        simp [Fin.lt_def, hab]
      exact hfin.filter _
    have htarget_pw : ([idx_m, idx_m1] : List (Fin chain.length)).Pairwise (· < ·) := by
      simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil, and_true]
      exact ⟨Nat.lt_succ_self m, fun _ h ↦ by cases h⟩
    have hmem_iff : ∀ x, x ∈ (List.finRange chain.length).filter
        (fun i ↦ decide (i = idx_m ∨ i = idx_m1)) ↔ x ∈ [idx_m, idx_m1] :=
      fun x ↦ by simp [List.mem_finRange]
    have hperm := (List.perm_ext_iff_of_nodup
      (hlt_pw.imp fun h ↦ ne_of_lt h) (htarget_pw.imp fun h ↦ ne_of_lt h)).mpr hmem_iff
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
      (hlt_pw.imp fun h ↦ le_of_lt h) (htarget_pw.imp fun h ↦ le_of_lt h)
  let Jm' : Job := cutoffJob τ (chain[idx_m])
  let Jm1' : Job := cutoffJob τ (chain[idx_m1])
  have hJm'_r : Jm'.r = (chain[idx_m]).r := by
    rw [cutoffJob_r, hget idx_m]
    exact max_eq_left (le_of_lt (chainJob_a_next_lt_r ht0 ht1 hK ⟨m, hm_lt⟩ ⟨m + 1, hm⟩ rfl))
  have hJm1'_r : Jm1'.r = (chain[idx_m1]).r := by
    rw [cutoffJob_r, hget idx_m1]
    exact max_eq_left (le_of_lt (chainJob_a_lt_r_self ht0 ht1 hK ⟨m + 1, hm⟩))
  have hJm'_p : Jm'.p = 1 + (m : ℝ) * ε := by
    rw [cutoffJob_p, hget idx_m]; rfl
  have hJm1'_p : Jm1'.p = 1 + ((m + 1 : ℕ) : ℝ) * ε := by
    rw [cutoffJob_p, hget idx_m1]; rfl
  have hp_lt : Jm'.p < Jm1'.p := by
    rw [hJm'_p, hJm1'_p]; push_cast; nlinarith
  have hJm1'_feas : Jm1'.r + Jm1'.p ≤ Jm1'.d := by
    rw [hJm1'_r, cutoffJob_p, cutoffJob_d, hget idx_m1]; simp [chainJob]
  have hconflict : ¬ (∃ s0 s1, (Jm'.r ≤ s0 ∧ s0 + Jm'.p ≤ Jm'.d) ∧
      (Jm1'.r ≤ s1 ∧ s1 + Jm1'.p ≤ Jm1'.d) ∧
      Disjoint (Jm'.execInterval s0) (Jm1'.execInterval s1)) := by
    rintro ⟨s0, s1, h0, h1, hdisj⟩
    have hs0 : s0 = Jm'.r := by
      have hd : Jm'.d = Jm'.r + Jm'.p := by
        rw [hJm'_r, cutoffJob_p, cutoffJob_d, hget idx_m]; simp [chainJob]
      linarith
    have hs1 : s1 = Jm1'.r := by
      have hd : Jm1'.d = Jm1'.r + Jm1'.p := by
        rw [hJm1'_r, cutoffJob_p, cutoffJob_d, hget idx_m1]; simp [chainJob]
      linarith
    subst hs0; subst hs1
    have hmem1 : Jm1'.r ∈ Jm'.execInterval Jm'.r := by
      rw [Job.mem_execInterval_iff, hJm'_r, hJm1'_r, hJm'_p, hget idx_m, hget idx_m1]
      simp only [chainJob, idx_m, idx_m1]
      push_cast
      have hmε0 : 0 ≤ (m : ℝ) * ε := by positivity
      constructor <;> nlinarith
    have hmem2 : Jm1'.r ∈ Jm1'.execInterval Jm1'.r := by
      rw [Job.mem_execInterval_iff]
      have hm1ε0 : 0 ≤ ((m + 1 : ℕ) : ℝ) * ε := by positivity
      exact ⟨le_rfl, by rw [hJm1'_p]; linarith⟩
    exact Set.disjoint_left.mp hdisj hmem1 hmem2
  have hopt_ge : Jm1'.p ≤ optValue [Jm', Jm1'] := by
    let S1 : Fin [Jm', Jm1'].length → Option ℝ := fun i ↦ if i.1 = 1 then some Jm1'.r else none
    have hv : IsValidSchedule [Jm', Jm1'] S1 := by
      rw [isValidSchedule_iff]
      refine ⟨?_, ?_⟩
      · intro i s hs
        by_cases hi1 : i.1 = 1
        · have hs' : s = Jm1'.r := by simp [S1, hi1] at hs; exact hs.symm
          subst hs'
          have hi_eq : i = ⟨1, by simp⟩ := Fin.ext hi1
          subst hi_eq
          exact ⟨le_rfl, hJm1'_feas⟩
        · simp [S1, hi1] at hs
      · intro i j _ _ hij hi hj
        by_cases hi1 : i.1 = 1
        · by_cases hj1 : j.1 = 1
          · exact absurd (Fin.ext (by omega)) hij
          · simp [S1, hj1] at hj
        · simp [S1, hi1] at hi
    have hval : scheduleValue [Jm', Jm1'] S1 = Jm1'.p := by
      rw [scheduleValue_eq_sum]
      rw [Finset.sum_eq_single (⟨1, by simp⟩ : Fin [Jm', Jm1'].length)]
      · simp [S1]
      · intro i _ hne
        have hi1 : i.1 ≠ 1 := fun h ↦ hne (Fin.ext h)
        simp [S1, hi1]
      · intro h; exact absurd (Finset.mem_univ _) h
    simpa [hval] using scheduleValue_le_optValue hv
  have hoff_0 : off.run [Jm', Jm1'] ⟨0, by simp⟩ = none := by
    cases h0 : off.run [Jm', Jm1'] ⟨0, by simp⟩ with
    | none => rfl
    | some s0 =>
      exfalso
      have hv := isValidSchedule_iff.mp (off.valid [Jm', Jm1'])
      have h1none : off.run [Jm', Jm1'] ⟨1, by simp⟩ = none := by
        cases h1 : off.run [Jm', Jm1'] ⟨1, by simp⟩ with
        | none => rfl
        | some s1 =>
          exfalso
          exact hconflict ⟨s0, s1, hv.1 ⟨0, by simp⟩ s0 h0, hv.1 ⟨1, by simp⟩ s1 h1,
            hv.2 ⟨0, by simp⟩ ⟨1, by simp⟩ s0 s1 (fun h ↦ by cases h) h0 h1⟩
      have hval : scheduleValue [Jm', Jm1'] (off.run [Jm', Jm1']) = Jm'.p := by
        rw [scheduleValue_eq_sum]
        rw [Finset.sum_eq_single (⟨0, by simp⟩ : Fin [Jm', Jm1'].length)]
        · rw [h0]; simp
        · intro i _ hne
          have hi1 : i = ⟨1, by simp⟩ := by
            apply Fin.ext
            have hlt : i.1 < 2 := i.2
            have hne0 : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
            change i.1 = 1
            omega
          rw [hi1, h1none]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      have hopt := off.optimal [Jm', Jm1']
      linarith
  have hoff_1 : off.run [Jm', Jm1'] ⟨1, by simp⟩ = some (chain[idx_m1]).r := by
    cases h1 : off.run [Jm', Jm1'] ⟨1, by simp⟩ with
    | none =>
      exfalso
      have hval : scheduleValue [Jm', Jm1'] (off.run [Jm', Jm1']) = 0 := by
        rw [scheduleValue_eq_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hlt : i.1 < 2 := i.2
        by_cases hi0 : i.1 = 0
        · have hi_eq : i = ⟨0, by simp⟩ := Fin.ext hi0
          rw [hi_eq, hoff_0]; simp
        · have hi_eq : i = ⟨1, by simp⟩ := Fin.ext (show i.1 = 1 by omega)
          rw [hi_eq, h1]; simp
      have hopt := off.optimal [Jm', Jm1']
      have hp1pos : 0 < Jm1'.p := by rw [hJm1'_p]; positivity
      linarith
    | some s1 =>
      have hv := (isValidSchedule_iff.mp (off.valid [Jm', Jm1'])).1 ⟨1, by simp⟩ s1 h1
      have hs1 : s1 = (chain[idx_m1]).r := by
        have hd : Jm1'.d = Jm1'.r + Jm1'.p := by
          rw [hJm1'_r, cutoffJob_p, cutoffJob_d, hget idx_m1]; simp [chainJob]
        have h1' : Jm1'.r ≤ s1 := hv.1
        have h2' : s1 + Jm1'.p ≤ Jm1'.d := hv.2
        rw [← hJm1'_r]
        linarith
      rw [hs1]
  rw [aOffStep_eq]
  dsimp only
  change AOffState.mk
    (commitPlan chain (chainTargetState chain m) (fun s ↦ s ≤ τ)).exec
    (commitPlan chain (chainTargetState chain m) (fun s ↦ s ≤ τ)).busyUntil
    (aOffPlanFromIdx off chain
      (aOffActiveIdx chain (commitPlan chain (chainTargetState chain m) (fun s ↦ s ≤ τ)).exec
        τ (max (commitPlan chain (chainTargetState chain m) (fun s ↦ s ≤ τ)).busyUntil τ))
      (max (commitPlan chain (chainTargetState chain m) (fun s ↦ s ≤ τ)).busyUntil τ)) =
    chainTargetState chain (m + 1)
  rw [hst1]
  simp only [hL, hact]
  apply AOffState.ext
  · rfl
  · rfl
  · funext i
    dsimp only
    rw [aOffPlanFromIdx_apply]
    simp only [List.map_cons, List.map_nil]
    have hne_idx : idx_m ≠ idx_m1 := fun h ↦ by
      have := congrArg Fin.val h; simp [idx_m, idx_m1] at this
    by_cases him : i = idx_m
    · subst him
      have hidx : [idx_m, idx_m1].idxOf? idx_m = some 0 := by
        rw [List.idxOf?_eq_some_iff]
        exact ⟨by simp, by simp, fun j hj _ ↦ by omega⟩
      have hne : idx_m.1 ≠ m + 1 := by simp [idx_m]
      simp only [hidx, List.length_cons, List.length_nil, Nat.zero_lt_succ, ↓reduceDIte]
      change off.run [Jm', Jm1'] ⟨0, by simp⟩ =
        if idx_m.1 = m + 1 then some (chain[idx_m]).r else none
      rw [hoff_0]
      simp [hne]
    · by_cases him1 : i = idx_m1
      · subst him1
        have hidx : [idx_m, idx_m1].idxOf? idx_m1 = some 1 := by
          rw [List.idxOf?_eq_some_iff]
          refine ⟨by simp, by simp, fun j hj h ↦ ?_⟩
          have hj0 : j = 0 := by omega
          subst hj0
          exact hne_idx h
        simp only [hidx, List.length_cons, List.length_nil, Nat.lt_add_one, ↓reduceDIte]
        change off.run [Jm', Jm1'] ⟨1, by simp⟩ =
          if idx_m1.1 = m + 1 then some (chain[idx_m1]).r else none
        rw [hoff_1]
        simp [idx_m1]
      · have hnone : [idx_m, idx_m1].idxOf? i = none := by
          rw [List.idxOf?_eq_none_iff]
          simp [him, him1]
        have hne1 : i.1 ≠ m + 1 := fun h ↦ him1 (Fin.ext h)
        simp [chainTargetState, hnone, hne1]

/-- Key exact evaluation lemma: on `chain = chainList t ht0 ht1 K hK`, for ANY
`OfflineOptimalOracle`, `algorithmAOff off` schedules ONLY the final job `K - 1` (at its release
time) and leaves every earlier job `k < K - 1` unscheduled. -/
private theorem aOffRun_chain_eq (off : OfflineOptimalOracle) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (K : ℕ) (hK : 1 ≤ K) :
    ∀ i : Fin (chainList t ht0 ht1 K hK).length,
      (i.1 + 1 < K → aOffRun off (chainList t ht0 ht1 K hK) i = none) ∧
      (i.1 + 1 = K → aOffRun off (chainList t ht0 ht1 K hK) i =
        some ((chainList t ht0 ht1 K hK)[i]).r) := by
  classical
  set chain := chainList t ht0 ht1 K hK
  have hlen : chain.length = K := chainList_length ht0 ht1 hK
  have hget : ∀ i : Fin chain.length,
      chain[i] = chainJob t ht0 ht1 K hK ⟨i.1, lt_of_lt_of_eq i.2 hlen⟩ :=
    chainList_getElem ht0 ht1 hK
  have hann_eq : announcementTimes chain =
      List.ofFn (fun k : Fin K ↦ (chainJob t ht0 ht1 K hK k).a) := by
    let target := List.ofFn (fun k : Fin K ↦ (chainJob t ht0 ht1 K hK k).a)
    have hlt1 : (announcementTimes chain).Pairwise (· < ·) := announcementTimes_pairwise_lt chain
    have hlt2 : target.Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [target, List.length_ofFn] at hi hj
      simp only [target, List.getElem_ofFn]
      exact chainJob_a_strict ht0 ht1 hK ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hmem : ∀ x, x ∈ announcementTimes chain ↔ x ∈ target := by
      intro x
      simp only [mem_announcementTimes_iff, target, List.mem_ofFn]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨⟨i.1, lt_of_lt_of_eq i.2 hlen⟩, by rw [hget i]⟩
      · rintro ⟨k, rfl⟩
        refine ⟨⟨k.1, lt_of_lt_of_eq k.2 hlen.symm⟩, ?_⟩
        rw [hget]
    have hperm : (announcementTimes chain).Perm target :=
      (List.perm_ext_iff_of_nodup (hlt1.imp fun h ↦ ne_of_lt h)
        (hlt2.imp fun h ↦ ne_of_lt h)).mpr hmem
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
      (hlt1.imp fun h ↦ le_of_lt h) (hlt2.imp fun h ↦ le_of_lt h)
  have hprefix_state : ∀ (m : ℕ) (hm : m < K),
      (List.ofFn fun j : Fin (m + 1) ↦ (chainJob t ht0 ht1 K hK ⟨j.1, by omega⟩).a).foldl
        (aOffStep off chain) ⟨fun _ ↦ none, 0, fun _ ↦ none⟩ = chainTargetState chain m := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hlist : (List.ofFn fun j : Fin 1 ↦ (chainJob t ht0 ht1 K hK ⟨j.1, by omega⟩).a) =
          [(chainJob t ht0 ht1 K hK ⟨0, hm⟩).a] := by
        simp [List.ofFn_succ]
      rw [hlist, List.foldl_cons, List.foldl_nil]
      exact aOffStep_chain_zero off ht0 ht1 hK hm
    | succ m ih =>
      intro hm
      have hm_lt : m < K := by omega
      have hsplit : (List.ofFn fun j : Fin (m + 2) ↦
            (chainJob t ht0 ht1 K hK ⟨j.1, by omega⟩).a) =
          (List.ofFn fun j : Fin (m + 1) ↦
            (chainJob t ht0 ht1 K hK ⟨j.1, by omega⟩).a) ++
          [(chainJob t ht0 ht1 K hK ⟨m + 1, hm⟩).a] := by
        apply List.ext_getElem
        · simp
        · intro n hn₁ hn₂
          simp only [List.getElem_ofFn]
          by_cases hlt : n < m + 1
          · rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hlt)]
            simp only [List.getElem_ofFn]
          · rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega)]
            have hne : n = m + 1 := by simp only [List.length_ofFn] at hn₁; omega
            simp [hne]
      rw [hsplit, List.foldl_append, ih hm_lt, List.foldl_cons, List.foldl_nil]
      exact aOffStep_chain_succ off ht0 ht1 hK hm
  have hKm1 : K - 1 < K := by omega
  have hts_eq : announcementTimes chain =
      List.ofFn fun j : Fin (K - 1 + 1) ↦ (chainJob t ht0 ht1 K hK ⟨j.1, by omega⟩).a := by
    rw [hann_eq]
    apply List.ext_getElem
    · simp; omega
    · intro n hn₁ hn₂
      simp only [List.getElem_ofFn]
  have hafter : (announcementTimes chain).foldl (aOffStep off chain)
      ⟨fun _ ↦ none, 0, fun _ ↦ none⟩ = chainTargetState chain (K - 1) := by
    rw [hts_eq]
    exact hprefix_state (K - 1) hKm1
  intro i
  have hrun_eq : aOffRun off chain i =
      (if i.1 = K - 1 then some (chain[i]).r else none) := by
    rw [aOffRun_eq]
    rw [hafter, commitPlan_exec]
    dsimp only [chainTargetState]
    by_cases hi : i.1 = K - 1 <;> simp [hi]
  rw [hrun_eq]
  constructor
  · intro hlt
    have hne : i.1 ≠ K - 1 := by omega
    simp [hne]
  · intro heq
    have hi : i.1 = K - 1 := by omega
    simp only [hi, ↓reduceIte]
    rfl

/-- Explicit counterexample family refuting Algorithm 1 (`code` `A_Off`, `main.tex:130-155`):
for every optimal offline oracle `off`, every `t ∈ (0, 1]`, and every `N ≥ 1`, there exists a
finite `t`-advance-notice job sequence `Js` such that `optValue Js ≥ N` while
`algValue (algorithmAOff off) Js ≤ 101 / 100`. -/
theorem algorithmAOff_counterexample (off : OfflineOptimalOracle) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (N : ℕ) (hN : 1 ≤ N) :
    ∃ Js : List Job, AllAdvanceNotice t Js ∧
      (N : ℝ) ≤ optValue Js ∧
      algValue (algorithmAOff off) Js ≤ 101 / 100 := by
  obtain ⟨M0, hM0⟩ := exists_nat_gt (2 / t)
  let M : ℕ := M0 + 1
  have hMpos : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le M0)
  have hMt : 2 ≤ t * (M : ℝ) := by
    have h1 : 2 / t < (M : ℝ) := by
      have : (M0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.lt_succ_self M0
      linarith
    have h2 := (div_lt_iff₀ ht0).mp h1
    linarith
  let K : ℕ := 1 + N * M
  have hK1 : 1 ≤ K := by simp only [K]; omega
  set Js : List Job := chainList t ht0 ht1 K hK1
  have hlen : Js.length = K := chainList_length ht0 ht1 hK1
  have hget : ∀ i : Fin Js.length,
      Js[i] = chainJob t ht0 ht1 K hK1 ⟨i.1, lt_of_lt_of_eq i.2 hlen⟩ :=
    chainList_getElem ht0 ht1 hK1
  have hadv : AllAdvanceNotice t Js := chainList_advanceNotice ht0 ht1 hK1
  have halg_le : algValue (algorithmAOff off) Js ≤ 101 / 100 := by
    rw [algValue_eq_scheduleValue, scheduleValue_eq_sum]
    let ilast : Fin Js.length := ⟨K - 1, by rw [hlen]; omega⟩
    have hsum : (∑ i : Fin Js.length, if ((algorithmAOff off).sched Js i).isSome
        then (Js[i]).p else 0) = (Js[ilast]).p := by
      rw [Finset.sum_eq_single ilast]
      · have hlast := (aOffRun_chain_eq off ht0 ht1 K hK1 ilast).2 (by simp [ilast]; omega)
        rw [algorithmAOff_sched, hlast]
        simp
      · intro i _ hne
        have hlt : i.1 + 1 < K := by
          have hi_lt : i.1 < K := lt_of_lt_of_eq i.2 hlen
          have hne_val : i.1 ≠ K - 1 := fun h ↦ hne (Fin.ext h)
          omega
        have hnone := (aOffRun_chain_eq off ht0 ht1 K hK1 i).1 hlt
        rw [algorithmAOff_sched, hnone]
        simp
      · intro h; exact absurd (Finset.mem_univ ilast) h
    rw [hsum]
    exact (chainList_p_bounds ht0 ht1 hK1 ilast).2
  let Sopt : Fin Js.length → Option ℝ := fun i ↦
    if i.1 % M = 0 ∧ i.1 < N * M then some (Js[i]).r else none
  have hSopt_valid : IsValidSchedule Js Sopt := by
    rw [isValidSchedule_iff]
    refine ⟨?_, ?_⟩
    · intro i s hs
      by_cases hc : i.1 % M = 0 ∧ i.1 < N * M
      · have hs' : s = (Js[i]).r := by simp [Sopt, hc] at hs; exact hs.symm
        subst hs'
        rw [hget i]
        exact ⟨le_rfl, by simp [chainJob]⟩
      · simp [Sopt, hc] at hs
    · intro i j si sj hij hsi hsj
      by_cases hci : i.1 % M = 0 ∧ i.1 < N * M
      · by_cases hcj : j.1 % M = 0 ∧ j.1 < N * M
        · have hsi' : si = (Js[i]).r := by simp [Sopt, hci] at hsi; exact hsi.symm
          have hsj' : sj = (Js[j]).r := by simp [Sopt, hcj] at hsj; exact hsj.symm
          subst hsi'; subst hsj'
          have hpi := (chainList_p_bounds ht0 ht1 hK1 i).2
          have hpj := (chainList_p_bounds ht0 ht1 hK1 j).2
          rw [hget i] at hpi ⊢
          rw [hget j] at hpj ⊢
          rcases lt_or_gt_of_ne (show i.1 ≠ j.1 from fun h ↦ hij (Fin.ext h)) with hlt | hgt
          · apply Job.disjoint_execInterval_of_le
            have hstep : i.1 + M ≤ j.1 := by
              have hiM : i.1 = M * (i.1 / M) :=
                (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hci.1)).symm
              have hjM : j.1 = M * (j.1 / M) :=
                (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hcj.1)).symm
              have hq : i.1 / M + 1 ≤ j.1 / M := by
                by_contra h
                have : j.1 / M ≤ i.1 / M := by omega
                have : j.1 ≤ i.1 := by nlinarith
                omega
              nlinarith
            have hstepR : (i.1 : ℝ) + (M : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hstep
            simp only [chainJob] at hpi ⊢
            nlinarith
          · apply (Job.disjoint_execInterval_of_le _).symm
            have hstep : j.1 + M ≤ i.1 := by
              have hiM : i.1 = M * (i.1 / M) :=
                (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hci.1)).symm
              have hjM : j.1 = M * (j.1 / M) :=
                (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hcj.1)).symm
              have hq : j.1 / M + 1 ≤ i.1 / M := by
                by_contra h
                have : i.1 / M ≤ j.1 / M := by omega
                have : i.1 ≤ j.1 := by nlinarith
                omega
              nlinarith
            have hstepR : (j.1 : ℝ) + (M : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hstep
            simp only [chainJob] at hpj ⊢
            nlinarith
        · simp [Sopt, hcj] at hsj
      · simp [Sopt, hci] at hsi
  have hSopt_val : (N : ℝ) ≤ scheduleValue Js Sopt := by
    rw [scheduleValue_eq_sum]
    let emb : Fin N ↪ Fin Js.length :=
      ⟨fun m ↦ ⟨m.1 * M, by
        rw [hlen]
        have h1 : m.1 * M < N * M := Nat.mul_lt_mul_of_pos_right m.2 (by omega)
        simp only [K]
        omega⟩,
       fun a b h ↦ Fin.ext (by
         have hv := congrArg Fin.val h
         dsimp at hv
         exact Nat.eq_of_mul_eq_mul_right (by omega) hv)⟩
    have hemb : ∀ m : Fin N, (emb m).1 = m.1 * M := fun _ ↦ rfl
    have hsub : (∑ i ∈ Finset.univ.map emb, if (Sopt i).isSome then (Js[i]).p else 0) ≤
        ∑ i : Fin Js.length, if (Sopt i).isSome then (Js[i]).p else 0 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ ?_
      split_ifs
      · exact (Js[i]).hp
      · exact le_rfl
    have hmap : (N : ℝ) ≤ ∑ i ∈ Finset.univ.map emb, if (Sopt i).isSome then (Js[i]).p else 0 := by
      rw [Finset.sum_map]
      have hge1 : (∑ _m : Fin N, (1 : ℝ)) ≤
          ∑ m : Fin N, if (Sopt (emb m)).isSome then (Js[emb m]).p else 0 := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have hcond : (emb m).1 % M = 0 ∧ (emb m).1 < N * M := by
          rw [hemb]
          exact ⟨Nat.mul_mod_left m.1 M, Nat.mul_lt_mul_of_pos_right m.2 (by omega)⟩
        simp only [Sopt, hcond, and_self, ↓reduceIte, Option.isSome_some]
        rw [hget (emb m)]
        simp only [chainJob]
        have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
        have hnonneg : 0 ≤ ((emb m).1 : ℝ) * (1 / (100 * (K : ℝ))) := by positivity
        linarith
      simpa using hge1
    exact le_trans hmap hsub
  exact ⟨Js, hadv, le_trans hSopt_val (scheduleValue_le_optValue hSopt_valid), halg_le⟩

/-- Algorithm 1 (`code` `A_Off`, `main.tex:130-155`) fails to achieve ANY positive asymptotic
competitive ratio `c > 0` for any `t ∈ (0, 1]` and any optimal offline oracle `off`. -/
theorem algorithmAOff_not_competitive (off : OfflineOptimalOracle) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) {c : ℝ} (hc : 0 < c) :
    ¬ AchievesCompetitiveRatio (algorithmAOff off) t c := by
  intro hcomp
  let ε : ℝ := c / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  rcases (achievesCompetitiveRatio_iff.mp hcomp) ε hε with ⟨M₀, hM₀⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (max (max M₀ 1) (4 / c))
  let N : ℕ := K + 1
  have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le K)
  have hN_ge_M : M₀ ≤ (N : ℝ) := by
    have h1 : M₀ ≤ max (max M₀ 1) (4 / c) := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : (K : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self K
    linarith
  have hN_gt_4c : 4 / c < (N : ℝ) := by
    have h1 : 4 / c ≤ max (max M₀ 1) (4 / c) := le_max_right _ _
    have h2 : (K : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self K
    linarith
  obtain ⟨Js, hadv, hopt_ge, halg_le⟩ := algorithmAOff_counterexample off ht0 ht1 N hN1
  have hbound := hM₀ Js hadv (le_trans hN_ge_M hopt_ge)
  have hce : c - ε = c / 2 := by simp only [ε]; ring
  rw [hce] at hbound
  have h2lt : (2 : ℝ) < (c / 2) * (N : ℝ) := by
    have := (div_lt_iff₀ hc).mp hN_gt_4c
    linarith
  have hstep : (c / 2) * (N : ℝ) ≤ (c / 2) * optValue Js :=
    mul_le_mul_of_nonneg_left hopt_ge (by linarith)
  linarith

/-- Direct refutation of Theorem 2.1 (`main.tex:123-155`) for the paper's constructed Algorithm 1
(`code` `A_Off`): for every optimal offline oracle `off` and every `t ∈ (0, 1]`,
`algorithmAOff off` is NOT `t / (2 * t + 1)`-competitive. -/
theorem theorem_2_1_algorithmAOff_refutation (off : OfflineOptimalOracle) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ¬ AchievesCompetitiveRatio (algorithmAOff off) t (t / (2 * t + 1)) :=
  algorithmAOff_not_competitive off ht0 ht1 (by positivity)

/-- Direct refutation of the charging inequality `(2 + t⁻¹) * A_Off ≥ Opt` (`main.tex:224`):
for every optimal offline oracle `off` and every `t ∈ (0, 1]`, there exists a `t`-advance-notice
job sequence `Js` violating `(2 + t⁻¹) * algValue (algorithmAOff off) Js ≥ optValue Js`. -/
theorem charging_bound_refutation (off : OfflineOptimalOracle) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ Js : List Job, AllAdvanceNotice t Js ∧
      (2 + 1 / t) * algValue (algorithmAOff off) Js < optValue Js := by
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((2 + 1 / t) * (101 / 100))
  let N : ℕ := N0 + 1
  have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le N0)
  obtain ⟨Js, hadv, hopt_ge, halg_le⟩ := algorithmAOff_counterexample off ht0 ht1 N hN1
  refine ⟨Js, hadv, ?_⟩
  have hpos : 0 < 2 + 1 / t := by positivity
  have hmul : (2 + 1 / t) * algValue (algorithmAOff off) Js ≤ (2 + 1 / t) * (101 / 100) :=
    mul_le_mul_of_nonneg_left halg_le (le_of_lt hpos)
  have hlt : (N0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self N0
  linarith

private theorem chainList_opt_ge_three {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    {M : ℕ} (hMpos : 1 ≤ M) (hMt : 2 ≤ t * (M : ℝ)) :
    (3 : ℝ) ≤ optValue (chainList t ht0 ht1 (1 + 3 * M) (by omega)) := by
  set K : ℕ := 1 + 3 * M
  have hK1 : 1 ≤ K := by omega
  set Js := chainList t ht0 ht1 K hK1
  have hlen : Js.length = K := chainList_length ht0 ht1 hK1
  have hget : ∀ u : Fin Js.length,
      Js[u] = chainJob t ht0 ht1 K hK1 ⟨u.1, lt_of_lt_of_eq u.2 hlen⟩ :=
    chainList_getElem ht0 ht1 hK1
  let S3 : Fin Js.length → Option ℝ := fun u ↦
    if u.1 = 0 ∨ u.1 = M ∨ u.1 = 2 * M then some (Js[u]).r else none
  have hS3_valid : IsValidSchedule Js S3 := by
    rw [isValidSchedule_iff]
    refine ⟨?_, ?_⟩
    · intro u s hs
      by_cases hc : u.1 = 0 ∨ u.1 = M ∨ u.1 = 2 * M
      · have hs' : s = (Js[u]).r := by simp [S3, hc] at hs; exact hs.symm
        subst hs'
        rw [hget u]
        exact ⟨le_rfl, by simp [chainJob]⟩
      · simp [S3, hc] at hs
    · intro u v su sv huv hsu hsv
      by_cases hcu : u.1 = 0 ∨ u.1 = M ∨ u.1 = 2 * M
      · by_cases hcv : v.1 = 0 ∨ v.1 = M ∨ v.1 = 2 * M
        · have hsu' : su = (Js[u]).r := by simp [S3, hcu] at hsu; exact hsu.symm
          have hsv' : sv = (Js[v]).r := by simp [S3, hcv] at hsv; exact hsv.symm
          subst hsu'; subst hsv'
          have hpu := (chainList_p_bounds ht0 ht1 hK1 u).2
          have hpv := (chainList_p_bounds ht0 ht1 hK1 v).2
          rw [hget u] at hpu ⊢
          rw [hget v] at hpv ⊢
          rcases lt_or_gt_of_ne (show u.1 ≠ v.1 from fun h ↦ huv (Fin.ext h)) with hlt | hgt
          · apply Job.disjoint_execInterval_of_le
            have hstep : u.1 + M ≤ v.1 := by omega
            have hstepR : (u.1 : ℝ) + (M : ℝ) ≤ (v.1 : ℝ) := by exact_mod_cast hstep
            simp only [chainJob] at hpu ⊢
            nlinarith
          · apply (Job.disjoint_execInterval_of_le _).symm
            have hstep : v.1 + M ≤ u.1 := by omega
            have hstepR : (v.1 : ℝ) + (M : ℝ) ≤ (u.1 : ℝ) := by exact_mod_cast hstep
            simp only [chainJob] at hpv ⊢
            nlinarith
        · simp [S3, hcv] at hsv
      · simp [S3, hcu] at hsu
  let u0 : Fin Js.length := ⟨0, by rw [hlen]; omega⟩
  let u1 : Fin Js.length := ⟨M, by rw [hlen]; omega⟩
  let u2 : Fin Js.length := ⟨2 * M, by rw [hlen]; omega⟩
  have h01 : u0 ≠ u1 := fun h ↦ by have := congrArg Fin.val h; simp [u0, u1] at this; omega
  have h02 : u0 ≠ u2 := fun h ↦ by have := congrArg Fin.val h; simp [u0, u2] at this; omega
  have h12 : u1 ≠ u2 := fun h ↦ by have := congrArg Fin.val h; simp [u1, u2] at this; omega
  have hS3_val : (3 : ℝ) ≤ scheduleValue Js S3 := by
    rw [scheduleValue_eq_sum]
    have hsub : (∑ u ∈ ({u0, u1, u2} : Finset (Fin Js.length)),
        if (S3 u).isSome then (Js[u]).p else 0) ≤
        ∑ u : Fin Js.length, if (S3 u).isSome then (Js[u]).p else 0 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ ↦ ?_
      split_ifs
      · exact (Js[u]).hp
      · exact le_rfl
    have hsum3 : (∑ u ∈ ({u0, u1, u2} : Finset (Fin Js.length)),
        if (S3 u).isSome then (Js[u]).p else 0) = (Js[u0]).p + (Js[u1]).p + (Js[u2]).p := by
      rw [Finset.sum_insert (by simp [h01, h02]),
          Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
      have hc0 : u0.1 = 0 ∨ u0.1 = M ∨ u0.1 = 2 * M := Or.inl rfl
      have hc1 : u1.1 = 0 ∨ u1.1 = M ∨ u1.1 = 2 * M := Or.inr (Or.inl rfl)
      have hc2 : u2.1 = 0 ∨ u2.1 = M ∨ u2.1 = 2 * M := Or.inr (Or.inr rfl)
      simp only [S3, hc0, hc1, hc2, ↓reduceIte, Option.isSome_some]
      ring
    linarith [(chainList_p_bounds ht0 ht1 hK1 u0).1,
      (chainList_p_bounds ht0 ht1 hK1 u1).1, (chainList_p_bounds ht0 ht1 hK1 u2).1]
  exact le_trans hS3_val (scheduleValue_le_optValue hS3_valid)

private theorem chainList_opt_has_early {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    {M : ℕ} (hMpos : 1 ≤ M) (hMt_upper : t * ((M - 1 : ℕ) : ℝ) < 2)
    {Sopt : Fin (chainList t ht0 ht1 (1 + 3 * M) (by omega)).length → Option ℝ}
    (hSopt_valid : IsValidSchedule (chainList t ht0 ht1 (1 + 3 * M) (by omega)) Sopt)
    (hval_ge3 : (3 : ℝ) ≤ scheduleValue (chainList t ht0 ht1 (1 + 3 * M) (by omega)) Sopt) :
    ∃ i : Fin (chainList t ht0 ht1 (1 + 3 * M) (by omega)).length,
      (Sopt i).isSome = true ∧ i.1 + M ≤ 3 * M := by
  classical
  let K : ℕ := 1 + 3 * M
  have hK1 : 1 ≤ K := by omega
  let Js := chainList t ht0 ht1 K hK1
  have hlen : Js.length = K := chainList_length ht0 ht1 hK1
  have hget : ∀ u : Fin Js.length,
      Js[u] = chainJob t ht0 ht1 K hK1 ⟨u.1, lt_of_lt_of_eq u.2 hlen⟩ :=
    chainList_getElem ht0 ht1 hK1
  by_contra hall
  push Not at hall
  let schedSet : Finset (Fin Js.length) := Finset.univ.filter fun u ↦ (Sopt u).isSome = true
  have hcard_le2 : schedSet.card ≤ 2 := by
    by_contra hgt2
    push Not at hgt2
    have h3 : 3 ≤ schedSet.card := hgt2
    let sorted := schedSet.sort (· ≤ ·)
    have hlen_s : sorted.length = schedSet.card := Finset.length_sort _
    have hpw_lt : sorted.Pairwise (· < ·) := by
      have hle : sorted.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
      have hnd : sorted.Nodup := Finset.sort_nodup _ _
      rw [List.Nodup] at hnd
      rw [List.pairwise_iff_getElem] at hle hnd ⊢
      intro a b ha hb hab
      exact lt_of_le_of_ne (hle a b ha hb hab) (hnd a b ha hb hab)
    let a := sorted[0]'(by omega)
    let b := sorted[1]'(by omega)
    let c := sorted[2]'(by omega)
    have hab : a.1 < b.1 :=
      (List.pairwise_iff_getElem.mp hpw_lt) 0 1 (by omega) (by omega) (by omega)
    have hbc : b.1 < c.1 :=
      (List.pairwise_iff_getElem.mp hpw_lt) 1 2 (by omega) (by omega) (by omega)
    have ha_mem : a ∈ schedSet := (Finset.mem_sort _).mp (List.getElem_mem _)
    have hb_mem : b ∈ schedSet := (Finset.mem_sort _).mp (List.getElem_mem _)
    have hc_mem : c ∈ schedSet := (Finset.mem_sort _).mp (List.getElem_mem _)
    rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp ha_mem).2 with ⟨sa, hsa⟩
    rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hb_mem).2 with ⟨sb, hsb⟩
    rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hc_mem).2 with ⟨sc, hsc⟩
    have hv := isValidSchedule_iff.mp hSopt_valid
    have hsa_eq : sa = (Js[a]).r := by
      have h1 := hv.1 a sa hsa
      rw [hget a] at h1 ⊢; simp only [chainJob] at h1 ⊢; linarith
    have hsb_eq : sb = (Js[b]).r := by
      have h1 := hv.1 b sb hsb
      rw [hget b] at h1 ⊢; simp only [chainJob] at h1 ⊢; linarith
    have hsc_eq : sc = (Js[c]).r := by
      have h1 := hv.1 c sc hsc
      rw [hget c] at h1 ⊢; simp only [chainJob] at h1 ⊢; linarith
    subst hsa_eq; subst hsb_eq; subst hsc_eq
    have hdisj_ab := hv.2 a b (Js[a]).r (Js[b]).r
      (fun h ↦ by have := congrArg Fin.val h; omega) hsa hsb
    have hdisj_bc := hv.2 b c (Js[b]).r (Js[c]).r
      (fun h ↦ by have := congrArg Fin.val h; omega) hsb hsc
    have hpa := (chainList_p_bounds ht0 ht1 hK1 a).1
    have hpb := (chainList_p_bounds ht0 ht1 hK1 b).1
    have hpc := (chainList_p_bounds ht0 ht1 hK1 c).1
    have hr_ab : (Js[a]).r + (Js[a]).p ≤ (Js[b]).r := by
      have hiff := (Job.disjoint_execInterval_iff
        (lt_of_lt_of_le zero_lt_one hpa) (lt_of_lt_of_le zero_lt_one hpb)).mp hdisj_ab
      rcases hiff with h1 | h2
      · exact h1
      · exfalso
        have hr_lt : (Js[a]).r < (Js[b]).r := by
          rw [hget a, hget b]; simp only [chainJob]
          have : (a.1 : ℝ) < (b.1 : ℝ) := Nat.cast_lt.mpr hab
          nlinarith
        linarith
    have hr_bc : (Js[b]).r + (Js[b]).p ≤ (Js[c]).r := by
      have hiff := (Job.disjoint_execInterval_iff
        (lt_of_lt_of_le zero_lt_one hpb) (lt_of_lt_of_le zero_lt_one hpc)).mp hdisj_bc
      rcases hiff with h1 | h2
      · exact h1
      · exfalso
        have hr_lt : (Js[b]).r < (Js[c]).r := by
          rw [hget b, hget c]; simp only [chainJob]
          have : (b.1 : ℝ) < (c.1 : ℝ) := Nat.cast_lt.mpr hbc
          nlinarith
        linarith
    have hspan_ge2 : (Js[a]).r + 2 ≤ (Js[c]).r := by linarith
    have ha_late : 3 * M < a.1 + M := hall a (Finset.mem_filter.mp ha_mem).2
    have hc_lt : c.1 < K := lt_of_lt_of_eq c.2 hlen
    have hdiffR : (c.1 : ℝ) - (a.1 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by
      have h1 : c.1 ≤ a.1 + (M - 1) := by omega
      have h2 : (c.1 : ℝ) ≤ (a.1 : ℝ) + ((M - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    rw [hget a, hget c] at hspan_ge2
    simp only [chainJob] at hspan_ge2
    nlinarith
  have hval_le : scheduleValue Js Sopt ≤ 2 * (101 / 100) := by
    rw [scheduleValue_eq_sum, ← Finset.sum_filter]
    have h1 : (∑ u ∈ schedSet, (Js[u]).p) ≤ ∑ _u ∈ schedSet, (101 / 100 : ℝ) :=
      Finset.sum_le_sum fun u _ ↦ (chainList_p_bounds ht0 ht1 hK1 u).2
    have h2 : (∑ _u ∈ schedSet, (101 / 100 : ℝ)) = (schedSet.card : ℝ) * (101 / 100) := by simp
    have hcardR : (schedSet.card : ℝ) ≤ 2 := by exact_mod_cast hcard_le2
    nlinarith
  linarith

/-- Direct refutation of Rule 1 of the charging partition (`main.tex:170`):
Rule 1 claims that if a job `J` in an optimal schedule does not conflict with any job executed by
`A_Off`, then `A_Off` must have scheduled `J` at some time. For every `off` and every
`t ∈ (0, 1]`, we exhibit a `t`-advance-notice sequence `Js`, a valid optimal schedule `Sopt` on
`Js`, and an index `i` scheduled by `Sopt` whose execution interval is disjoint from every job
executed by `algorithmAOff off`, yet `algorithmAOff off` leaves `i` unscheduled. -/
theorem charging_rule1_refutation (off : OfflineOptimalOracle) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ (Js : List Job) (Sopt : Fin Js.length → Option ℝ) (i : Fin Js.length) (s_opt : ℝ),
      AllAdvanceNotice t Js ∧
      IsValidSchedule Js Sopt ∧
      scheduleValue Js Sopt = optValue Js ∧
      Sopt i = some s_opt ∧
      (∀ (j : Fin Js.length) (s_alg : ℝ),
        (algorithmAOff off).sched Js j = some s_alg →
        Disjoint ((Js[i]).execInterval s_opt) ((Js[j]).execInterval s_alg)) ∧
      (algorithmAOff off).sched Js i = none := by
  classical
  have hexM : ∃ M : ℕ, 2 / t ≤ (M : ℝ) := by
    obtain ⟨M0, hM0⟩ := exists_nat_gt (2 / t)
    exact ⟨M0, le_of_lt hM0⟩
  let M : ℕ := Nat.find hexM
  have h2t_pos : 0 < 2 / t := by positivity
  have hM_spec : 2 / t ≤ (M : ℝ) := Nat.find_spec hexM
  have hMpos : 1 ≤ M := by
    by_contra h
    have hM0 : M = 0 := by omega
    rw [hM0, Nat.cast_zero] at hM_spec
    linarith
  have hMt : 2 ≤ t * (M : ℝ) := by
    have h2 := (div_le_iff₀ ht0).mp hM_spec
    linarith
  have hMt_upper : t * ((M - 1 : ℕ) : ℝ) < 2 := by
    have hlt_M : M - 1 < M := by omega
    have hnot : ¬ (2 / t ≤ ((M - 1 : ℕ) : ℝ)) := Nat.find_min hexM hlt_M
    have h2 : ((M - 1 : ℕ) : ℝ) < 2 / t := lt_of_not_ge hnot
    have h3 := (lt_div_iff₀ ht0).mp h2
    linarith
  set K : ℕ := 1 + 3 * M
  have hK1 : 1 ≤ K := by omega
  set Js := chainList t ht0 ht1 K hK1
  have hlen : Js.length = K := chainList_length ht0 ht1 hK1
  have hget : ∀ u : Fin Js.length,
      Js[u] = chainJob t ht0 ht1 K hK1 ⟨u.1, lt_of_lt_of_eq u.2 hlen⟩ :=
    chainList_getElem ht0 ht1 hK1
  have hopt_ge3 : (3 : ℝ) ≤ optValue Js := chainList_opt_ge_three ht0 ht1 hMpos hMt
  obtain ⟨Sopt, hSopt_valid, hSopt_eq⟩ := exists_optimal_schedule Js
  obtain ⟨i, hi_some, hi_early⟩ :=
    chainList_opt_has_early ht0 ht1 hMpos hMt_upper hSopt_valid (hSopt_eq.symm ▸ hopt_ge3)
  rcases Option.isSome_iff_exists.mp hi_some with ⟨s_opt, hs_opt⟩
  have hs_opt_eq : s_opt = (Js[i]).r := by
    have hv := (isValidSchedule_iff.mp hSopt_valid).1 i s_opt hs_opt
    rw [hget i] at hv ⊢
    simp only [chainJob] at hv ⊢
    linarith
  refine ⟨Js, Sopt, i, s_opt, chainList_advanceNotice ht0 ht1 hK1,
    hSopt_valid, hSopt_eq, hs_opt, ?_, ?_⟩
  · intro j s_alg hj_alg
    have hj_last : j.1 + 1 = K := by
      by_contra hne
      have hlt : j.1 + 1 < K := by
        have := lt_of_lt_of_eq j.2 hlen
        omega
      have hnone := (aOffRun_chain_eq off ht0 ht1 K hK1 j).1 hlt
      rw [algorithmAOff_sched, hnone] at hj_alg
      cases hj_alg
    have hs_alg_eq : s_alg = (Js[j]).r := by
      have hsome := (aOffRun_chain_eq off ht0 ht1 K hK1 j).2 hj_last
      rw [algorithmAOff_sched, hsome] at hj_alg
      exact (Option.some.inj hj_alg).symm
    rw [hs_opt_eq, hs_alg_eq]
    apply Job.disjoint_execInterval_of_le
    have hstep : i.1 + M ≤ j.1 := by omega
    have hstepR : (i.1 : ℝ) + (M : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hstep
    have hpi := (chainList_p_bounds ht0 ht1 hK1 i).2
    rw [hget i] at hpi ⊢
    rw [hget j]
    simp only [chainJob] at hpi ⊢
    nlinarith
  · have hi_lt : i.1 + 1 < K := by omega
    rw [algorithmAOff_sched]
    exact (aOffRun_chain_eq off ht0 ht1 K hK1 i).1 hi_lt

/-- Unconditional non-degenerate joint-hypothesis witness for `OfflineOptimalOracle` and
`algorithmAOff`: there exist an optimal offline oracle `off` and a 2-job `1`-advance-notice
sequence `Js` with strictly positive `optValue Js` on which `algorithmAOff off` produces a valid
non-empty schedule. -/
theorem nonvacuity_algorithmAOff :
    ∃ (off : OfflineOptimalOracle) (Js : List Job),
      Js.length = 2 ∧ AllAdvanceNotice 1 Js ∧ 0 < optValue Js ∧
      0 < algValue (algorithmAOff off) Js := by
  rcases offlineOptimalOracle_nonempty with ⟨off⟩
  set Js : List Job := chainList 1 zero_lt_one le_rfl 2 (by omega)
  have hlen : Js.length = 2 := chainList_length zero_lt_one le_rfl (by omega)
  have hadv : AllAdvanceNotice 1 Js := chainList_advanceNotice zero_lt_one le_rfl (by omega)
  have halg_pos : 0 < algValue (algorithmAOff off) Js := by
    let i1 : Fin Js.length := ⟨1, by omega⟩
    have hlast := (aOffRun_chain_eq off zero_lt_one le_rfl 2 (by omega) i1).2 rfl
    rw [algValue_eq_scheduleValue, scheduleValue_eq_sum]
    have hterm : (0 : ℝ) < if ((algorithmAOff off).sched Js i1).isSome then (Js[i1]).p else 0 := by
      rw [algorithmAOff_sched, hlast]
      simp only [Option.isSome_some, ↓reduceIte]
      have hp1 := (chainList_p_bounds zero_lt_one le_rfl (K := 2) (by omega) i1).1
      linarith
    have hle : (if ((algorithmAOff off).sched Js i1).isSome then (Js[i1]).p else (0 : ℝ)) ≤
        ∑ i : Fin Js.length, if ((algorithmAOff off).sched Js i).isSome then (Js[i]).p else 0 := by
      refine Finset.single_le_sum
        (f := fun i : Fin Js.length ↦
          if ((algorithmAOff off).sched Js i).isSome then (Js[i]).p else (0 : ℝ))
        (fun i _ ↦ ?_) (Finset.mem_univ i1)
      split_ifs
      · exact (Js[i]).hp
      · exact le_rfl
    linarith
  exact ⟨off, Js, hlen, hadv,
    lt_of_lt_of_le halg_pos (algValue_le_optValue (algorithmAOff off) Js), halg_pos⟩

end Papers.arxiv_2511_16023
