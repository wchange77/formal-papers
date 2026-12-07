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

public import Papers.arxiv_2511_16023.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proportional-Weight Lower Bound (Theorem 2.2 and Corollary 2.3)

Formalization of Section 2.2 (*"The limitations of advance-notice"*) of Nadim A. Mottu,
*"Real Time Proportional Throughput Maximization: How much advance notice should you give your
scheduler?"* (`arXiv:2511.16023`).

## Main results

- `Papers.arxiv_2511_16023.theorem_2_2_instance`: for every `t ≥ 0`, every deterministic
  non-preemptive online algorithm `alg`, every `ε > 0`, and every threshold `M`, there exists a
  finite `t`-advance-notice job sequence `Js` with `optValue Js ≥ M` and
  `algValue alg Js ≤ (t / (2 * t + 1) + ε) * optValue Js`.
- `Papers.arxiv_2511_16023.theorem_2_2`: Theorem 2.2 (`main.tex:290-292`) — no deterministic
  online non-preemptive algorithm achieves asymptotic competitive ratio strictly greater than
  `t / (2 * t + 1)` on `t`-advance-notice proportional-weight instances.
- `Papers.arxiv_2511_16023.corollary_2_3`: Corollary 2.3 (`main.tex:318-320`) — regardless of
  `t ≥ 0`, no deterministic online non-preemptive algorithm achieves competitive ratio `1 / 2` or
  better.

## References

- Nadim A. Mottu, *Real Time Proportional Throughput Maximization: How much advance notice should
  you give your scheduler?*, `arXiv:2511.16023`.
-/

public section

namespace Papers.arxiv_2511_16023

/-- Helper: a single-job instance `[J]` has `optValue [J] ≥ J.p` whenever `J.r + J.p ≤ J.d`. -/
private theorem single_job_optValue_ge (J : Job) (hfeas : J.r + J.p ≤ J.d) :
    J.p ≤ optValue [J] := by
  let S : Fin [J].length → Option ℝ := fun _ ↦ some J.r
  have hvalid : IsValidSchedule [J] S := by
    rw [isValidSchedule_iff]
    refine ⟨?_, ?_⟩
    · intro i s hs
      have hi : i = ⟨0, by simp⟩ := Fin.eq_zero i
      subst hi
      have hsr : s = J.r := Option.some.inj hs.symm
      subst hsr
      exact ⟨le_rfl, hfeas⟩
    · intro i j _ _ hij
      exact absurd (by rw [Fin.eq_zero i, Fin.eq_zero j]) hij
  have hval : scheduleValue [J] S = J.p := by
    rw [scheduleValue_eq_sum]
    simp [S]
  simpa [hval] using scheduleValue_le_optValue hvalid

/-- Base case `t = 0` of Theorem 2.2: for any `ε > 0` and `M`, an adversary forces
`algValue alg Js ≤ ε * optValue Js` with `optValue Js ≥ M`. -/
private theorem theorem_2_2_instance_zero (alg : OnlineAlgorithm) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ Js : List Job, AllAdvanceNotice 0 Js ∧ M ≤ optValue Js ∧
      algValue alg Js ≤ (0 / (2 * 0 + 1) + ε) * optValue Js := by
  let B : ℝ := max 1 M
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
  have hBM : M ≤ B := le_max_right 1 M
  let J₁ : Job := ⟨0, 0, B, B, le_rfl, le_rfl, le_of_lt hBpos, le_of_lt hBpos⟩
  have hJ₁_adv : HasAdvanceNotice 0 J₁ := by
    rw [hasAdvanceNotice_iff]
    simp [J₁]
  cases h0 : alg.sched [J₁] ⟨0, by simp⟩ with
  | none =>
    refine ⟨[J₁], ?_, ?_, ?_⟩
    · rw [allAdvanceNotice_iff]
      intro J hJ
      simp only [List.mem_singleton] at hJ
      subst hJ
      exact hJ₁_adv
    · have hopt : B ≤ optValue [J₁] := single_job_optValue_ge J₁ (by simp [J₁])
      exact le_trans hBM hopt
    · have halg : algValue alg [J₁] = 0 := by
        rw [algValue_eq_scheduleValue, scheduleValue_eq_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi : i = ⟨0, by simp⟩ := Fin.eq_zero i
        rw [hi, h0]
        simp
      rw [halg]
      have hopt0 : 0 ≤ optValue [J₁] := optValue_nonneg [J₁]
      nlinarith
  | some s₁ =>
    have hval1 := (isValidSchedule_iff.mp (alg.valid [J₁])).1 ⟨0, by simp⟩ s₁ h0
    have hs₁ : s₁ = 0 := by
      simp [J₁] at hval1
      linarith
    subst hs₁
    let K : ℝ := max (B / ε) B
    have hKgeB : B ≤ K := le_max_right _ _
    have hKpos : 0 < K := lt_of_lt_of_le hBpos hKgeB
    have hBeK : B ≤ ε * K := by
      have h1 : B / ε ≤ K := le_max_left _ _
      have h2 := (div_le_iff₀ hε).mp h1
      linarith
    let J₂ : Job :=
      ⟨B / 2, B / 2, K, B / 2 + K, by linarith, by linarith, le_of_lt hKpos, by linarith⟩
    have hJ₂_adv : HasAdvanceNotice 0 J₂ := by
      rw [hasAdvanceNotice_iff]
      simp [J₂]
    let Js : List Job := [J₁, J₂]
    let i0 : Fin Js.length := ⟨0, by simp [Js]⟩
    let i1 : Fin Js.length := ⟨1, by simp [Js]⟩
    have hca : alg.sched Js i0 = some 0 := by
      have hc := alg.causal [J₁] [J₂] 0
        (by
          intro J hJ
          simp only [List.mem_singleton] at hJ
          subst hJ
          simp only [J₂]
          linarith)
        ⟨0, by simp⟩ 0 le_rfl
      exact hc.mp h0
    have h1none : alg.sched Js i1 = none := by
      cases h1 : alg.sched Js i1 with
      | none => rfl
      | some s₂ =>
        exfalso
        have hvalid := isValidSchedule_iff.mp (alg.valid Js)
        have hf2 := hvalid.1 i1 s₂ h1
        have hs₂ : s₂ = B / 2 := by
          simp [Js, i1, J₂] at hf2
          linarith
        subst hs₂
        have hdisj := hvalid.2 i0 i1 0 (B / 2)
          (fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this) hca h1
        have hmem1 : B / 2 ∈ (Js[i0]).execInterval 0 := by
          rw [Job.mem_execInterval_iff]
          simp only [Js, i0, Fin.getElem_fin, List.getElem_cons_zero, J₁]
          constructor <;> linarith
        have hmem2 : B / 2 ∈ (Js[i1]).execInterval (B / 2) := by
          rw [Job.mem_execInterval_iff]
          simp only [Js, i1, Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero, J₂]
          constructor <;> linarith
        exact Set.disjoint_left.mp hdisj hmem1 hmem2
    have halg : algValue alg Js = B := by
      rw [algValue_eq_scheduleValue, scheduleValue_eq_sum]
      rw [Finset.sum_eq_single i0]
      · rw [hca]
        simp [Js, i0, J₁]
      · intro i _ hne
        have hi1 : i = i1 := by
          apply Fin.ext
          have hlt : i.1 < 2 := i.2
          have hne0 : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
          change i.1 = 1
          omega
        rw [hi1, h1none]
        simp
      · intro h
        exact absurd (Finset.mem_univ i0) h
    have hopt_ge : K ≤ optValue Js := by
      let Sopt : Fin Js.length → Option ℝ := fun i ↦ if i.1 = 1 then some (B / 2) else none
      have hSvalid : IsValidSchedule Js Sopt := by
        rw [isValidSchedule_iff]
        refine ⟨?_, ?_⟩
        · intro i s hs
          by_cases hi1 : i.1 = 1
          · have hs' : s = B / 2 := by
              simp [Sopt, hi1] at hs
              exact hs.symm
            subst hs'
            have hJi : Js[i] = J₂ := by
              have hi_eq : i = i1 := Fin.ext hi1
              subst hi_eq
              rfl
            rw [hJi]
            simp only [J₂]
            exact ⟨le_rfl, le_rfl⟩
          · simp [Sopt, hi1] at hs
        · intro i j _ _ hij hi hj
          by_cases hi1 : i.1 = 1
          · by_cases hj1 : j.1 = 1
            · exact absurd (Fin.ext (by omega)) hij
            · simp [Sopt, hj1] at hj
          · simp [Sopt, hi1] at hi
      have hSval : scheduleValue Js Sopt = K := by
        rw [scheduleValue_eq_sum]
        rw [Finset.sum_eq_single i1]
        · simp [Sopt, Js, i1, J₂]
        · intro i _ hne
          have hi1 : i.1 ≠ 1 := fun h ↦ hne (Fin.ext h)
          simp [Sopt, hi1]
        · intro h
          exact absurd (Finset.mem_univ i1) h
      simpa [hSval] using scheduleValue_le_optValue hSvalid
    refine ⟨Js, ?_, le_trans hBM (le_trans hKgeB hopt_ge), ?_⟩
    · rw [allAdvanceNotice_iff]
      intro J hJ
      simp only [Js, List.mem_cons, List.not_mem_nil, or_false] at hJ
      rcases hJ with rfl | rfl
      · exact hJ₁_adv
      · exact hJ₂_adv
    · rw [halg]
      have : (0 / (2 * 0 + 1) + ε) * optValue Js = ε * optValue Js := by ring
      rw [this]
      exact le_trans hBeK (mul_le_mul_of_nonneg_left hopt_ge (le_of_lt hε))

private theorem list_getElem_two_add {α : Type*} (a b : α) {k : ℕ} (f : Fin k → α)
    (i : Fin ([a] ++ b :: List.ofFn f).length) (j : Fin k) (hij : i.1 = j.1 + 2) :
    ([a] ++ b :: List.ofFn f)[i] = f j := by
  have hlt : j.1 < (List.ofFn f).length := by
    rw [List.length_ofFn]
    exact j.2
  have hlt2 : j.1 + 2 < (a :: b :: List.ofFn f).length := by
    simp [List.length_ofFn]
  change (a :: b :: List.ofFn f)[i.1] = f j
  have h1 : (a :: b :: List.ofFn f)[i.1] = (a :: b :: List.ofFn f)[j.1 + 2]'hlt2 := by
    congr 1
  rw [h1]
  change (List.ofFn f)[j.1]'hlt = f j
  rw [List.getElem_ofFn]

private theorem sum_fin_eq_list_map_sum {α : Type*} (l : List α) (f : α → ℝ) :
    (∑ i : Fin l.length, f l[i]) = (l.map f).sum := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro n hn₁ hn₂
    simp

private noncomputable def posJob1 (t B : ℝ) (ht : 0 < t) (hB : 0 < B) : Job :=
  ⟨0, B * t, B, B * (t + 3 + 1 / t), le_rfl, by positivity, le_of_lt hB, by positivity⟩

private noncomputable def posJob2 (s₁ B δ p₂ : ℝ) (hs₁ : 0 ≤ s₁) (hB : 0 < B)
    (hδpos : 0 < δ) (hδle4 : δ ≤ 1 / 4) (hp₂ : 0 < p₂) : Job :=
  let r₂ := s₁ + B * (1 - δ)
  ⟨s₁ + B * δ, r₂, p₂, r₂ + p₂, by nlinarith, by nlinarith, le_of_lt hp₂, by nlinarith⟩

private noncomputable def posShortJob (s₁ B δ L : ℝ) (hs₁ : 0 ≤ s₁) (hB : 0 < B)
    (hδpos : 0 < δ) (hL : 0 < L) {k : ℕ} (j : Fin k) : Job :=
  let rj := s₁ + B * (2 * δ) + (j.1 : ℝ) * L
  ⟨s₁ + B * δ, rj, L, rj + L, by nlinarith, by positivity, le_of_lt hL, by positivity⟩

/-- Offline optimal schedule lower bound on the positive-`t` Theorem 2.2 adversary instance. -/
private theorem pos_optValue_ge {t B s₁ δ : ℝ} {k : ℕ}
    (ht : 0 < t) (hBpos : 0 < B) (hs₁_ge : B * t ≤ s₁)
    (hδpos : 0 < δ) (hδle4 : δ ≤ 1 / 4) (hkpos_nat : 0 < k) :
    let hs₁_nonneg : 0 ≤ s₁ := le_trans (by positivity) hs₁_ge
    let L : ℝ := B * (1 - 3 * δ) / (k : ℝ)
    let hLpos : 0 < L := by
      have : 0 < 1 - 3 * δ := by linarith
      have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos_nat
      positivity
    let p₂ : ℝ := B * (1 - 2 * δ) / t
    let hp₂pos : 0 < p₂ := by
      have : 0 < 1 - 2 * δ := by linarith
      positivity
    let J₁ : Job := posJob1 t B ht hBpos
    let J₂ : Job := posJob2 s₁ B δ p₂ hs₁_nonneg hBpos hδpos hδle4 hp₂pos
    let shortJob : Fin k → Job := posShortJob s₁ B δ L hs₁_nonneg hBpos hδpos hLpos
    let Js : List Job := [J₁] ++ J₂ :: List.ofFn shortJob
    B * ((2 * t + 1) / t - δ * ((3 * t + 2) / t)) ≤ optValue Js := by
  intro hs₁_nonneg L hLpos p₂ hp₂pos J₁ J₂ shortJob Js
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos_nat
  let r₂ : ℝ := s₁ + B * (1 - δ)
  have hlen_Js : Js.length = 2 + k := by
    simp [Js]
    omega
  have hget0 : ∀ (i : Fin Js.length), i.1 = 0 → Js[i] = J₁ := by
    intro i hi
    change Js[i.1] = J₁
    simp [Js, hi]
  have hget1 : ∀ (i : Fin Js.length), i.1 = 1 → Js[i] = J₂ := by
    intro i hi
    change Js[i.1] = J₂
    simp [Js, hi]
  have hget2 : ∀ (i : Fin Js.length) (j : Fin k), i.1 = j.1 + 2 → Js[i] = shortJob j := by
    intro i j hij
    exact list_getElem_two_add J₁ J₂ shortJob i j hij
  let s1opt : ℝ := if B * (t + 1) ≤ s₁ then B * t else r₂ + p₂
  let Sopt : Fin Js.length → Option ℝ := fun i ↦
    if i.1 = 0 then some s1opt else some (Js[i]).r
  have hs1opt_feas : J₁.r ≤ s1opt ∧ s1opt + J₁.p ≤ J₁.d := by
    by_cases hcase : B * (t + 1) ≤ s₁
    · simp only [s1opt, hcase, ↓reduceIte, J₁, posJob1]
      have h1t : 0 < 1 / t := by positivity
      exact ⟨le_rfl, by nlinarith⟩
    · simp only [s1opt, hcase, ↓reduceIte, J₁, posJob1, r₂, p₂]
      push Not at hcase
      have hp2le : B * (1 - 2 * δ) / t ≤ B / t := by
        have : B * (1 - 2 * δ) ≤ B := by nlinarith
        exact div_le_div_of_nonneg_right this (le_of_lt ht)
      have hbt : B * (1 / t) = B / t := by ring
      constructor
      · nlinarith
      · nlinarith
  have hshort_le_r2 : ∀ (u : Fin Js.length), 2 ≤ u.1 → (Js[u]).r + (Js[u]).p ≤ r₂ := by
    intro u hu
    have hult : u.1 - 2 < k := by have := u.2; omega
    rw [hget2 u ⟨u.1 - 2, hult⟩ (by simp; omega)]
    simp only [shortJob, posShortJob, r₂]
    have hule : ((u.1 - 2 : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast (show (u.1 - 2) + 1 ≤ k by omega)
    have hmul : (((u.1 - 2 : ℕ) : ℝ) + 1) * L ≤ B * (1 - 3 * δ) := by
      have h1 := mul_le_mul_of_nonneg_right hule (le_of_lt hLpos)
      have hkL : (k : ℝ) * L = B * (1 - 3 * δ) := by simp only [L]; field_simp
      linarith
    nlinarith
  have hnonzero_bounds : ∀ (u : Fin Js.length), u.1 ≠ 0 →
      s₁ ≤ (Js[u]).r ∧ (Js[u]).r + (Js[u]).p ≤ r₂ + p₂ := by
    intro u hu0
    by_cases hu1 : u.1 = 1
    · rw [hget1 u hu1]
      simp only [J₂, posJob2, r₂]
      exact ⟨by nlinarith, le_rfl⟩
    · have hu2 : 2 ≤ u.1 := by omega
      have hle := hshort_le_r2 u hu2
      have hult : u.1 - 2 < k := by have := u.2; omega
      rw [hget2 u ⟨u.1 - 2, hult⟩ (by simp; omega)] at hle ⊢
      simp only [shortJob, posShortJob] at hle ⊢
      have h0le : 0 ≤ ((u.1 - 2 : ℕ) : ℝ) * L := by positivity
      exact ⟨by nlinarith, by linarith⟩
  have hdisj_zero : ∀ (u : Fin Js.length), u.1 ≠ 0 →
      Disjoint (J₁.execInterval s1opt) ((Js[u]).execInterval (Js[u]).r) := by
    intro u hu0
    have hb := hnonzero_bounds u hu0
    by_cases hcase : B * (t + 1) ≤ s₁
    · simp only [s1opt, hcase, ↓reduceIte]
      exact Job.disjoint_execInterval_of_le (by simp only [J₁, posJob1]; linarith)
    · simp only [s1opt, hcase, ↓reduceIte]
      exact (Job.disjoint_execInterval_of_le hb.2).symm
  have hSopt_valid : IsValidSchedule Js Sopt := by
    rw [isValidSchedule_iff]
    refine ⟨?_, ?_⟩
    · intro i s hs
      by_cases hi0 : i.1 = 0
      · have hs' : s = s1opt := by simp [Sopt, hi0] at hs; exact hs.symm
        subst hs'
        rw [hget0 i hi0]
        exact hs1opt_feas
      · have hs' : s = (Js[i]).r := by simp [Sopt, hi0] at hs; exact hs.symm
        subst hs'
        by_cases hi1 : i.1 = 1
        · rw [hget1 i hi1]
          exact ⟨le_rfl, by simp [J₂, posJob2]⟩
        · have hi2 : 2 ≤ i.1 := by omega
          have hilt : i.1 - 2 < k := by have := i.2; omega
          rw [hget2 i ⟨i.1 - 2, hilt⟩ (by simp; omega)]
          exact ⟨le_rfl, by simp [shortJob, posShortJob]⟩
    · intro i j si sj hij hsi hsj
      by_cases hi0 : i.1 = 0
      · have hj0 : j.1 ≠ 0 := fun h ↦ hij (Fin.ext (by omega))
        have hsi' : si = s1opt := by simp [Sopt, hi0] at hsi; exact hsi.symm
        have hsj' : sj = (Js[j]).r := by simp [Sopt, hj0] at hsj; exact hsj.symm
        subst hsi'; subst hsj'
        rw [hget0 i hi0]
        exact hdisj_zero j hj0
      · by_cases hj0 : j.1 = 0
        · have hsi' : si = (Js[i]).r := by simp [Sopt, hi0] at hsi; exact hsi.symm
          have hsj' : sj = s1opt := by simp [Sopt, hj0] at hsj; exact hsj.symm
          subst hsi'; subst hsj'
          rw [hget0 j hj0]
          exact (hdisj_zero i hi0).symm
        · have hsi' : si = (Js[i]).r := by simp [Sopt, hi0] at hsi; exact hsi.symm
          have hsj' : sj = (Js[j]).r := by simp [Sopt, hj0] at hsj; exact hsj.symm
          subst hsi'; subst hsj'
          by_cases hi1 : i.1 = 1
          · have hj2 : 2 ≤ j.1 := by omega
            rw [hget1 i hi1]
            exact (Job.disjoint_execInterval_of_le (hshort_le_r2 j hj2)).symm
          · by_cases hj1 : j.1 = 1
            · have hi2 : 2 ≤ i.1 := by omega
              rw [hget1 j hj1]
              exact Job.disjoint_execInterval_of_le (hshort_le_r2 i hi2)
            · have hi2 : 2 ≤ i.1 := by omega
              have hj2 : 2 ≤ j.1 := by omega
              have hilt : i.1 - 2 < k := by have := i.2; omega
              have hjlt : j.1 - 2 < k := by have := j.2; omega
              rw [hget2 i ⟨i.1 - 2, hilt⟩ (by simp; omega),
                  hget2 j ⟨j.1 - 2, hjlt⟩ (by simp; omega)]
              rcases lt_or_gt_of_ne (show i.1 ≠ j.1 from fun h ↦ hij (Fin.ext h)) with hlt | hgt
              · apply Job.disjoint_execInterval_of_le
                simp only [shortJob, posShortJob]
                have hle : ((i.1 - 2 : ℕ) : ℝ) + 1 ≤ ((j.1 - 2 : ℕ) : ℝ) := by
                  exact_mod_cast (show (i.1 - 2) + 1 ≤ j.1 - 2 by omega)
                nlinarith
              · apply (Job.disjoint_execInterval_of_le _).symm
                simp only [shortJob, posShortJob]
                have hle : ((j.1 - 2 : ℕ) : ℝ) + 1 ≤ ((i.1 - 2 : ℕ) : ℝ) := by
                  exact_mod_cast (show (j.1 - 2) + 1 ≤ i.1 - 2 by omega)
                nlinarith
  have hSopt_val : scheduleValue Js Sopt = B * ((2 * t + 1) / t - δ * ((3 * t + 2) / t)) := by
    rw [scheduleValue_eq_sum]
    have hall : ∀ i : Fin Js.length, (Sopt i).isSome = true := by
      intro i
      by_cases hi0 : i.1 = 0 <;> simp [Sopt, hi0]
    have hsum_all : (∑ i : Fin Js.length, if (Sopt i).isSome then (Js[i]).p else 0) =
        (Js.map Job.p).sum := by
      have h1 : (∑ i : Fin Js.length, if (Sopt i).isSome then (Js[i]).p else 0) =
          ∑ i : Fin Js.length, (Js[i]).p := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [hall i]
      rw [h1]
      exact sum_fin_eq_list_map_sum Js Job.p
    rw [hsum_all]
    have hshorts : ((List.ofFn shortJob).map Job.p).sum = (k : ℝ) * L := by
      rw [List.map_ofFn, List.sum_ofFn]
      simp [shortJob, posShortJob]
    have hmap : (Js.map Job.p).sum = B + p₂ + (k : ℝ) * L := by
      simp only [Js, List.cons_append, List.nil_append, List.map_cons, List.sum_cons,
        hshorts, J₁, posJob1, J₂, posJob2]
      ring
    rw [hmap]
    simp only [p₂, L]
    field_simp
    ring
  simpa [hSopt_val] using scheduleValue_le_optValue hSopt_valid

/-- Positive `t > 0` case of Theorem 2.2 (`main.tex:290-310`), scaled by `B = max 1 M` so
`optValue Js ≥ M` while `algValue alg Js ≤ (t / (2 * t + 1) + ε) * optValue Js`. -/
private theorem theorem_2_2_instance_pos {t : ℝ} (ht : 0 < t) (alg : OnlineAlgorithm)
    {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ Js : List Job, AllAdvanceNotice t Js ∧ M ≤ optValue Js ∧
      algValue alg Js ≤ (t / (2 * t + 1) + ε) * optValue Js := by
  let B : ℝ := max 1 M
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
  have hBM : M ≤ B := le_max_right 1 M
  set J₁ : Job := posJob1 t B ht hBpos
  have hJ₁_adv : HasAdvanceNotice t J₁ := by
    rw [hasAdvanceNotice_iff]
    simp only [J₁, posJob1]
    linarith
  cases h0 : alg.sched [J₁] ⟨0, by simp⟩ with
  | none =>
    refine ⟨[J₁], ?_, ?_, ?_⟩
    · rw [allAdvanceNotice_iff]
      intro J hJ
      simp only [List.mem_singleton] at hJ
      subst hJ
      exact hJ₁_adv
    · have hopt : B ≤ optValue [J₁] := single_job_optValue_ge J₁ (by
        simp only [J₁, posJob1]
        have h1t : 0 < 1 / t := by positivity
        nlinarith)
      exact le_trans hBM hopt
    · have halg : algValue alg [J₁] = 0 := by
        rw [algValue_eq_scheduleValue, scheduleValue_eq_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi : i = ⟨0, by simp⟩ := Fin.eq_zero i
        rw [hi, h0]
        simp
      rw [halg]
      have hopt0 : 0 ≤ optValue [J₁] := optValue_nonneg [J₁]
      have hc0 : 0 ≤ t / (2 * t + 1) + ε := by positivity
      exact mul_nonneg hc0 hopt0
  | some s₁ =>
    have hs₁_ge : B * t ≤ s₁ := by
      have hval1 := (isValidSchedule_iff.mp (alg.valid [J₁])).1 ⟨0, by simp⟩ s₁ h0
      simpa [J₁, posJob1] using hval1.1
    have hs₁_nonneg : 0 ≤ s₁ := le_trans (by positivity) hs₁_ge
    let δ : ℝ := min (1 / 4) (ε * (2 * t + 1) / ((1 + ε) * (3 * t + 2)))
    have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδle4 : δ ≤ 1 / 4 := min_le_left _ _
    have hδbound : δ * (1 + ε) * (3 * t + 2) ≤ ε * (2 * t + 1) := by
      have hle : δ ≤ ε * (2 * t + 1) / ((1 + ε) * (3 * t + 2)) := min_le_right _ _
      have hden : 0 < (1 + ε) * (3 * t + 2) := by positivity
      have hmul := (le_div_iff₀ hden).mp hle
      linarith
    obtain ⟨k, hkpos_nat, hk_ineq⟩ : ∃ k : ℕ, 0 < k ∧ t * (1 - 3 * δ) ≤ δ * (k : ℝ) := by
      obtain ⟨k0, hk0⟩ := exists_nat_gt (t * (1 - 3 * δ) / δ)
      refine ⟨k0 + 1, Nat.succ_pos k0, ?_⟩
      have h1 : t * (1 - 3 * δ) / δ < ((k0 + 1 : ℕ) : ℝ) := by
        have : (k0 : ℝ) < ((k0 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k0
        linarith
      have h2 := le_of_lt ((div_lt_iff₀ hδpos).mp h1)
      linarith
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos_nat
    let L : ℝ := B * (1 - 3 * δ) / (k : ℝ)
    have hLpos : 0 < L := by
      have h13 : 0 < 1 - 3 * δ := by linarith
      positivity
    let p₂ : ℝ := B * (1 - 2 * δ) / t
    have hp₂pos : 0 < p₂ := by
      have h12 : 0 < 1 - 2 * δ := by linarith
      positivity
    let r₂ : ℝ := s₁ + B * (1 - δ)
    set J₂ : Job := posJob2 s₁ B δ p₂ hs₁_nonneg hBpos hδpos hδle4 hp₂pos
    set shortJob : Fin k → Job := posShortJob s₁ B δ L hs₁_nonneg hBpos hδpos hLpos
    let shorts : List Job := List.ofFn shortJob
    let rest : List Job := J₂ :: shorts
    let Js : List Job := [J₁] ++ rest
    have hlen_Js : Js.length = 2 + k := by
      simp [Js, rest, shorts]
      omega
    let i0 : Fin Js.length := ⟨0, by simp [Js]⟩
    have hget0 : ∀ (i : Fin Js.length), i.1 = 0 → Js[i] = J₁ := by
      intro i hi
      change Js[i.1] = J₁
      simp [Js, hi]
    have hget1 : ∀ (i : Fin Js.length), i.1 = 1 → Js[i] = J₂ := by
      intro i hi
      change Js[i.1] = J₂
      simp [Js, rest, hi]
    have hget2 : ∀ (i : Fin Js.length) (j : Fin k), i.1 = j.1 + 2 → Js[i] = shortJob j := by
      intro i j hij
      exact list_getElem_two_add J₁ J₂ shortJob i j hij
    have hrest_after : ∀ J ∈ rest, s₁ < J.a := by
      intro J hJ
      simp only [rest, List.mem_cons] at hJ
      rcases hJ with rfl | hJ
      · simp only [J₂, posJob2]
        nlinarith
      · simp only [shorts, List.mem_ofFn] at hJ
        rcases hJ with ⟨j, rfl⟩
        simp only [shortJob, posShortJob]
        nlinarith
    have hadv : AllAdvanceNotice t Js := by
      rw [allAdvanceNotice_iff]
      intro J hJ
      simp only [Js, rest, List.cons_append, List.nil_append, List.mem_cons] at hJ
      rcases hJ with rfl | rfl | hJ
      · exact hJ₁_adv
      · rw [hasAdvanceNotice_iff]
        simp only [J₂, posJob2, p₂]
        have hmul : t * (B * (1 - 2 * δ) / t) = B * (1 - 2 * δ) := by
          field_simp
        rw [hmul]
        linarith
      · simp only [shorts, List.mem_ofFn] at hJ
        rcases hJ with ⟨j, rfl⟩
        rw [hasAdvanceNotice_iff]
        simp only [shortJob, posShortJob]
        have hj0 : 0 ≤ (j.1 : ℝ) * L := by positivity
        have htL : t * L ≤ B * δ := by
          simp only [L]
          rw [show t * (B * (1 - 3 * δ) / (k : ℝ)) = B * (t * (1 - 3 * δ) / (k : ℝ)) by ring]
          have hdiv : t * (1 - 3 * δ) / (k : ℝ) ≤ δ := (div_le_iff₀ hkpos).mpr hk_ineq
          exact mul_le_mul_of_nonneg_left hdiv (le_of_lt hBpos)
        linarith
    have hca : alg.sched Js i0 = some s₁ := by
      have hc := alg.causal [J₁] rest s₁ hrest_after ⟨0, by simp⟩ s₁ le_rfl
      exact hc.mp h0
    have hother_none : ∀ i : Fin Js.length, i.1 ≠ 0 → alg.sched Js i = none := by
      intro i hi0
      cases hs : alg.sched Js i with
      | none => rfl
      | some si =>
        exfalso
        have hvalid := isValidSchedule_iff.mp (alg.valid Js)
        have hfi := hvalid.1 i si hs
        have hdisj := hvalid.2 i0 i s₁ si
          (by intro heq; exact hi0 (congrArg Fin.val heq.symm)) hca hs
        rw [hget0 i0 rfl] at hdisj
        by_cases hi1 : i.1 = 1
        · rw [hget1 i hi1] at hfi hdisj
          have hsi : si = r₂ := by
            simp only [J₂, posJob2, r₂] at hfi ⊢
            linarith
          subst hsi
          have hmem1 : r₂ ∈ J₁.execInterval s₁ := by
            rw [Job.mem_execInterval_iff]
            simp only [J₁, posJob1, r₂]
            constructor <;> nlinarith
          have hmem2 : r₂ ∈ J₂.execInterval r₂ := by
            rw [Job.mem_execInterval_iff]
            exact ⟨le_rfl, by simp only [J₂, posJob2]; linarith⟩
          exact Set.disjoint_left.mp hdisj hmem1 hmem2
        · have hi2 : 2 ≤ i.1 := by omega
          have hilt : i.1 - 2 < k := by have := i.2; omega
          let j : Fin k := ⟨i.1 - 2, hilt⟩
          rw [hget2 i j (by simp [j]; omega)] at hfi hdisj
          have hsi : si = (shortJob j).r := by
            simp only [shortJob, posShortJob, j] at hfi ⊢
            linarith
          rw [hsi] at hdisj
          have hjlt : (j.1 : ℝ) < (k : ℝ) := Nat.cast_lt.mpr j.2
          have hjL_lt : (j.1 : ℝ) * L < B * (1 - 3 * δ) := by
            have hmul : (j.1 : ℝ) * L < (k : ℝ) * L :=
              mul_lt_mul_of_pos_right hjlt hLpos
            have hkL : (k : ℝ) * L = B * (1 - 3 * δ) := by
              simp only [L]
              field_simp
            linarith
          have hmem1 : (shortJob j).r ∈ J₁.execInterval s₁ := by
            rw [Job.mem_execInterval_iff]
            simp only [J₁, posJob1, shortJob, posShortJob]
            constructor
            · have : 0 ≤ (j.1 : ℝ) * L := by positivity
              nlinarith
            · nlinarith
          have hmem2 : (shortJob j).r ∈ (shortJob j).execInterval (shortJob j).r := by
            rw [Job.mem_execInterval_iff]
            exact ⟨le_rfl, by simp only [shortJob, posShortJob]; linarith⟩
          exact Set.disjoint_left.mp hdisj hmem1 hmem2
    have halg : algValue alg Js = B := by
      rw [algValue_eq_scheduleValue, scheduleValue_eq_sum]
      rw [Finset.sum_eq_single i0]
      · rw [hca, hget0 i0 rfl]
        simp [J₁, posJob1]
      · intro i _ hne
        have hi0 : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
        rw [hother_none i hi0]
        simp
      · intro h
        exact absurd (Finset.mem_univ i0) h
    have hopt_ge : B * ((2 * t + 1) / t - δ * ((3 * t + 2) / t)) ≤ optValue Js :=
      pos_optValue_ge ht hBpos hs₁_ge hδpos hδle4 hkpos_nat
    have hfactor_ge_one : 1 ≤ (2 * t + 1) / t - δ * ((3 * t + 2) / t) := by
      have hnum : t ≤ (2 * t + 1) - δ * (3 * t + 2) := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt ht)
      have h1 : t / t = 1 := div_self (ne_of_gt ht)
      linarith [show ((2 * t + 1) - δ * (3 * t + 2)) / t =
        (2 * t + 1) / t - δ * ((3 * t + 2) / t) by ring]
    have hopt_ge_M : M ≤ optValue Js := by
      have h1 : B ≤ B * ((2 * t + 1) / t - δ * ((3 * t + 2) / t)) := by nlinarith
      exact le_trans hBM (le_trans h1 hopt_ge)
    have hratio : B ≤ (t / (2 * t + 1) + ε) * optValue Js := by
      have hcpos : 0 ≤ t / (2 * t + 1) + ε := by positivity
      have hstep : 1 ≤ (t / (2 * t + 1) + ε) * ((2 * t + 1) / t - δ * ((3 * t + 2) / t)) := by
        have ht_lt : t / (2 * t + 1) < 1 := by
          rw [div_lt_one (by positivity)]
          linarith
        have hcoeff_lt : t / (2 * t + 1) + ε ≤ 1 + ε := by linarith
        have hδterm : (t / (2 * t + 1) + ε) * (δ * ((3 * t + 2) / t)) ≤
            ε * ((2 * t + 1) / t) := by
          have h1 : (t / (2 * t + 1) + ε) * (δ * (3 * t + 2)) ≤ ε * (2 * t + 1) := by
            have h2 : (t / (2 * t + 1) + ε) * (δ * (3 * t + 2)) ≤
                (1 + ε) * (δ * (3 * t + 2)) :=
              mul_le_mul_of_nonneg_right hcoeff_lt (by positivity)
            linarith
          have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt ht)
          linarith [show (t / (2 * t + 1) + ε) * (δ * (3 * t + 2)) / t =
              (t / (2 * t + 1) + ε) * (δ * ((3 * t + 2) / t)) by ring,
            show ε * (2 * t + 1) / t = ε * ((2 * t + 1) / t) by ring]
        have hexpand : (t / (2 * t + 1) + ε) * ((2 * t + 1) / t - δ * ((3 * t + 2) / t)) =
            1 + ε * ((2 * t + 1) / t) - (t / (2 * t + 1) + ε) * (δ * ((3 * t + 2) / t)) := by
          field_simp
        linarith
      have hmul : B ≤ (t / (2 * t + 1) + ε) *
          (B * ((2 * t + 1) / t - δ * ((3 * t + 2) / t))) := by
        have := mul_le_mul_of_nonneg_left hstep (le_of_lt hBpos)
        linarith
      exact le_trans hmul (mul_le_mul_of_nonneg_left hopt_ge hcpos)
    exact ⟨Js, hadv, hopt_ge_M, by rw [halg]; exact hratio⟩

/-- Finite-instance adversarial lower bound underlying Theorem 2.2 (`main.tex:290-310`): for any
`t ≥ 0`, any deterministic non-preemptive online algorithm `alg`, any `ε > 0`, and any `M`, there
exists a `t`-advance-notice job sequence with `optValue Js ≥ M` and
`algValue alg Js ≤ (t / (2 * t + 1) + ε) * optValue Js`. -/
theorem theorem_2_2_instance {t : ℝ} (ht : 0 ≤ t) (alg : OnlineAlgorithm)
    {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ Js : List Job, AllAdvanceNotice t Js ∧ M ≤ optValue Js ∧
      algValue alg Js ≤ (t / (2 * t + 1) + ε) * optValue Js := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · exact theorem_2_2_instance_zero alg hε M
  · exact theorem_2_2_instance_pos hpos alg hε M

/-- Theorem 2.2 (`main.tex:290-292`): for any `t ≥ 0`, no deterministic non-preemptive online
algorithm achieves worst-case asymptotic competitive ratio strictly greater than `t / (2 * t + 1)`
on `t`-advance-notice proportional-weight job sequences. -/
theorem theorem_2_2 {t : ℝ} (ht : 0 ≤ t) (alg : OnlineAlgorithm) {c : ℝ}
    (hc : t / (2 * t + 1) < c) : ¬ AchievesCompetitiveRatio alg t c := by
  intro hcomp
  let ε : ℝ := (c - t / (2 * t + 1)) / 3
  have hε : 0 < ε := by simp only [ε]; linarith
  rcases (achievesCompetitiveRatio_iff.mp hcomp) ε hε with ⟨M, hM⟩
  obtain ⟨Js, hadv, hoptM, halgle⟩ := theorem_2_2_instance ht alg hε (max M 1)
  have hopt_pos : 0 < optValue Js :=
    lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right M 1)) hoptM
  have halgge : (c - ε) * optValue Js ≤ algValue alg Js :=
    hM Js hadv (le_trans (le_max_left M 1) hoptM)
  have hlt : t / (2 * t + 1) + ε < c - ε := by simp only [ε]; linarith
  nlinarith

/-- Corollary 2.3 (`main.tex:318-320`): regardless of how much advance notice `t ≥ 0` is
guaranteed, no deterministic non-preemptive online algorithm achieves asymptotic competitive ratio
`1 / 2` or better for proportional-weight throughput maximization. -/
theorem corollary_2_3 {t : ℝ} (ht : 0 ≤ t) (alg : OnlineAlgorithm) {c : ℝ}
    (hc : (1 : ℝ) / 2 ≤ c) : ¬ AchievesCompetitiveRatio alg t c := by
  apply theorem_2_2 ht alg
  have hlt : t / (2 * t + 1) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  exact lt_of_lt_of_le hlt hc

end Papers.arxiv_2511_16023
