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
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Beyond Proportionality: C-Benevolent and Unweighted Impossibility (Theorems 3.1 and 3.2)

Formalization of Section 3 (*"Beyond Proportionality"*) of Nadim A. Mottu, *"Real Time
Proportional Throughput Maximization: How much advance notice should you give your scheduler?"*
(`arXiv:2511.16023`).

## Main results

- `Papers.arxiv_2511_16023.linear_isCBenevolent`: positive linear weight functions `x ↦ b * x`
  (`b > 0`) are `C`-benevolent (`main.tex:352`).
- `Papers.arxiv_2511_16023.expSubOne_isCBenevolent`: `x ↦ Real.exp x - 1` is `C`-benevolent.
- `Papers.arxiv_2511_16023.rpow_isCBenevolent`: power functions `x ↦ x ^ α` (`1 < α`) are
  `C`-benevolent (`main.tex:362`).
- `Papers.arxiv_2511_16023.theorem_3_1`: Theorem 3.1 (`main.tex:356-358`, uniform asymptotic
  form) — for every `t ∈ (0, 1)`, there exists a single `C`-benevolent function `f` such that no
  deterministic non-preemptive online algorithm achieves any positive asymptotic competitive ratio
  on `f`-related `t`-advance-notice instances.
- `Papers.arxiv_2511_16023.theorem_3_1_power`: Theorem 3.1 (`main.tex:360-370`, paper's power
  construction) — for every `t ∈ (0, 1)` and `N > 1`, there exists a `C`-benevolent power function
  `f` such that for every online algorithm `alg`, there exists an `f`-related `t`-advance-notice
  instance with `weightedOptValue Js > 0`, `weightedAlgValue alg Js ≤ 1`, and
  `weightedAlgValue alg Js * N ≤ weightedOptValue Js`.
- `Papers.arxiv_2511_16023.theorem_3_2_instance` and `Papers.arxiv_2511_16023.theorem_3_2`:
  Theorem 3.2 (`main.tex:381-391`) — for every `t ≥ 0`, no deterministic non-preemptive online
  algorithm achieves any positive asymptotic competitive ratio on unweighted `t`-advance-notice
  instances.

## References

- Nadim A. Mottu, *Real Time Proportional Throughput Maximization: How much advance notice should
  you give your scheduler?*, `arXiv:2511.16023`.
- Gerhard J. Woeginger, *On-line scheduling of jobs with fixed start and end times*, Theoretical
  Computer Science 130 (1994), 5–16.
-/

public section

namespace Papers.arxiv_2511_16023

/-- Positive linear functions `x ↦ b * x` (`b > 0`) are `C`-benevolent (`main.tex:352`). -/
theorem linear_isCBenevolent {b : ℝ} (hb : 0 < b) : IsCBenevolent (fun x ↦ b * x) := by
  rw [isCBenevolent_iff]
  refine ⟨⟨by ring, fun p hp ↦ mul_pos hb hp⟩, ?_, ?_⟩
  · intro ε p₁ p₂ _ _ _
    linarith
  · intro p₁ p₂ _ hlt
    exact mul_lt_mul_of_pos_left hlt hb

/-- The exponential weight function `x ↦ Real.exp x - 1` is `C`-benevolent. -/
theorem expSubOne_isCBenevolent : IsCBenevolent (fun x ↦ Real.exp x - 1) := by
  rw [isCBenevolent_iff]
  refine ⟨⟨by simp, fun p hp ↦ by linarith [Real.one_lt_exp_iff.mpr hp]⟩, ?_, ?_⟩
  · intro ε p₁ p₂ hε _ h12
    have h1 : Real.exp (p₁ - ε) ≤ Real.exp p₂ :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : 0 ≤ Real.exp ε - 1 := by
      linarith [Real.one_lt_exp_iff.mpr hε]
    have hmul : Real.exp (p₁ - ε) * (Real.exp ε - 1) ≤ Real.exp p₂ * (Real.exp ε - 1) :=
      mul_le_mul_of_nonneg_right h1 h2
    have he1 : Real.exp (p₁ - ε) * Real.exp ε = Real.exp p₁ := by
      rw [← Real.exp_add]
      congr 1
      ring
    have he2 : Real.exp p₂ * Real.exp ε = Real.exp (p₂ + ε) := by
      rw [← Real.exp_add]
    linarith
  · intro p₁ p₂ _ hlt
    linarith [Real.exp_lt_exp.mpr hlt]

/-- Power functions `x ↦ x ^ α` with `1 < α` are `C`-benevolent (`main.tex:362`). -/
theorem rpow_isCBenevolent {α : ℝ} (hα : 1 < α) : IsCBenevolent (fun x ↦ x ^ α) := by
  have hαpos : 0 < α := by linarith
  rw [isCBenevolent_iff]
  refine ⟨⟨Real.zero_rpow (ne_of_gt hαpos), fun p hp ↦ Real.rpow_pos_of_pos hp α⟩, ?_, ?_⟩
  · intro ε p₁ p₂ hε hε1 h12
    have hconv : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x ^ α) := convexOn_rpow (le_of_lt hα)
    let denom : ℝ := p₂ - p₁ + 2 * ε
    have hdenom : 0 < denom := by simp only [denom]; linarith
    let a : ℝ := (p₂ - p₁ + ε) / denom
    let b : ℝ := ε / denom
    have ha : 0 ≤ a := div_nonneg (by linarith) (le_of_lt hdenom)
    have hb : 0 ≤ b := div_nonneg (le_of_lt hε) (le_of_lt hdenom)
    have hab : a + b = 1 := by
      simp only [a, b, denom]
      field_simp
      ring
    have hba : b + a = 1 := by linarith
    have hx_mem : p₁ - ε ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
    have hy_mem : p₂ + ε ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
    have hp1_eq : a * (p₁ - ε) + b * (p₂ + ε) = p₁ := by
      simp only [a, b, denom]
      field_simp
      ring
    have hp2_eq : b * (p₁ - ε) + a * (p₂ + ε) = p₂ := by
      simp only [a, b, denom]
      field_simp
      ring
    have hc1 := hconv.2 hx_mem hy_mem ha hb hab
    have hc2 := hconv.2 hx_mem hy_mem hb ha hba
    simp only [smul_eq_mul] at hc1 hc2
    rw [hp1_eq] at hc1
    rw [hp2_eq] at hc2
    have hsum1 : a * (p₁ - ε) ^ α + b * (p₁ - ε) ^ α = (p₁ - ε) ^ α := by
      rw [← add_mul, hab, one_mul]
    have hsum2 : b * (p₂ + ε) ^ α + a * (p₂ + ε) ^ α = (p₂ + ε) ^ α := by
      rw [← add_mul, hba, one_mul]
    linarith
  · intro p₁ p₂ hp₁ hlt
    exact Real.rpow_lt_rpow (le_of_lt hp₁) hlt hαpos

/-- Helper: a single feasible weighted job `[J]` has `weightedOptValue [J] ≥ J.w`. -/
private theorem single_weighted_optValue_ge (J : WeightedJob) (hfeas : J.r + J.p ≤ J.d) :
    J.w ≤ weightedOptValue [J] := by
  let S : Fin [J].length → Option ℝ := fun _ ↦ some J.r
  have hvalid : IsValidWeightedSchedule [J] S := by
    rw [isValidWeightedSchedule_iff]
    refine ⟨?_, ?_⟩
    · intro i s hs
      have hi : i = ⟨0, by simp⟩ := Fin.eq_zero i
      subst hi
      have hsr : s = J.r := Option.some.inj hs.symm
      subst hsr
      exact ⟨le_rfl, hfeas⟩
    · intro i j _ _ hij
      exact absurd (by rw [Fin.eq_zero i, Fin.eq_zero j]) hij
  have hval : weightedScheduleValue [J] S = J.w := by
    rw [weightedScheduleValue_eq_sum]
    simp [S]
  simpa [hval] using weightedScheduleValue_le_weightedOptValue hvalid

private def twoJob1 (t L : ℝ) (ht0 : 0 < t) (hL : 0 < L)
    (f : ℝ → ℝ) (hf : ∀ x ≥ 0, 0 ≤ f x) : WeightedJob :=
  ⟨⟨0, t * L, L, t * L + L, le_rfl, by positivity, le_of_lt hL, by positivity⟩,
    f L, hf L (le_of_lt hL)⟩

private def twoJob2 (t L δ p₂ : ℝ) (ht0 : 0 < t) (hL : 0 < L)
    (hδpos : 0 < δ) (hδlt : δ < 1 / 2) (hp₂ : 0 < p₂)
    (f : ℝ → ℝ) (hf : ∀ x ≥ 0, 0 ≤ f x) : WeightedJob :=
  let a₂ := t * L + δ * L
  let r₂ := t * L + (1 - δ) * L
  ⟨⟨a₂, r₂, p₂, r₂ + p₂, by positivity, by nlinarith, le_of_lt hp₂, by nlinarith⟩,
    f p₂, hf p₂ (le_of_lt hp₂)⟩

/-- Two-job weighted adversary core for `C`-benevolent functions (`main.tex:364-370`):
given `t ∈ (0, 1)`, `f` nonnegative on `[0, ∞)`, `L > 0`, and `β ∈ (1, 1/t)`, any online
algorithm either skips `J₁` (scoring `0` vs `Opt ≥ f L`) or schedules `J₁` (scoring `f L` vs
`Opt ≥ f (β * L)`). -/
private theorem two_job_f_related_adversary {t L β : ℝ} (ht0 : 0 < t) (_ht1 : t < 1)
    (hL : 0 < L) (hβ1 : 1 < β) (hβt : t * β < 1)
    {f : ℝ → ℝ} (hf : ∀ x ≥ 0, 0 ≤ f x) (alg : WeightedOnlineAlgorithm) :
    (∃ Js : List WeightedJob, AllWeightedAdvanceNotice t Js ∧ IsFRelated f Js ∧
        f L ≤ weightedOptValue Js ∧ weightedAlgValue alg Js = 0) ∨
    (∃ Js : List WeightedJob, AllWeightedAdvanceNotice t Js ∧ IsFRelated f Js ∧
        f (β * L) ≤ weightedOptValue Js ∧ weightedAlgValue alg Js = f L) := by
  let δ : ℝ := (1 - t * β) / 2
  have hδpos : 0 < δ := by simp only [δ]; linarith
  have hδlt : δ < 1 / 2 := by
    have htb : 0 < t * β := mul_pos ht0 (by linarith)
    simp only [δ]
    linarith
  set J₁ : WeightedJob := twoJob1 t L ht0 hL f hf
  have hJ₁_adv : HasAdvanceNotice t J₁.toJob := by
    rw [hasAdvanceNotice_iff]
    simp only [J₁, twoJob1]
    linarith
  cases h0 : alg.sched [J₁] ⟨0, by simp⟩ with
  | none =>
    left
    refine ⟨[J₁], ?_, ?_, ?_, ?_⟩
    · rw [allWeightedAdvanceNotice_iff]
      intro J hJ
      simp only [List.mem_singleton] at hJ
      subst hJ
      exact hJ₁_adv
    · rw [isFRelated_iff]
      intro J hJ
      simp only [List.mem_singleton] at hJ
      subst hJ
      rfl
    · exact single_weighted_optValue_ge J₁ (by simp [J₁, twoJob1])
    · rw [weightedAlgValue_eq_weightedScheduleValue, weightedScheduleValue_eq_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : i = ⟨0, by simp⟩ := Fin.eq_zero i
      rw [hi, h0]
      simp
  | some s₁ =>
    right
    have hs₁ : s₁ = t * L := by
      have hval1 := (isValidWeightedSchedule_iff.mp (alg.valid [J₁])).1 ⟨0, by simp⟩ s₁ h0
      have h1 : t * L ≤ s₁ := by simpa [J₁, twoJob1] using hval1.1
      have h2 : s₁ + L ≤ t * L + L := by simpa [J₁, twoJob1] using hval1.2
      linarith
    subst hs₁
    let r₂ : ℝ := t * L + (1 - δ) * L
    let p₂ : ℝ := β * L
    have hp₂pos : 0 < p₂ := mul_pos (by linarith) hL
    set J₂ : WeightedJob := twoJob2 t L δ p₂ ht0 hL hδpos hδlt hp₂pos f hf
    have hJ₂_adv : HasAdvanceNotice t J₂.toJob := by
      rw [hasAdvanceNotice_iff]
      simp only [J₂, twoJob2, p₂, δ]
      linarith
    let Js : List WeightedJob := [J₁, J₂]
    let i0 : Fin Js.length := ⟨0, by simp [Js]⟩
    let i1 : Fin Js.length := ⟨1, by simp [Js]⟩
    have hca : alg.sched Js i0 = some (t * L) := by
      have hc := alg.causal [J₁] [J₂] (t * L)
        (by
          intro J hJ
          simp only [List.mem_singleton] at hJ
          subst hJ
          simp only [J₂, twoJob2]
          nlinarith)
        ⟨0, by simp⟩ (t * L) le_rfl
      exact hc.mp h0
    have hJ0 : Js[i0] = J₁ := rfl
    have hJ1 : Js[i1] = J₂ := rfl
    have h1none : alg.sched Js i1 = none := by
      cases h1 : alg.sched Js i1 with
      | none => rfl
      | some s₂ =>
        exfalso
        have hvalid := isValidWeightedSchedule_iff.mp (alg.valid Js)
        have hf2 := hvalid.1 i1 s₂ h1
        rw [hJ1] at hf2
        have hs₂ : s₂ = r₂ := by
          simp only [J₂, twoJob2, r₂] at hf2 ⊢
          linarith
        subst hs₂
        have hdisj := hvalid.2 i0 i1 (t * L) r₂
          (fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this) hca h1
        rw [hJ0, hJ1] at hdisj
        have hmem1 : r₂ ∈ J₁.toJob.execInterval (t * L) := by
          rw [Job.mem_execInterval_iff]
          simp only [J₁, twoJob1, r₂]
          constructor <;> nlinarith
        have hmem2 : r₂ ∈ J₂.toJob.execInterval r₂ := by
          rw [Job.mem_execInterval_iff]
          simp only [J₂, twoJob2]
          exact ⟨le_rfl, by linarith⟩
        exact Set.disjoint_left.mp hdisj hmem1 hmem2
    have halg : weightedAlgValue alg Js = f L := by
      rw [weightedAlgValue_eq_weightedScheduleValue, weightedScheduleValue_eq_sum]
      rw [Finset.sum_eq_single i0]
      · rw [hca, hJ0]
        simp [J₁, twoJob1]
      · intro i _ hne
        have hlen : Js.length = 2 := rfl
        have hi1 : i = i1 := by
          apply Fin.ext
          have hlt : i.1 < 2 := lt_of_lt_of_eq i.2 hlen
          have hne0 : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
          change i.1 = 1
          omega
        rw [hi1, h1none]
        simp
      · intro h
        exact absurd (Finset.mem_univ i0) h
    have hopt_ge : f p₂ ≤ weightedOptValue Js := by
      let Sopt : Fin Js.length → Option ℝ := fun i ↦ if i.1 = 1 then some r₂ else none
      have hSvalid : IsValidWeightedSchedule Js Sopt := by
        rw [isValidWeightedSchedule_iff]
        refine ⟨?_, ?_⟩
        · intro i s hs
          by_cases hi1 : i.1 = 1
          · have hs' : s = r₂ := by simp [Sopt, hi1] at hs; exact hs.symm
            subst hs'
            have hi_eq : i = i1 := Fin.ext hi1
            subst hi_eq
            rw [hJ1]
            exact ⟨le_rfl, by simp [J₂, twoJob2, r₂]⟩
          · simp [Sopt, hi1] at hs
        · intro i j _ _ hij hi hj
          by_cases hi1 : i.1 = 1
          · by_cases hj1 : j.1 = 1
            · exact absurd (Fin.ext (by omega)) hij
            · simp [Sopt, hj1] at hj
          · simp [Sopt, hi1] at hi
      have hSval : weightedScheduleValue Js Sopt = f p₂ := by
        rw [weightedScheduleValue_eq_sum]
        rw [Finset.sum_eq_single i1]
        · rw [hJ1]
          simp [Sopt, i1, Js, J₂, twoJob2]
        · intro i _ hne
          have hi1 : i.1 ≠ 1 := fun h ↦ hne (Fin.ext h)
          simp [Sopt, hi1]
        · intro h
          exact absurd (Finset.mem_univ i1) h
      simpa [hSval] using weightedScheduleValue_le_weightedOptValue hSvalid
    refine ⟨Js, ?_, ?_, hopt_ge, halg⟩
    · rw [allWeightedAdvanceNotice_iff]
      intro J hJ
      simp only [Js, List.mem_cons, List.not_mem_nil, or_false] at hJ
      rcases hJ with rfl | rfl
      · exact hJ₁_adv
      · exact hJ₂_adv
    · rw [isFRelated_iff]
      intro J hJ
      simp only [Js, List.mem_cons, List.not_mem_nil, or_false] at hJ
      rcases hJ with rfl | rfl <;> rfl

/-- Theorem 3.1 (`main.tex:356-358`, uniform asymptotic form): for every `t ∈ (0, 1)`, there
exists a single `C`-benevolent function `f` (namely `f(x) = exp x - 1`) such that no deterministic
non-preemptive online algorithm achieves any positive asymptotic competitive ratio `c > 0` on
`f`-related `t`-advance-notice instances. -/
theorem theorem_3_1 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ f : ℝ → ℝ, IsCBenevolent f ∧
      ∀ (alg : WeightedOnlineAlgorithm) {c : ℝ}, 0 < c →
        ¬ AchievesWeightedCompetitiveRatio alg f t c := by
  let f : ℝ → ℝ := fun x ↦ Real.exp x - 1
  have hf_cb : IsCBenevolent f := expSubOne_isCBenevolent
  refine ⟨f, hf_cb, fun alg c hc hcomp ↦ ?_⟩
  let ε : ℝ := c / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  rcases (achievesWeightedCompetitiveRatio_iff.mp hcomp) ε hε with ⟨M, hM⟩
  let β : ℝ := (1 + 1 / t) / 2
  have h1t : 1 < 1 / t := (one_lt_div ht0).mpr ht1
  have hβ1 : 1 < β := by simp only [β]; linarith
  have hβt : t * β < 1 := by
    have heq : t * β = (t + 1) / 2 := by
      simp only [β]
      field_simp
    linarith
  let M' : ℝ := max M 1
  have hM'pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let L : ℝ := max 1 (max (Real.log (M' + 1)) (Real.log (2 / c + 2) / (β - 1)))
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hL_M : M' ≤ f L := by
    have hlog : Real.log (M' + 1) ≤ L :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hexp : M' + 1 ≤ Real.exp L := by
      have := Real.exp_le_exp.mpr hlog
      rwa [Real.exp_log (by linarith)] at this
    simp only [f]
    linarith
  have hfL_lt_fβL : f L ≤ f (β * L) := by
    simp only [f]
    linarith [Real.exp_le_exp.mpr (show L ≤ β * L by nlinarith)]
  have hratio_strict : f L < (c - ε) * f (β * L) := by
    have hβm1 : 0 < β - 1 := by linarith
    have hlog2 : Real.log (2 / c + 2) / (β - 1) ≤ L :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have hmul : Real.log (2 / c + 2) ≤ (β - 1) * L := by
      have := (div_le_iff₀ hβm1).mp hlog2
      linarith
    have hexp2 : 2 / c + 2 ≤ Real.exp ((β - 1) * L) := by
      have := Real.exp_le_exp.mpr hmul
      rwa [Real.exp_log (by positivity)] at this
    have hexpL_gt1 : 1 < Real.exp L := Real.one_lt_exp_iff.mpr hLpos
    have hprod : Real.exp (β * L) = Real.exp ((β - 1) * L) * Real.exp L := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hbig : (2 / c + 1) * Real.exp L < Real.exp (β * L) - 1 := by
      rw [hprod]
      nlinarith
    have hc_eq : c - ε = c / 2 := by simp only [ε]; ring
    rw [hc_eq]
    simp only [f]
    have h1 : Real.exp L < (c / 2) * ((2 / c + 1) * Real.exp L) := by
      have hsimp : (c / 2) * ((2 / c + 1) * Real.exp L) = (1 + c / 2) * Real.exp L := by
        field_simp
      rw [hsimp]
      nlinarith
    have h2 : (c / 2) * ((2 / c + 1) * Real.exp L) < (c / 2) * (Real.exp (β * L) - 1) :=
      mul_lt_mul_of_pos_left hbig (by linarith)
    linarith
  rcases two_job_f_related_adversary ht0 ht1 hLpos hβ1 hβt
      (fun x hx ↦ hf_cb.nonneg hx) alg with
      ⟨Js, hadv, hfrel, hopt, halg⟩ | ⟨Js, hadv, hfrel, hopt, halg⟩
  · have hoptM : M ≤ weightedOptValue Js := le_trans (le_max_left M 1) (le_trans hL_M hopt)
    have hopt_pos : 0 < weightedOptValue Js := lt_of_lt_of_le hM'pos (le_trans hL_M hopt)
    have hbound := hM Js hadv hfrel hoptM
    rw [halg] at hbound
    have hce : 0 < c - ε := by simp only [ε]; linarith
    nlinarith
  · have hoptM : M ≤ weightedOptValue Js :=
      le_trans (le_max_left M 1) (le_trans hL_M (le_trans hfL_lt_fβL hopt))
    have hbound := hM Js hadv hfrel hoptM
    rw [halg] at hbound
    have hce : 0 < c - ε := by simp only [ε]; linarith
    have hstep : f L < (c - ε) * weightedOptValue Js :=
      lt_of_lt_of_le hratio_strict (mul_le_mul_of_nonneg_left hopt (le_of_lt hce))
    linarith

/-- Theorem 3.1 (`main.tex:360-370`, paper's power-function construction): for every `t ∈ (0, 1)`
and every `N > 1`, there exists a `C`-benevolent power function `f(x) = x ^ α` (`1 < α`) such that
for every online algorithm `alg`, there exists an `f`-related `t`-advance-notice instance with
`weightedOptValue Js > 0`, `weightedAlgValue alg Js ≤ 1`, and
`weightedAlgValue alg Js * N ≤ weightedOptValue Js`. -/
theorem theorem_3_1_power {t N : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hN : 1 < N) :
    ∃ f : ℝ → ℝ, IsCBenevolent f ∧
      ∀ alg : WeightedOnlineAlgorithm,
        ∃ Js : List WeightedJob, AllWeightedAdvanceNotice t Js ∧ IsFRelated f Js ∧
          0 < weightedOptValue Js ∧ weightedAlgValue alg Js ≤ 1 ∧
          weightedAlgValue alg Js * N ≤ weightedOptValue Js := by
  have h1t : 1 < 1 / t := (one_lt_div ht0).mpr ht1
  let β : ℝ := min ((1 + 1 / t) / 2) ((1 + N) / 2)
  have hβ1 : 1 < β := lt_min (by linarith) (by linarith)
  have hβ_lt_invt : β < 1 / t := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hβt : t * β < 1 := by
    have := (lt_div_iff₀ ht0).mp hβ_lt_invt
    linarith
  have hβ_lt_N : β < N := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hlogβ_pos : 0 < Real.log β := Real.log_pos hβ1
  have hlogβ_lt : Real.log β < Real.log N := Real.log_lt_log (by linarith) hβ_lt_N
  let α : ℝ := Real.log N / Real.log β
  have hα : 1 < α := (one_lt_div hlogβ_pos).mpr hlogβ_lt
  let f : ℝ → ℝ := fun x ↦ x ^ α
  have hf_cb : IsCBenevolent f := rpow_isCBenevolent hα
  have hf1 : f 1 = 1 := Real.one_rpow α
  have hfβ : f β = N := by
    simp only [f]
    rw [Real.rpow_def_of_pos (by linarith : 0 < β)]
    have hmul : Real.log β * α = Real.log N := by
      simp only [α]
      field_simp
    rw [hmul, Real.exp_log (by linarith)]
  refine ⟨f, hf_cb, fun alg ↦ ?_⟩
  rcases two_job_f_related_adversary ht0 ht1 zero_lt_one hβ1 hβt
      (fun x hx ↦ hf_cb.nonneg hx) alg with
      ⟨Js, hadv, hfrel, hopt, halg⟩ | ⟨Js, hadv, hfrel, hopt, halg⟩
  · rw [hf1] at hopt
    refine ⟨Js, hadv, hfrel, by linarith, by linarith, by rw [halg]; linarith⟩
  · rw [mul_one, hfβ] at hopt
    rw [hf1] at halg
    refine ⟨Js, hadv, hfrel, by linarith, by linarith, by rw [halg]; linarith⟩

/-- Helper: build the `j`-th probe job `J(j)` on `[j*(t+2) + t, j*(t+2) + t + 1)` for
Theorem 3.2. -/
private def unweightedProbeJob (t : ℝ) (ht : 0 ≤ t) (j : ℕ) : WeightedJob :=
  let a := (j : ℝ) * (t + 2)
  let r := a + t
  ⟨⟨a, r, 1, r + 1, by positivity, by positivity, zero_le_one, by positivity⟩, 1, zero_le_one⟩

/-- Helper: build the `i`-th tiny unweighted job strictly inside `(r0, r0 + 1)` for
Theorem 3.2 (`main.tex:389`). -/
private noncomputable def unweightedTinyJob (t r0 : ℝ) (ht : 0 ≤ t) (hr0 : 0 ≤ r0)
    (N : ℕ) (i : Fin N) : WeightedJob :=
  let δ : ℝ := 1 / ((N : ℝ) + 1)
  let ai : ℝ := r0 + ((i.1 : ℝ) + 1 / 2) * δ
  let pi : ℝ := δ / (2 * (t + 1))
  let ri : ℝ := ai + t * pi
  ⟨⟨ai, ri, pi, ri + pi, by positivity, by positivity, by positivity, by positivity⟩,
    1, zero_le_one⟩

/-- Helper: scheduling all `m` disjoint unweighted probe jobs gives `weightedOptValue ≥ m`. -/
private theorem unweighted_probes_opt_ge {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    (m : ℝ) ≤ weightedOptValue (List.ofFn fun j : Fin m ↦ unweightedProbeJob t ht j.1) := by
  let Js := List.ofFn fun j : Fin m ↦ unweightedProbeJob t ht j.1
  let Sopt : Fin Js.length → Option ℝ := fun i ↦ some (Js[i]).r
  have hvalid : IsValidWeightedSchedule Js Sopt := by
    rw [isValidWeightedSchedule_iff]
    refine ⟨?_, ?_⟩
    · intro i s hs
      have hs' : s = (Js[i]).r := Option.some.inj hs.symm
      subst hs'
      have hJi : Js[i] = unweightedProbeJob t ht i.1 := by
        change (List.ofFn _)[i.1] = _
        rw [List.getElem_ofFn]
      rw [hJi]
      exact ⟨le_rfl, by simp [unweightedProbeJob]⟩
    · intro i j si sj hij hsi hsj
      have hsi' : si = (Js[i]).r := Option.some.inj hsi.symm
      have hsj' : sj = (Js[j]).r := Option.some.inj hsj.symm
      subst hsi'; subst hsj'
      have hJi : Js[i] = unweightedProbeJob t ht i.1 := by
        change (List.ofFn _)[i.1] = _
        rw [List.getElem_ofFn]
      have hJj : Js[j] = unweightedProbeJob t ht j.1 := by
        change (List.ofFn _)[j.1] = _
        rw [List.getElem_ofFn]
      rw [hJi, hJj]
      rcases lt_or_gt_of_ne (show i.1 ≠ j.1 from fun h ↦ hij (Fin.ext h)) with hlt | hgt
      · apply Job.disjoint_execInterval_of_le
        simp only [unweightedProbeJob]
        have hle : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
        nlinarith
      · apply (Job.disjoint_execInterval_of_le _).symm
        simp only [unweightedProbeJob]
        have hle : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hgt
        nlinarith
  have hval : weightedScheduleValue Js Sopt = (m : ℝ) := by
    rw [weightedScheduleValue_eq_sum]
    have h1 : (∑ i : Fin Js.length, if (Sopt i).isSome then (Js[i]).w else 0) =
        ∑ _i : Fin Js.length, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hJi : Js[i] = unweightedProbeJob t ht i.1 := by
        change (List.ofFn _)[i.1] = _
        rw [List.getElem_ofFn]
      simp [Sopt, hJi, unweightedProbeJob]
    rw [h1]
    simp [Js]
  simpa [hval] using weightedScheduleValue_le_weightedOptValue hvalid

/-- Helper: scheduling all `N` disjoint tiny unweighted jobs inside `(r0, r0 + 1)` appended to
any prefix `pref` gives `weightedOptValue (pref ++ tinies) ≥ N`. -/
private theorem unweighted_tinies_opt_ge {t r0 : ℝ} (ht : 0 ≤ t) (hr0 : 0 ≤ r0)
    (pref : List WeightedJob) (N : ℕ) :
    (N : ℝ) ≤ weightedOptValue (pref ++ List.ofFn (unweightedTinyJob t r0 ht hr0 N)) := by
  let tinies := List.ofFn (unweightedTinyJob t r0 ht hr0 N)
  let Js := pref ++ tinies
  let Sopt : Fin Js.length → Option ℝ := fun i ↦
    if pref.length ≤ i.1 then some (Js[i]).r else none
  have hget_tiny : ∀ (i : Fin Js.length) (hi : pref.length ≤ i.1),
      Js[i] = unweightedTinyJob t r0 ht hr0 N
        ⟨i.1 - pref.length, by have h := i.2; simp [Js, tinies] at h; omega⟩ := by
    intro i hi
    have hlt : i.1 - pref.length < tinies.length := by
      have h := i.2
      simp [Js, tinies] at h ⊢
      omega
    change (pref ++ tinies)[i.1] = _
    rw [List.getElem_append_right (by omega)]
    simp [tinies]
  have hvalid : IsValidWeightedSchedule Js Sopt := by
    rw [isValidWeightedSchedule_iff]
    refine ⟨?_, ?_⟩
    · intro i s hs
      by_cases hi : pref.length ≤ i.1
      · have hs' : s = (Js[i]).r := by simp [Sopt, hi] at hs; exact hs.symm
        subst hs'
        rw [hget_tiny i hi]
        exact ⟨le_rfl, by simp [unweightedTinyJob]⟩
      · simp [Sopt, hi] at hs
    · intro i j si sj hij hsi hsj
      by_cases hi : pref.length ≤ i.1
      · by_cases hj : pref.length ≤ j.1
        · have hsi' : si = (Js[i]).r := by simp [Sopt, hi] at hsi; exact hsi.symm
          have hsj' : sj = (Js[j]).r := by simp [Sopt, hj] at hsj; exact hsj.symm
          subst hsi'; subst hsj'
          rw [hget_tiny i hi, hget_tiny j hj]
          have hδpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
          have ht1 : (0 : ℝ) < t + 1 := by linarith
          have hstep_eq : (t + 1) * (1 / ((N : ℝ) + 1) / (2 * (t + 1))) =
              (1 / 2) * (1 / ((N : ℝ) + 1)) := by
            field_simp
          have hpi_le : 1 / ((N : ℝ) + 1) / (2 * (t + 1)) ≤ 1 / ((N : ℝ) + 1) := by
            have : 0 ≤ t * (1 / ((N : ℝ) + 1) / (2 * (t + 1))) := by positivity
            linarith
          rcases lt_or_gt_of_ne (show i.1 ≠ j.1 from fun h ↦ hij (Fin.ext h)) with hlt | hgt
          · apply Job.disjoint_execInterval_of_le
            simp only [unweightedTinyJob]
            have hle : ((i.1 - pref.length : ℕ) : ℝ) + 1 ≤ ((j.1 - pref.length : ℕ) : ℝ) := by
              exact_mod_cast (show (i.1 - pref.length) + 1 ≤ j.1 - pref.length by omega)
            nlinarith
          · apply (Job.disjoint_execInterval_of_le _).symm
            simp only [unweightedTinyJob]
            have hle : ((j.1 - pref.length : ℕ) : ℝ) + 1 ≤ ((i.1 - pref.length : ℕ) : ℝ) := by
              exact_mod_cast (show (j.1 - pref.length) + 1 ≤ i.1 - pref.length by omega)
            nlinarith
        · simp [Sopt, hj] at hsj
      · simp [Sopt, hi] at hsi
  have hval : weightedScheduleValue Js Sopt = (N : ℝ) := by
    rw [weightedScheduleValue_eq_sum]
    let emb : Fin N ↪ Fin Js.length :=
      ⟨fun k ↦ ⟨pref.length + k.1, by simp [Js, tinies]⟩,
       fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hemb : ∀ k : Fin N, (emb k).1 = pref.length + k.1 := fun _ ↦ rfl
    have hsplit : (∑ i : Fin Js.length, if (Sopt i).isSome then (Js[i]).w else 0) =
        ∑ i ∈ Finset.univ.map emb, if (Sopt i).isSome then (Js[i]).w else 0 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      have hlt : i.1 < pref.length := by
        by_contra hge
        push Not at hge
        apply hi
        refine Finset.mem_map.mpr ⟨⟨i.1 - pref.length, by
          have h := i.2; simp [Js, tinies] at h; omega⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        rw [hemb]
        dsimp
        omega
      have hnot : ¬ pref.length ≤ i.1 := by omega
      simp [Sopt, hnot]
    rw [hsplit, Finset.sum_map]
    have hones : (∑ k : Fin N, if (Sopt (emb k)).isSome then (Js[emb k]).w else 0) =
        ∑ _k : Fin N, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hge : pref.length ≤ (emb k).1 := by
        rw [hemb]
        omega
      have hJ : Js[emb k] = unweightedTinyJob t r0 ht hr0 N k := by
        have h1 := hget_tiny (emb k) hge
        convert h1 using 2
        apply Fin.ext
        dsimp
        rw [hemb]
        omega
      simp [Sopt, hge, hJ, unweightedTinyJob]
    rw [hones]
    simp
  simpa [hval] using weightedScheduleValue_le_weightedOptValue hvalid

/-- Finite-instance adversarial lower bound for Theorem 3.2 (`main.tex:381-391`): for every
`t ≥ 0`, every weighted online algorithm `alg`, and every `M N : ℕ` with `1 ≤ M` and `1 ≤ N`,
there exists an unweighted `t`-advance-notice instance with `weightedOptValue Js ≥ min M N` and
either `weightedAlgValue alg Js = 0` (with `Opt ≥ M`) or `weightedAlgValue alg Js = 1` (with
`Opt ≥ N`). -/
theorem theorem_3_2_instance {t : ℝ} (ht : 0 ≤ t) (alg : WeightedOnlineAlgorithm)
    (M N : ℕ) :
    ∃ Js : List WeightedJob, AllWeightedAdvanceNotice t Js ∧ IsUnweighted Js ∧
      (min M N : ℝ) ≤ weightedOptValue Js ∧
      weightedAlgValue alg Js * (N : ℝ) ≤ weightedOptValue Js := by
  classical
  let probes : List WeightedJob := List.ofFn fun j : Fin M ↦ unweightedProbeJob t ht j.1
  have hprobes_adv : AllWeightedAdvanceNotice t probes := by
    rw [allWeightedAdvanceNotice_iff]
    intro J hJ
    simp only [probes, List.mem_ofFn] at hJ
    rcases hJ with ⟨j, rfl⟩
    rw [hasAdvanceNotice_iff]
    simp only [unweightedProbeJob]
    linarith
  have hprobes_unw : IsUnweighted probes := by
    rw [isUnweighted_iff]
    intro J hJ
    simp only [probes, List.mem_ofFn] at hJ
    rcases hJ with ⟨j, rfl⟩
    rfl
  by_cases hex : ∃ i : Fin probes.length, (alg.sched probes i).isSome = true
  · -- Pick the smallest index j0 scheduled by alg on probes.
    let S_idx : Finset ℕ := (Finset.univ.filter fun j : Fin probes.length ↦
      (alg.sched probes j).isSome = true).image Fin.val
    have hS_ne : S_idx.Nonempty := by
      rcases hex with ⟨i, hi⟩
      exact ⟨i.1, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩
    let j0 : ℕ := S_idx.min' hS_ne
    have hj0_mem : j0 ∈ S_idx := Finset.min'_mem S_idx hS_ne
    rcases Finset.mem_image.mp hj0_mem with ⟨i0, hi0_flt, hi0_val⟩
    have hj0_lt : j0 < M := by
      have hlen : probes.length = M := List.length_ofFn
      omega
    have hi0_some : (alg.sched probes i0).isSome = true := (Finset.mem_filter.mp hi0_flt).2
    rcases Option.isSome_iff_exists.mp hi0_some with ⟨s0, hs0⟩
    have hmin : ∀ i : Fin probes.length, i.1 < j0 → alg.sched probes i = none := by
      intro i hilt
      cases hsi : alg.sched probes i with
      | none => rfl
      | some s =>
        exfalso
        have himem : i.1 ∈ S_idx :=
          Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hsi]⟩, rfl⟩
        have hle : j0 ≤ i.1 := Finset.min'_le S_idx i.1 himem
        omega
    let r0 : ℝ := (j0 : ℝ) * (t + 2) + t
    have hr0_nonneg : 0 ≤ r0 := by positivity
    have hs0_eq : s0 = r0 := by
      have hvf := (isValidWeightedSchedule_iff.mp (alg.valid probes)).1 i0 s0 hs0
      have hJi0 : probes[i0] = unweightedProbeJob t ht j0 := by
        change (List.ofFn _)[i0.1] = _
        rw [List.getElem_ofFn, hi0_val]
      rw [hJi0] at hvf
      simp only [unweightedProbeJob] at hvf
      linarith
    subst hs0_eq
    -- Split probes = pref ++ tail where pref has length j0 + 1.
    let mpref : ℕ := j0 + 1
    let pref : List WeightedJob := List.ofFn fun j : Fin mpref ↦ unweightedProbeJob t ht j.1
    let tail : List WeightedJob :=
      List.ofFn fun j : Fin (M - mpref) ↦ unweightedProbeJob t ht (mpref + j.1)
    have hpref_get : ∀ (n : ℕ) (hn : n < pref.length), pref[n]'hn = unweightedProbeJob t ht n := by
      intro n hn
      simp only [pref, List.getElem_ofFn]
    have hprobes_eq : probes = pref ++ tail := by
      apply List.ext_getElem
      · simp only [probes, pref, tail, List.length_append, List.length_ofFn, mpref]
        omega
      · intro n hn₁ hn₂
        simp only [probes, List.getElem_ofFn]
        by_cases hnp : n < pref.length
        · rw [List.getElem_append_left hnp, hpref_get n hnp]
        · rw [List.getElem_append_right (by omega)]
          have hplen : pref.length = mpref := List.length_ofFn
          simp only [tail, List.getElem_ofFn]
          congr 1
          omega
    have htail_after : ∀ J ∈ tail, r0 < J.a := by
      intro J hJ
      simp only [tail, List.mem_ofFn] at hJ
      rcases hJ with ⟨j, rfl⟩
      simp only [unweightedProbeJob, r0, mpref]
      have hge : (j0 : ℝ) + 1 ≤ ((j0 + 1 + j.1 : ℕ) : ℝ) := by
        exact_mod_cast (show j0 + 1 ≤ j0 + 1 + j.1 by omega)
      nlinarith
    -- Now append N disjoint tiny unweighted jobs inside (r0, r0 + 1) to pref.
    let tinies : List WeightedJob := List.ofFn (unweightedTinyJob t r0 ht hr0_nonneg N)
    let Js : List WeightedJob := pref ++ tinies
    have htinies_after : ∀ J ∈ tinies, r0 < J.a := by
      intro J hJ
      simp only [tinies, List.mem_ofFn] at hJ
      rcases hJ with ⟨i, rfl⟩
      simp only [unweightedTinyJob]
      have hδ : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
      have hi0 : (0 : ℝ) < (i.1 : ℝ) + 1 / 2 := by positivity
      nlinarith
    -- Transfer scheduling decisions on pref from probes = pref ++ tail to pref, then to Js.
    have hj0_pref : j0 < pref.length := by
      rw [List.length_ofFn]
      exact Nat.lt_succ_self j0
    let i0_pref : Fin pref.length := ⟨j0, hj0_pref⟩
    let i0_Js : Fin Js.length := i0_pref.castLE (by simp [Js])
    have hJs_j0_get : Js[i0_Js] = unweightedProbeJob t ht j0 := by
      have hlt : i0_Js.1 < pref.length := hj0_pref
      change (pref ++ tinies)[i0_Js.1] = unweightedProbeJob t ht j0
      rw [List.getElem_append_left hlt, hpref_get]
      rfl
    have hpref_j0 : alg.sched pref i0_pref = some r0 := by
      have hc := alg.causal pref tail r0 htail_after i0_pref r0 le_rfl
      rw [hc]
      have heq_probes :
          alg.sched (pref ++ tail) (i0_pref.castLE (by simp)) = some r0 := by
        have hcast : ∀ (L₁ L₂ : List WeightedJob) (hL : L₁ = L₂)
            (a : Fin L₁.length) (b : Fin L₂.length), a.1 = b.1 →
            alg.sched L₁ a = alg.sched L₂ b := by
          intro L₁ L₂ hL a b hab
          subst hL
          congr 1
          exact Fin.ext hab
        rw [hcast (pref ++ tail) probes hprobes_eq.symm _ i0 (by simp [i0_pref, hi0_val])]
        exact hs0
      exact heq_probes
    have hJs_j0 : alg.sched Js i0_Js = some r0 :=
      (alg.causal pref tinies r0 htinies_after i0_pref r0 le_rfl).mp hpref_j0
    -- Every other index in Js is scheduled as none by alg.
    have hother_none : ∀ i : Fin Js.length, i ≠ i0_Js → alg.sched Js i = none := by
      intro i hne
      cases hs : alg.sched Js i with
      | none => rfl
      | some si =>
        exfalso
        by_cases hip : i.1 < pref.length
        · -- i is in pref with i.1 < j0 (since i ≠ i0_Js)
          have hilt : i.1 < j0 := by
            have hplen : pref.length = j0 + 1 := List.length_ofFn
            have hne_val : i.1 ≠ j0 := fun h ↦ hne (Fin.ext (by simpa [i0_Js, i0_pref] using h))
            omega
          let i_pref : Fin pref.length := ⟨i.1, hip⟩
          have hJi : Js[i] = unweightedProbeJob t ht i.1 := by
            change (pref ++ tinies)[i.1] = _
            rw [List.getElem_append_left hip, hpref_get]
          have hvf := (isValidWeightedSchedule_iff.mp (alg.valid Js)).1 i si hs
          rw [hJi] at hvf
          have hsi_eq : si = (i.1 : ℝ) * (t + 2) + t := by
            simp only [unweightedProbeJob] at hvf
            linarith
          have hsi_le : si ≤ r0 := by
            rw [hsi_eq]
            simp only [r0]
            have hle : (i.1 : ℝ) ≤ (j0 : ℝ) := by exact_mod_cast le_of_lt hilt
            nlinarith
          have hi_eq : i = i_pref.castLE (by simp [Js]) := Fin.ext rfl
          rw [hi_eq] at hs
          have hpref_si : alg.sched pref i_pref = some si :=
            (alg.causal pref tinies r0 htinies_after i_pref si hsi_le).mpr hs
          have hpt_si : alg.sched (pref ++ tail) (i_pref.castLE (by simp)) = some si :=
            (alg.causal pref tail r0 htail_after i_pref si hsi_le).mp hpref_si
          have hprobes_si : alg.sched probes ⟨i.1, by simp [probes]; omega⟩ = some si := by
            have hcast : ∀ (L₁ L₂ : List WeightedJob) (hL : L₁ = L₂)
                (a : Fin L₁.length) (b : Fin L₂.length), a.1 = b.1 →
                alg.sched L₁ a = alg.sched L₂ b := by
              intro L₁ L₂ hL a b hab
              subst hL
              congr 1
              exact Fin.ext hab
            rw [← hcast (pref ++ tail) probes hprobes_eq.symm
              (i_pref.castLE (by simp)) ⟨i.1, by simp [probes]; omega⟩ rfl]
            exact hpt_si
          have hnone := hmin ⟨i.1, by simp [probes]; omega⟩ hilt
          rw [hnone] at hprobes_si
          cases hprobes_si
        · -- i is a tiny job strictly inside (r0, r0 + 1), conflicting with i0_Js at [r0, r0 + 1).
          have hge : pref.length ≤ i.1 := by omega
          let k_idx : Fin N := ⟨i.1 - pref.length, by have h := i.2; simp [Js, tinies] at h; omega⟩
          have hJi : Js[i] = unweightedTinyJob t r0 ht hr0_nonneg N k_idx := by
            change (pref ++ tinies)[i.1] = _
            rw [List.getElem_append_right hge]
            simp [tinies, k_idx]
          have hvalid := isValidWeightedSchedule_iff.mp (alg.valid Js)
          have hvf := hvalid.1 i si hs
          rw [hJi] at hvf
          have hsi_eq : si = (unweightedTinyJob t r0 ht hr0_nonneg N k_idx).r := by
            simp only [unweightedTinyJob] at hvf ⊢
            linarith
          have hdisj := hvalid.2 i0_Js i r0 si hne.symm hJs_j0 hs
          rw [hJs_j0_get, hJi, hsi_eq] at hdisj
          have hδpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
          have ht1 : (0 : ℝ) < t + 1 := by linarith
          have hstep : (t + 1) * (1 / ((N : ℝ) + 1) / (2 * (t + 1))) =
              (1 / 2) * (1 / ((N : ℝ) + 1)) := by field_simp
          have hpi_pos : 0 < (unweightedTinyJob t r0 ht hr0_nonneg N k_idx).p := by
            simp only [unweightedTinyJob]
            positivity
          have hkle : ((k_idx.1 : ℝ) + 1) ≤ (N : ℝ) := by
            exact_mod_cast (show k_idx.1 + 1 ≤ N by omega)
          have hmul_le : ((k_idx.1 : ℝ) + 1) * (1 / ((N : ℝ) + 1)) < 1 := by
            rw [mul_one_div, div_lt_one (by positivity)]
            linarith
          have hmem1 : (unweightedTinyJob t r0 ht hr0_nonneg N k_idx).r ∈
              (unweightedProbeJob t ht j0).toJob.execInterval r0 := by
            rw [Job.mem_execInterval_iff]
            simp only [unweightedProbeJob, unweightedTinyJob, r0]
            have hk0 : (0 : ℝ) ≤ (k_idx.1 : ℝ) := by positivity
            have htpi_lt : t * (1 / ((N : ℝ) + 1) / (2 * (t + 1))) <
                (1 / 2) * (1 / ((N : ℝ) + 1)) := by nlinarith
            constructor
            · have : 0 ≤ t * (1 / ((N : ℝ) + 1) / (2 * (t + 1))) := by positivity
              nlinarith
            · nlinarith
          have hmem2 : (unweightedTinyJob t r0 ht hr0_nonneg N k_idx).r ∈
              (unweightedTinyJob t r0 ht hr0_nonneg N k_idx).toJob.execInterval
                (unweightedTinyJob t r0 ht hr0_nonneg N k_idx).r := by
            rw [Job.mem_execInterval_iff]
            exact ⟨le_rfl, by linarith⟩
          exact Set.disjoint_left.mp hdisj hmem1 hmem2
    have halg : weightedAlgValue alg Js = 1 := by
      rw [weightedAlgValue_eq_weightedScheduleValue, weightedScheduleValue_eq_sum]
      rw [Finset.sum_eq_single i0_Js]
      · rw [hJs_j0, hJs_j0_get]
        simp [unweightedProbeJob]
      · intro i _ hne
        rw [hother_none i hne]
        simp
      · intro h
        exact absurd (Finset.mem_univ i0_Js) h
    have hopt_ge : (N : ℝ) ≤ weightedOptValue Js :=
      unweighted_tinies_opt_ge ht hr0_nonneg pref N
    refine ⟨Js, ?_, ?_, ?_, ?_⟩
    · rw [allWeightedAdvanceNotice_iff]
      intro J hJ
      simp only [Js, List.mem_append] at hJ
      rcases hJ with hJ | hJ
      · simp only [pref, List.mem_ofFn] at hJ
        rcases hJ with ⟨j, rfl⟩
        rw [hasAdvanceNotice_iff]
        simp only [unweightedProbeJob]
        linarith
      · simp only [tinies, List.mem_ofFn] at hJ
        rcases hJ with ⟨k, rfl⟩
        rw [hasAdvanceNotice_iff]
        simp only [unweightedTinyJob]
        linarith
    · rw [isUnweighted_iff]
      intro J hJ
      simp only [Js, List.mem_append] at hJ
      rcases hJ with hJ | hJ
      · simp only [pref, List.mem_ofFn] at hJ
        rcases hJ with ⟨j, rfl⟩
        rfl
      · simp only [tinies, List.mem_ofFn] at hJ
        rcases hJ with ⟨k, rfl⟩
        rfl
    · have hmin_le : (min M N : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.min_le_right M N
      exact le_trans hmin_le hopt_ge
    · rw [halg, one_mul]
      exact hopt_ge
  · -- alg schedules none of the M probe jobs!
    push Not at hex
    have halg : weightedAlgValue alg probes = 0 := by
      rw [weightedAlgValue_eq_weightedScheduleValue, weightedScheduleValue_eq_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : (alg.sched probes i).isSome = false := by
        cases h : (alg.sched probes i).isSome
        · rfl
        · exact absurd h (hex i)
      simp [hi]
    have hopt : (M : ℝ) ≤ weightedOptValue probes := unweighted_probes_opt_ge ht M
    have hmin_le : (min M N : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.min_le_left M N
    refine ⟨probes, hprobes_adv, hprobes_unw, le_trans hmin_le hopt, ?_⟩
    rw [halg, zero_mul]
    exact weightedOptValue_nonneg probes

/-- Theorem 3.2 (`main.tex:381-383`): for any `t ≥ 0`, no deterministic non-preemptive online
algorithm achieves any positive asymptotic competitive ratio on unweighted `t`-advance-notice
instances. -/
theorem theorem_3_2 {t : ℝ} (ht : 0 ≤ t) (alg : WeightedOnlineAlgorithm) {c : ℝ} (hc : 0 < c) :
    ¬ AchievesWeightedCompetitiveRatio alg (fun _ ↦ 1) t c := by
  intro hcomp
  let ε : ℝ := c / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  rcases (achievesWeightedCompetitiveRatio_iff.mp hcomp) ε hε with ⟨M₀, hM₀⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (max (max M₀ 1) (2 / c))
  let N : ℕ := K + 1
  have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le K)
  have hN_gt_M : M₀ ≤ (N : ℝ) := by
    have h1 : M₀ ≤ max (max M₀ 1) (2 / c) := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : (K : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self K
    linarith
  have hN_gt_2c : 2 / c < (N : ℝ) := by
    have h1 : 2 / c ≤ max (max M₀ 1) (2 / c) := le_max_right _ _
    have h2 : (K : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self K
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  obtain ⟨Js, hadv, hunw, hopt_ge, hratio⟩ := theorem_3_2_instance ht alg N N
  have hmin_eq : (min N N : ℝ) = (N : ℝ) := by simp
  rw [hmin_eq] at hopt_ge
  have hopt_M : M₀ ≤ weightedOptValue Js := le_trans hN_gt_M hopt_ge
  have hopt_pos : 0 < weightedOptValue Js := lt_of_lt_of_le hN_pos hopt_ge
  have hfrel : IsFRelated (fun _ ↦ 1) Js := isFRelated_iff.mpr (isUnweighted_iff.mp hunw)
  have hbound := hM₀ Js hadv hfrel hopt_M
  have hce : (c - ε) = c / 2 := by simp only [ε]; ring
  rw [hce] at hbound
  have h1 : 1 < (c / 2) * (N : ℝ) := by
    have := (div_lt_iff₀ hc).mp hN_gt_2c
    linarith
  have h2 : (c / 2) * weightedOptValue Js * (N : ℝ) ≤ weightedAlgValue alg Js * (N : ℝ) :=
    mul_le_mul_of_nonneg_right hbound (le_of_lt hN_pos)
  nlinarith

end Papers.arxiv_2511_16023
