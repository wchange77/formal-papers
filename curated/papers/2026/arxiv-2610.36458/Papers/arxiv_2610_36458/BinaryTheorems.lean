module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renaud Gaucher, Ephraim Linder, Adam Smith,
   Jonathan Ullman, Lydia Zakynthinou, "A Simple Presentation of Robust Membership Inference
   Attacks", arXiv:2610.36458 (v1), https://arxiv.org/abs/2610.36458v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36458.BinaryGoodSet

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Binary Membership Inference and Differential Privacy Lower Bound (`arXiv:2610.36458v1`)

This module proves the two main binary mean-estimation tracing consequences in the
Uniform--Bernoulli setup from Section `\label{sec:binary}` of Gaucher, Linder, Smith, Ullman, and
Zakynthinou (`arXiv:2610.36458v1`), under standard Lean axioms:

- **Robust membership inference (`thm:binary-membership`)**: `binary_membership_inference`,
  combining the null-case Hoeffding bound (`binary_out_tail_le`) with the good-set probability and
  moment bounds (`binaryGoodSet_prob_and_moments`) and finite-sample Paley--Zygmund extraction
  (`card_ge_max_one_min_of_paleyZygmund`).
- **Differential privacy lower bound (`thm:binary-dp`)**: `binary_dp_lower_bound`, combining the
  replace-one differential privacy inequality (`replaceOne_integral_le`) with the null-case
  positive-part expectation bound (`binary_out_posPart_integral_le`) and the good-set lower
  bound (`binaryGoodSet_prob_and_moments`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36458

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace NNReal ENNReal Topology

/-! ### Helper lemmas for threshold tests -/

private lemma memberTest_eq_one_iff (τ s : ℝ) : memberTest τ s = 1 ↔ τ ≤ s := by
  constructor
  · intro h
    by_contra hlt
    rw [memberTest_of_gt (not_le.mp hlt)] at h
    norm_num at h
  · exact memberTest_of_le

private lemma le_max_zero_iff_of_pos {τ s : ℝ} (hτ : 0 < τ) : τ ≤ max s 0 ↔ τ ≤ s := by
  constructor
  · intro h
    rcases le_total s 0 with hs | hs
    · rw [max_eq_right hs] at h
      exact absurd h (not_le.mpr hτ)
    · rwa [max_eq_left hs] at h
  · exact fun h ↦ h.trans (le_max_left s 0)

/-! ### Robust membership inference with binary data (`thm:binary-membership`) -/

/-- **Robust membership inference with binary data** (`thm:binary-membership`): for universal
constants $c, C, C_0 > 0$ (where $C_0$ satisfies the empirical covariance bound of
`fact:binary-covariance`), any $n \ge C$, $0 < \alpha \le 1/8$, $\beta \in (0, 1/2)$, and
$d \ge C(n + \alpha^2 n^2 \log(1/\beta))$, the threshold test $\phi_\beta$ has false-positive rate
at most $\beta$, the good set $G_{\mathrm{bin}}$ has probability at least $c$, and every triple in
$G_{\mathrm{bin}}$ identifies at least $\max(1, \min(c/\alpha^2, n))$ dataset members. -/
theorem binary_membership_inference :
    ∃ c C C₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < C₀ ∧
      (∀ (n d : ℕ), 0 < n → n ≤ d → ∀ p : EuclideanSpace ℝ (Fin d),
        (∀ j, p j ∈ Set.Icc (0 : ℝ) 1) →
        (Measure.pi fun _ : Fin n ↦ bernoulliVecMeasure p).real
            {x | C₀ * d / n <
              ‖(empCov p (fun i ↦ boolVec (x i))).toEuclideanLin.toContinuousLinearMap‖} ≤
          2 * Real.exp (-d)) ∧
      ∀ (n d : ℕ), C ≤ n → ∀ α : ℝ, 0 < α → α ≤ 1 / 8 →
        ∀ β : ℝ, 0 < β → β < 1 / 2 →
          C * (n + α ^ 2 * n ^ 2 * Real.log (1 / β)) ≤ d →
          (∀ p a : EuclideanSpace ℝ (Fin d), (∀ j, p j ∈ Set.Icc (0 : ℝ) 1) →
            (bernoulliVecMeasure p).real
                {z | memberTest (binaryThreshold α d β)
                  (score α p a (boolVec z)) = 1} ≤ β) ∧
          ∀ (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d))),
            [IsMarkovKernel A] → binaryAccuracy n d α 1 A →
              c ≤ (binaryJointMeasure n d 1 A).real (binaryGoodSet n d α C₀) ∧
              ∀ p x a, ((p, x), a) ∈ binaryGoodSet n d α C₀ →
                max (1 : ℝ) (min (c / α ^ 2) (n : ℝ)) ≤
                  ((Finset.univ.filter fun i : Fin n ↦
                    memberTest (binaryThreshold α d β)
                      (score α p a (boolVec (x i))) = 1).card : ℝ) := by
  obtain ⟨c₀, C₁, C₀, hc₀, hC₁, hC₀, hCovTail, hGood⟩ := binaryGoodSet_prob_and_moments
  let c : ℝ := min c₀ (c₀ ^ 2 / (4 * C₀))
  let C : ℝ := max C₁ (max 1 (8 / c₀ ^ 2))
  have hc_pos : 0 < c := lt_min hc₀ (div_pos (sq_pos_of_pos hc₀) (by positivity))
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_max_right _ _))
  refine ⟨c, C, C₀, hc_pos, hC_pos, hC₀, hCovTail, ?_⟩
  intro n d hCn α hα0 hα_le β hβ0 hβ_lt hCd
  have h1n : (1 : ℝ) ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hCn
  have hn : 0 < n := Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one h1n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hC₁n : C₁ ≤ n := (le_max_left _ _).trans hCn
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h2_lt : (2 : ℝ) < 1 / β := by
    rw [lt_one_div (by norm_num) hβ0]
    exact hβ_lt
  have hlog_gt : (1 / 2 : ℝ) < Real.log (1 / β) :=
    hlog2.trans_lt (Real.log_lt_log (by norm_num) h2_lt)
  have hlog_pos : 0 < Real.log (1 / β) := (by norm_num : (0 : ℝ) < 1 / 2).trans hlog_gt
  have hC₁_le_C : C₁ ≤ C := le_max_left _ _
  have h8_le_C : 8 / c₀ ^ 2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC₁nd : C₁ * n ≤ d := by
    have hsum : (n : ℝ) ≤ n + α ^ 2 * n ^ 2 * Real.log (1 / β) :=
      le_add_of_nonneg_right (by positivity)
    exact (mul_le_mul_of_nonneg_right hC₁_le_C hn_pos.le).trans
      ((mul_le_mul_of_nonneg_left hsum hC_pos.le).trans hCd)
  have hd_pos : (0 : ℝ) < d := lt_of_lt_of_le (mul_pos hC₁ hn_pos) hC₁nd
  have hd : 0 < d := Nat.cast_pos.mp hd_pos
  have hτ_pos : 0 < binaryThreshold α d β := by
    rw [binaryThreshold_def]
    exact mul_pos hα0 (Real.sqrt_pos.mpr (by positivity))
  refine ⟨fun p a hp ↦ ?_, fun A _ hAcc ↦ ?_⟩
  · let τ := binaryThreshold α d β
    have hset : {z : Fin d → Bool | memberTest τ (score α p a (boolVec z)) = 1} =
        {z | τ ≤ score α p a (boolVec z)} := by
      ext z
      exact memberTest_eq_one_iff τ (score α p a (boolVec z))
    rw [hset]
    refine (binary_out_tail_le hd hα0 (binaryThreshold_nonneg hα0.le d β) hp a).trans_eq ?_
    have harg : -2 * τ ^ 2 / (α ^ 2 * d) = -Real.log (1 / β) := by
      dsimp only [τ]
      rw [binaryThreshold_def, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hα0.ne', hd_pos.ne']
    rw [harg, Real.exp_neg, one_div, Real.exp_log (inv_pos.mpr hβ0), inv_inv]
  · obtain ⟨hprob, hGood_mem⟩ := hGood n d hC₁n α hα0 hα_le hC₁nd A hAcc
    refine ⟨(min_le_left _ _).trans hprob, fun p x a hq ↦ ?_⟩
    obtain ⟨hmean, hle_pos, hM₂⟩ := hGood_mem ((p, x), a) hq
    let s : Fin n → ℝ := fun i ↦ max (score α p a (boolVec (x i))) 0
    have hτ_le : binaryThreshold α d β ≤ c₀ * d / n / 2 := by
      have hdim : 2 / c₀ ^ 2 * α ^ 2 * n ^ 2 * Real.log (1 / β) ≤ d := by
        have h1 : 2 / c₀ ^ 2 ≤ 8 / c₀ ^ 2 :=
          div_le_div_of_nonneg_right (by norm_num) (sq_nonneg c₀)
        calc
          2 / c₀ ^ 2 * α ^ 2 * n ^ 2 * Real.log (1 / β)
              = 2 / c₀ ^ 2 * (α ^ 2 * n ^ 2 * Real.log (1 / β)) := by ring
          _ ≤ 8 / c₀ ^ 2 * (α ^ 2 * n ^ 2 * Real.log (1 / β)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          _ ≤ C * (α ^ 2 * n ^ 2 * Real.log (1 / β)) :=
            mul_le_mul_of_nonneg_right h8_le_C (by positivity)
          _ ≤ C * (n + α ^ 2 * n ^ 2 * Real.log (1 / β)) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hn_pos.le) hC_pos.le
          _ ≤ d := hCd
      refine (sq_le_sq₀ hτ_pos.le (by positivity)).mp ?_
      rw [binaryThreshold_def, mul_pow, Real.sq_sqrt (by positivity)]
      have hfac : (c₀ * d / n / 2) ^ 2 =
          (c₀ ^ 2 * d / (4 * n ^ 2)) * d := by
        ring
      have hscale := mul_le_mul_of_nonneg_left hdim
        (by positivity : 0 ≤ c₀ ^ 2 * (d : ℝ) / (4 * (n : ℝ) ^ 2))
      refine (hscale.trans_eq' ?_).trans_eq hfac.symm
      field_simp [hc₀.ne', hn_pos.ne']
      ring
    have hcard := card_ge_max_one_min_of_paleyZygmund hn s
      (m := c₀ * d / n) (M₂ := C₀ * α ^ 2 * d ^ 2 / n) (q := c / (α ^ 2 * n))
      (by positivity) hτ_le (hmean.trans hle_pos) hM₂ (by positivity) (by positivity)
      (by
        have hcle : c ≤ c₀ ^ 2 / (4 * C₀) := min_le_right _ _
        have hq1 : c / (α ^ 2 * n) ≤ (c₀ ^ 2 / (4 * C₀)) / (α ^ 2 * n) :=
          div_le_div_of_nonneg_right hcle (by positivity)
        refine hq1.trans_eq ?_
        field_simp [hc₀.ne', hC₀.ne', hα0.ne', hn_pos.ne'])
    have hqn : c / (α ^ 2 * n) * (n : ℝ) = c / α ^ 2 := by
      field_simp [hn_pos.ne']
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ binaryThreshold α d β ≤ s i) =
        Finset.univ.filter fun i : Fin n ↦
          memberTest (binaryThreshold α d β) (score α p a (boolVec (x i))) = 1 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, s]
      exact (le_max_zero_iff_of_pos hτ_pos).trans (memberTest_eq_one_iff _ _).symm
    rwa [hqn, hfilt] at hcard

/-! ### Binary tracing lower bound for differential privacy (`thm:binary-dp`) -/

private noncomputable def binaryTruncScore {d : ℕ} (α : ℝ)
    (a : EuclideanSpace ℝ (Fin d)) (z : Fin d → Bool) (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min (max (score α p a (boolVec z)) 0) (α * d)

private lemma measurable_binaryTruncScore {d : ℕ} (α : ℝ) :
    Measurable fun q :
        (EuclideanSpace ℝ (Fin d) × (Fin d → Bool)) × EuclideanSpace ℝ (Fin d) ↦
      binaryTruncScore α q.1.1 q.1.2 q.2 := by
  have h1 : Measurable fun q :
      (EuclideanSpace ℝ (Fin d) × (Fin d → Bool)) × EuclideanSpace ℝ (Fin d) ↦
      l2Clip (α * √d) (q.1.1 - q.2) :=
    (measurable_l2Clip (d := d) (α * √d)).comp (measurable_fst.fst.sub measurable_snd)
  have h2 : Measurable fun q :
      (EuclideanSpace ℝ (Fin d) × (Fin d → Bool)) × EuclideanSpace ℝ (Fin d) ↦
      boolVec q.1.2 - q.2 :=
    ((measurable_boolVec (d := d)).comp measurable_fst.snd).sub measurable_snd
  have hscore : Measurable fun q :
      (EuclideanSpace ℝ (Fin d) × (Fin d → Bool)) × EuclideanSpace ℝ (Fin d) ↦
      score α q.2 q.1.1 (boolVec q.1.2) := by
    simp_rw [score_def]
    exact (continuous_inner (E := EuclideanSpace ℝ (Fin d))).measurable.comp (h1.prodMk h2)
  exact (hscore.max measurable_const).min measurable_const

private lemma measurable_binaryTruncScore_left {d : ℕ} (α : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (z : Fin d → Bool) :
    Measurable fun a : EuclideanSpace ℝ (Fin d) ↦ binaryTruncScore α a z p := by
  have h1 : Measurable fun a : EuclideanSpace ℝ (Fin d) ↦ l2Clip (α * √d) (a - p) :=
    (measurable_l2Clip (d := d) (α * √d)).comp (measurable_sub_const p)
  have hscore : Measurable fun a : EuclideanSpace ℝ (Fin d) ↦ score α p a (boolVec z) := by
    simp_rw [score_def]
    exact (continuous_inner (E := EuclideanSpace ℝ (Fin d))).measurable.comp
      (h1.prodMk measurable_const)
  exact (hscore.max measurable_const).min measurable_const

/-- **Binary tracing lower bound for differential privacy** (`thm:binary-dp`): there exist
universal constants $C, c > 0$ and, for every $\varepsilon^* > 0$, a constant
$C_{\varepsilon^*} > 0$ such that for $n \ge C$, $0 < \alpha \le 1/8$, and
$d \ge C_{\varepsilon^*}(n + \alpha^2 n^2)$, no $(\varepsilon^*, c/n)$-differentially private
mechanism can achieve binary mean-estimation accuracy $\alpha$. -/
theorem binary_dp_lower_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ εStar : ℝ, 0 < εStar →
      ∃ Cε : ℝ, 0 < Cε ∧ ∀ (n d : ℕ), C ≤ n →
        ∀ α : ℝ, 0 < α → α ≤ 1 / 8 → Cε * (n + α ^ 2 * n ^ 2) ≤ d →
        ∀ (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d)))
          [IsMarkovKernel A],
          binaryAccuracy n d α 1 A →
            ¬ InformationTheory.IsDifferentiallyPrivate (fun x ↦ A x) εStar (c / n) := by
  obtain ⟨c₁, C₁, C₀, hc₁, hC₁, _, _, hGood⟩ := binaryGoodSet_prob_and_moments
  let γ : ℝ := c₁ ^ 2
  have hγ : 0 < γ := sq_pos_of_pos hc₁
  let C : ℝ := max C₁ 1
  let c : ℝ := 2 * γ
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hc : 0 < c := by positivity
  refine ⟨C, c, hC, hc, fun εStar _ ↦ ?_⟩
  let Cε : ℝ := max C₁ (4 * (Real.exp εStar) ^ 2 / γ ^ 2)
  have hCε : 0 < Cε := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨Cε, hCε, fun n d hCn α hα0 hα_le hCεd A _ hAcc hDP ↦ ?_⟩
  have h1n : (1 : ℝ) ≤ n := (le_max_right _ _).trans hCn
  have hn : 0 < n := Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one h1n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hC₁n : C₁ ≤ n := (le_max_left _ _).trans hCn
  have hC₁nd : C₁ * n ≤ d := by
    have hsum : (n : ℝ) ≤ n + α ^ 2 * n ^ 2 := le_add_of_nonneg_right (by positivity)
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hn_pos.le).trans
      ((mul_le_mul_of_nonneg_left hsum hCε.le).trans hCεd)
  have hd_pos : (0 : ℝ) < d := lt_of_lt_of_le (mul_pos hC₁ hn_pos) hC₁nd
  let F := binaryTruncScore (d := d) α
  have hF_meas : Measurable fun q :
      (EuclideanSpace ℝ (Fin d) × (Fin d → Bool)) × EuclideanSpace ℝ (Fin d) ↦
      F q.1.1 q.1.2 q.2 := measurable_binaryTruncScore α
  have hF_bdd : ∀ a z p, 0 ≤ F a z p ∧ F a z p ≤ α * d := fun _ _ _ ↦
    ⟨le_min (le_max_right _ _) (by positivity), min_le_right _ _⟩
  have hF_eq_of_Icc : ∀ a z {p : EuclideanSpace ℝ (Fin d)},
      (∀ j : Fin d, p j ∈ Set.Icc (0 : ℝ) 1) →
      F a z p = max (score α p a (boolVec z)) 0 := fun a z {p} hp ↦ by
    dsimp only [F, binaryTruncScore]
    refine min_eq_left (max_le ?_ (by positivity))
    calc
      score α p a (boolVec z) ≤ |score α p a (boolVec z)| := le_abs_self _
      _ ≤ α * √d * ‖boolVec z - p‖ := abs_score_le hα0.le p a (boolVec z)
      _ ≤ α * √d * √d := mul_le_mul_of_nonneg_left (norm_boolVec_sub_le z hp) (by positivity)
      _ = α * d := by rw [mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg d)]
  let κ₁ : Kernel (EuclideanSpace ℝ (Fin d)) (Fin d → Bool) :=
    ⟨bernoulliVecMeasure, measurable_bernoulliVecMeasure⟩
  have _ : IsMarkovKernel κ₁ :=
    ⟨fun p ↦ by change IsProbabilityMeasure (bernoulliVecMeasure p); infer_instance⟩
  let _ := isProbabilityMeasure_betaPriorMeasure d one_pos
  have hRep := replaceOne_integral_le hn (betaPriorMeasure d 1) κ₁ A
    (by positivity : 0 ≤ α * d) hDP hF_meas hF_bdd
  have hOut : binaryOutExpectation n d 1 A (fun p z a ↦ F a z p) ≤ α * √d / 2 := by
    rw [binaryOutExpectation_def]
    refine (integral_mono_of_nonneg (ae_of_all _ fun p ↦ integral_nonneg fun x ↦
      integral_nonneg fun z ↦ integral_nonneg fun a ↦ (hF_bdd a z p).1)
      (integrable_const (α * √d / 2)) ?_).trans_eq (by simp)
    filter_upwards [ae_mem_Icc_betaPriorMeasure d one_pos] with p hp
    refine (integral_mono_of_nonneg (ae_of_all _ fun x ↦ integral_nonneg fun z ↦
      integral_nonneg fun a ↦ (hF_bdd a z p).1)
      (integrable_const (α * √d / 2)) (ae_of_all _ fun x ↦ ?_)).trans_eq (by simp)
    have hprod_int : Integrable (Function.uncurry fun (z : Fin d → Bool)
        (a : EuclideanSpace ℝ (Fin d)) ↦ F a z p) ((bernoulliVecMeasure p).prod (A x)) := by
      refine Integrable.of_bound ?_ (α * d) (ae_of_all _ fun r ↦ ?_)
      · exact (hF_meas.comp ((measurable_snd.prodMk measurable_fst).prodMk
          (measurable_const (a := p)))).aestronglyMeasurable
      · dsimp only [Function.uncurry]
        rw [Real.norm_of_nonneg (hF_bdd r.2 r.1 p).1]
        exact (hF_bdd r.2 r.1 p).2
    dsimp only
    rw [integral_integral_swap hprod_int]
    refine (integral_mono_of_nonneg (ae_of_all _ fun a ↦ integral_nonneg fun z ↦
      (hF_bdd a z p).1) (integrable_const (α * √d / 2)) (ae_of_all _ fun a ↦ ?_)).trans_eq
      (by simp)
    simp_rw [hF_eq_of_Icc a _ hp]
    exact binary_out_posPart_integral_le hα0.le hp a
  have hIn : γ * d / n ≤ binaryInExpectation n d 1 A (fun p z a ↦ F a z p) := by
    let μJ := binaryJointMeasure n d 1 A
    let _ := isProbabilityMeasure_binaryJointMeasure n d one_pos A
    let g : (EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) × EuclideanSpace ℝ (Fin d) →
        ℝ := fun q ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, F q.2 (q.1.2 i) q.1.1
    have hg_meas : Measurable g :=
      (Finset.measurable_sum _ fun i _ ↦ hF_meas.comp ((measurable_snd.prodMk
        ((measurable_pi_apply i).comp measurable_fst.snd)).prodMk measurable_fst.fst)).const_mul _
    have hg_nn : ∀ q, 0 ≤ g q := fun q ↦
      mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun i _ ↦ (hF_bdd _ _ _).1)
    have hg_int : Integrable g μJ := by
      refine Integrable.of_bound hg_meas.aestronglyMeasurable (α * d) (ae_of_all _ fun q ↦ ?_)
      rw [Real.norm_of_nonneg (hg_nn q)]
      calc
        g q ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, (α * d) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hF_bdd _ _ _).2)
            (inv_nonneg.mpr hn_pos.le)
        _ = α * d := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
    have hF_meas_a (p : EuclideanSpace ℝ (Fin d)) (z : Fin d → Bool) :
        Measurable fun a : EuclideanSpace ℝ (Fin d) ↦ F a z p :=
      measurable_binaryTruncScore_left α p z
    have hF_abs (p : EuclideanSpace ℝ (Fin d)) (z : Fin d → Bool) (a : EuclideanSpace ℝ (Fin d)) :
        |F a z p| ≤ α * d := by
      rw [abs_of_nonneg (hF_bdd a z p).1]
      exact (hF_bdd a z p).2
    rw [binaryInExpectation_eq_integral_binaryJointMeasure one_pos A hF_meas_a hF_abs hg_int]
    obtain ⟨hprob, hGood_mem⟩ := hGood n d hC₁n α hα0 hα_le hC₁nd A hAcc
    let Iset : Set ((EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) ×
        EuclideanSpace ℝ (Fin d)) := {q | ∀ j : Fin d, q.1.1 j ∈ Set.Icc (0 : ℝ) 1}
    have hIset : MeasurableSet Iset := by
      rw [show Iset = ⋂ j : Fin d, (fun q ↦ q.1.1 j) ⁻¹' Set.Icc (0 : ℝ) 1 by ext; simp [Iset]]
      exact MeasurableSet.iInter fun j ↦ measurableSet_Icc.preimage
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp measurable_fst.fst)
    have hGI : MeasurableSet (binaryGoodSet n d α C₀ ∩ Iset) :=
      (measurableSet_binaryGoodSet n d α C₀).inter hIset
    have hIcompl : μJ.real Isetᶜ = 0 := by
      have hnull : μJ Isetᶜ = 0 := ae_iff.mp (ae_mem_Icc_binaryJointMeasure one_pos A)
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
    have hGI_prob : c₁ ≤ μJ.real (binaryGoodSet n d α C₀ ∩ Iset) := by
      have hsub : binaryGoodSet n d α C₀ ⊆ (binaryGoodSet n d α C₀ ∩ Iset) ∪ Isetᶜ := by
        intro q hq
        by_cases hqI : q ∈ Iset
        · exact Or.inl ⟨hq, hqI⟩
        · exact Or.inr hqI
      have hle := (measureReal_mono hsub (measure_ne_top μJ _)).trans (measureReal_union_le _ _)
      rw [hIcompl, add_zero] at hle
      exact hprob.trans hle
    have hind_le : ∫ q, (binaryGoodSet n d α C₀ ∩ Iset).indicator (fun _ ↦ c₁ * d / n) q ∂μJ ≤
        ∫ q, g q ∂μJ := by
      classical
      refine integral_mono ((integrable_const _).indicator hGI) hg_int fun q ↦ ?_
      by_cases hq : q ∈ binaryGoodSet n d α C₀ ∩ Iset
      · rw [Set.indicator_of_mem hq]
        obtain ⟨hqG, hqI⟩ := hq
        obtain ⟨hmean, hle_pos, _⟩ := hGood_mem q hqG
        have hg_eq : g q =
            (n : ℝ)⁻¹ * ∑ i : Fin n, max (score α q.1.1 q.2 (boolVec (q.1.2 i))) 0 := by
          dsimp only [g]
          simp_rw [hF_eq_of_Icc q.2 _ hqI]
        rw [hg_eq]
        exact hmean.trans hle_pos
      · rw [Set.indicator_of_notMem hq]
        exact hg_nn q
    have hind_eq : ∫ q, (binaryGoodSet n d α C₀ ∩ Iset).indicator (fun _ ↦ c₁ * d / n) q ∂μJ =
        μJ.real (binaryGoodSet n d α C₀ ∩ Iset) * (c₁ * d / n) := by
      classical
      rw [integral_indicator hGI, setIntegral_const, smul_eq_mul]
    calc
      γ * d / n = c₁ * (c₁ * d / n) := by dsimp only [γ]; ring
      _ ≤ μJ.real (binaryGoodSet n d α C₀ ∩ Iset) * (c₁ * d / n) :=
        mul_le_mul_of_nonneg_right hGI_prob (by positivity)
      _ = ∫ q, (binaryGoodSet n d α C₀ ∩ Iset).indicator (fun _ ↦ c₁ * d / n) q ∂μJ :=
        hind_eq.symm
      _ ≤ ∫ q, g q ∂μJ := hind_le
  have hcomb : γ * d / n ≤ Real.exp εStar * (α * √d / 2) + (c / n) * (α * d) := by
    rw [binaryInExpectation_eq_iterated] at hIn
    rw [binaryOutExpectation_eq_iterated] at hOut
    change _ ≤ Real.exp εStar * _ + (c / n) * (α * d) at hRep
    have hexp_add : Real.exp εStar * (∫ p, ∫ x, ∫ z, ∫ a, F a z p ∂(A x) ∂(bernoulliVecMeasure p)
        ∂(Measure.pi fun _ : Fin n ↦ bernoulliVecMeasure p) ∂(betaPriorMeasure d 1)) ≤
        Real.exp εStar * (α * √d / 2) :=
      mul_le_mul_of_nonneg_left hOut (Real.exp_pos _).le
    exact hIn.trans (hRep.trans (add_le_add hexp_add le_rfl))
  have hterm1 : Real.exp εStar * (α * √d / 2) ≤ (γ / 4) * (d / n) := by
    have h4 : 4 * (Real.exp εStar) ^ 2 / γ ^ 2 * (α ^ 2 * n ^ 2) ≤ d := by
      have hle_Cε : 4 * (Real.exp εStar) ^ 2 / γ ^ 2 ≤ Cε := le_max_right _ _
      calc
        4 * (Real.exp εStar) ^ 2 / γ ^ 2 * (α ^ 2 * n ^ 2)
            ≤ Cε * (α ^ 2 * n ^ 2) := mul_le_mul_of_nonneg_right hle_Cε (by positivity)
        _ ≤ Cε * (n + α ^ 2 * n ^ 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hn_pos.le) hCε.le
        _ ≤ d := hCεd
    have hsq : (2 * Real.exp εStar * α * n * √d) ^ 2 ≤ (γ * d) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ γ ^ 2 * d)
      calc
        (2 * Real.exp εStar * α * n * √d) ^ 2
            = 4 * (Real.exp εStar) ^ 2 * α ^ 2 * n ^ 2 * d := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
          ring
        _ = 4 * (Real.exp εStar) ^ 2 / γ ^ 2 * (α ^ 2 * n ^ 2) * (γ ^ 2 * d) := by
          field_simp [hγ.ne']
        _ ≤ d * (γ ^ 2 * d) := hmul
        _ = (γ * d) ^ 2 := by ring
    have hlin := (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
    calc
      Real.exp εStar * (α * √d / 2)
          = (2 * Real.exp εStar * α * n * √d) / (4 * n) := by
        field_simp [hn_pos.ne']
        ring
      _ ≤ (γ * d) / (4 * n) := div_le_div_of_nonneg_right hlin (by positivity)
      _ = (γ / 4) * (d / n) := by ring
  have hterm2 : (c / n) * (α * d) ≤ (γ / 4) * (d / n) := by
    calc
      (c / n) * (α * d) = (2 * γ) * α * (d / n) := by dsimp only [c]; ring
      _ ≤ (2 * γ) * (1 / 8) * (d / n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_le (by positivity)) (by positivity)
      _ = (γ / 4) * (d / n) := by ring
  have hbad : γ * (d / n) ≤ (γ / 2) * (d / n) := by
    calc
      γ * (d / n) = γ * d / n := by ring
      _ ≤ Real.exp εStar * (α * √d / 2) + (c / n) * (α * d) := hcomb
      _ ≤ (γ / 4) * (d / n) + (γ / 4) * (d / n) := add_le_add hterm1 hterm2
      _ = (γ / 2) * (d / n) := by ring
  have hdn_pos : 0 < (d : ℝ) / n := div_pos hd_pos hn_pos
  linarith [mul_lt_mul_of_pos_right (by linarith : γ / 2 < γ) hdn_pos]

end Papers.arxiv_2610_36458
